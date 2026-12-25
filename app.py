"""Zones de déblai et pourcentages des formations — application Streamlit.

Entrée : profils en long géotechniques (DWG, DXF, dossier ou ZIP) et légende facultative (PDF, DWG ou DXF).
Sortie : un seul classeur Excel, une ligne par zone de déblai (PK début, PK fin, % de chaque formation).

Le déblai est la surface entre le terrain naturel et la ligne projet, là où le terrain est au-dessus.
Les pourcentages sont des pourcentages de surface à l'axe, pas de volume.
"""
from __future__ import annotations

import base64
import hashlib
import io
import os
import re
import tarfile
import tempfile
import urllib.request
import zipfile
from collections import defaultdict
from dataclasses import dataclass, field
from pathlib import Path, PurePosixPath

import ezdxf
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd
import pymupdf
import streamlit as st
from ezdxf import colors as dxf_colors
from ezdxf import path as dxf_path
from ezdxf import recover
from matplotlib.patches import PathPatch
from matplotlib.path import Path as MplPath
from nodejs_wheel import node as call_node
from openpyxl import Workbook
from openpyxl.styles import Alignment, Border, Font, PatternFill, Side
from openpyxl.utils import get_column_letter as L
from shapely.geometry import LineString, MultiPolygon, Polygon, box
from shapely.ops import linemerge, unary_union
from shapely.validation import make_valid

XLSX = "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet"
ENCRE, GRIS = "#1f2933", "#8a94a0"


# ==================================================================
# 1. Lecture du profil et calcul
# ==================================================================

LIGNES = {"LINE", "LWPOLYLINE", "POLYLINE", "SPLINE", "ARC", "ELLIPSE"}
PLEINS = {"SOLID", "TRACE"}
NON_ATTRIBUE = "Non attribué"
RE_PK = re.compile(r"(?:PK|P\.K\.?)\s*:?\s*(\d+)\s*\+\s*(\d{3}(?:[.,]\d+)?)", re.I)
RE_PK_SEUL = re.compile(r"\s*(\d+)\+(\d{3}(?:[.,]\d+)?)\s*")  # graduation « 82+500 »
RE_DEBLAI = re.compile(r"\s*(D\d+)\s*", re.I)  # cotation « D2368 »
RE_COTE = re.compile(r"\s*(\d{1,4}(?:[.,]0+)?)\s*")  # graduation verticale « 450 »


@dataclass
class Lignes:
    calque: str
    couleur: str
    chaines: list = field(default_factory=list)  # tableaux (n, 2), de la plus étendue à la moins étendue

    @property
    def etendue(self):
        return max((np.ptp(c[:, 0]) for c in self.chaines), default=0.0)

    @property
    def nom(self):
        return f"{self.calque} | {self.couleur} | étendue {self.etendue:.0f}"


@dataclass
class Formation:
    calque: str
    couleur: str
    source: str  # « hachure » ou « contour fermé »
    motif: str = ""
    geom: object = None

    @property
    def cle(self):
        return f"{self.calque} | {self.couleur} | {self.source} | {self.motif}"


@dataclass
class Profil:
    lignes: list
    formations: list
    reperes: list  # (x, pk en m), lus dans les textes « PK 21+933 »
    avertissements: list
    ech_y: float | None = None  # mètres par unité verticale, d'après les cotes de l'axe
    deblais: list = field(default_factory=list)  # (nom, x0, x1), d'après les cotations « D2368 »
    legende: dict = field(default_factory=dict)  # clé de formation -> libellé lu dans la légende
    libelles: list = field(default_factory=list)  # (x, y, texte)


# ---------------------------------------------------------------- lecture du DXF

def _hex(rgb):
    return "#%02x%02x%02x" % tuple(rgb)


def _style(e, doc, parent=None):
    """Calque et couleur réels, en tenant compte de DUCALQUE, de DUBLOC et du calque 0."""
    calque = e.dxf.get("layer", "0")
    if calque == "0" and parent:
        calque = parent[0]
    if e.dxf.hasattr("true_color"):
        return calque, _hex(dxf_colors.int2rgb(e.dxf.true_color))
    aci = e.dxf.get("color", 256)
    if aci == 0 and parent:
        return calque, parent[1]
    if aci in (0, 256):
        lay = doc.layers.get(calque) if doc.layers.has_entry(calque) else None
        if lay is not None and lay.dxf.hasattr("true_color"):
            return calque, _hex(dxf_colors.int2rgb(lay.dxf.true_color))
        aci = abs(lay.color) if lay is not None else 7
    aci = abs(aci)
    if aci == 7 or not 1 <= aci <= 255:
        return calque, "#808080" if aci != 7 else "#ffffff"
    return calque, _hex(dxf_colors.aci2rgb(aci))


def _parcours(entites, doc, parent=None, niveau=0, ignores=None):
    """Parcourt les entités, blocs imbriqués compris."""
    for e in entites:
        if e.dxftype() == "INSERT" and niveau < 8:
            style = _style(e, doc, parent)
            for a in e.attribs:
                yield a, style
            try:
                yield from _parcours(e.virtual_entities(), doc, style, niveau + 1, ignores)
            except Exception:
                ignores["INSERT"] += 1
        else:
            yield e, _style(e, doc, parent)


def _surfacique(g):
    """Ne garde que la partie surfacique d'une géométrie."""
    if g.is_empty:
        return Polygon()
    if not g.is_valid:
        g = make_valid(g)
    if g.geom_type in ("Polygon", "MultiPolygon"):
        return g
    polys = [p for p in getattr(g, "geoms", []) if p.geom_type in ("Polygon", "MultiPolygon")]
    return unary_union(polys) if polys else Polygon()


def _poly(pts):
    return _surfacique(Polygon(pts)) if len(pts) >= 3 else Polygon()


def _hachure(e, tol):
    """Contours d'une hachure combinés en pair-impair : un contour intérieur est un vide."""
    g = Polygon()
    for p in dxf_path.from_hatch(e):
        for sp in p.sub_paths():
            g = g.symmetric_difference(_poly([(v.x, v.y) for v in sp.flattening(tol)]))
    return _surfacique(g)


def _texte(e):
    if e.dxftype() == "MTEXT":
        return e.plain_text()
    return e.plain_text() if hasattr(e, "plain_text") else e.dxf.get("text", "")


def lire_dxf(chemin) -> Profil:
    try:
        doc = ezdxf.readfile(chemin)
    except ezdxf.DXFStructureError:
        doc, _ = recover.readfile(chemin)
    segs, geoms = defaultdict(list), defaultdict(list)
    textes, verticales, cotes, deblais, libelles = [], [], [], [], []
    ignores = defaultdict(int)
    types = LIGNES | PLEINS | {"HATCH", "MPOLYGON"}
    for e, style in _parcours(doc.modelspace(), doc, ignores=ignores):
        t = e.dxftype()
        try:
            if t in ("TEXT", "MTEXT", "ATTRIB"):
                txt = _texte(e)
                p = e.dxf.insert
                libelles.append((p.x, p.y, " ".join(txt.split())))
                if RE_COTE.fullmatch(txt):
                    cotes.append((p.x, p.y, float(txt.replace(",", "."))))
                m = RE_PK.search(txt) or RE_PK_SEUL.fullmatch(txt)
                if m:
                    h = (e.dxf.char_height if t == "MTEXT" else e.dxf.height) or 1.0
                    pk = float(m[1]) * 1000 + float(m[2].replace(",", "."))
                    textes.append((p.x, p.y, h, pk))
            elif t == "DIMENSION":
                m = RE_DEBLAI.fullmatch(e.dxf.get("text", ""))
                if m and e.dxf.hasattr("defpoint2") and e.dxf.hasattr("defpoint3"):
                    x = sorted((e.dxf.defpoint2.x, e.dxf.defpoint3.x))
                    deblais.append((m[1].upper(), *x))
            elif t in ("HATCH", "MPOLYGON"):
                g = _hachure(e, 0.05)
                motif = "plein" if e.dxf.get("solid_fill", 0) else str(e.dxf.get("pattern_name", "?"))
                if g.area > 0:
                    geoms[(*style, "hachure", motif)].append(g)
            elif t in PLEINS:
                g = _poly([(v.x, v.y) for v in e.wcs_vertices()])
                if g.area > 0:
                    geoms[(*style, "hachure", "plein")].append(g)
            elif t in LIGNES:
                for sp in dxf_path.make_path(e).sub_paths():
                    pts = np.array([(v.x, v.y) for v in sp.flattening(0.05)])
                    if len(pts) < 2:
                        continue
                    if len(pts) > 3 and np.allclose(pts[0], pts[-1]):
                        g = _poly(pts)
                        if g.area > 0:
                            geoms[(*style, "contour fermé", "")].append(g)
                        continue
                    if np.ptp(pts[:, 0]) <= 1e-3 * np.ptp(pts[:, 1]):
                        verticales.append((pts[0, 0], pts[:, 1].min(), pts[:, 1].max()))
                        continue
                    segs[style].append(LineString(pts))
            elif t not in types:
                ignores[t] += 1
        except Exception:
            ignores[t] += 1

    lignes = []
    for (calque, coul), ls in segs.items():
        m = linemerge(ls) if len(ls) > 1 else ls[0]
        parts = list(m.geoms) if hasattr(m, "geoms") else [m]
        ch = sorted((np.array(p.coords)[:, :2] for p in parts), key=lambda c: -np.ptp(c[:, 0]))
        lignes.append(Lignes(calque, coul, ch))
    lignes.sort(key=lambda l: -l.etendue)

    formations = [Formation(*k, geom=_surfacique(unary_union(gs))) for k, gs in geoms.items()]
    # La plus petite d'abord : une formation posée sur un aplat plus grand garde sa surface.
    formations.sort(key=lambda f: (f.source != "hachure", f.geom.area))

    avert = []
    civil = {k: v for k, v in ignores.items() if k.startswith("AECC") or k == "ACAD_PROXY_ENTITY"}
    if civil:
        avert.append(
            f"{sum(civil.values())} objets Civil 3D ne sont pas lisibles dans ce DXF. Dans Civil 3D, "
            "utilisez la commande EXPORTTOAUTOCAD, puis enregistrez le résultat en DXF.")
    if not any(f.source == "hachure" for f in formations):
        avert.append("Aucune hachure trouvée : seuls les contours fermés peuvent servir de formations.")
    return Profil(lignes, formations, _reperes(textes, verticales), avert, _echelle_y(cotes),
                  sorted(deblais, key=lambda d: d[1]), _legende(formations, libelles, lignes), libelles)


def _textes_a_droite(cadre, libelles):
    x0, y0, x1, y1 = cadre
    l = x1 - x0
    mots = sorted((-y, x, t) for x, y, t in libelles if t and x1 - 0.1 * l <= x <= x1 + l and y0 <= y <= y1)
    return " / ".join(t for *_, t in mots)


def cartouches(profil):
    """Dessin qui ne contient qu'une légende : [(calque, couleur, nom)] de chaque cartouche hachuré."""
    out = []
    for f in profil.formations:
        for p in contours(f.geom):
            nom = _textes_a_droite(p.bounds, profil.libelles)
            if nom:
                out.append((f.calque, f.couleur, nom))
                break
    for l in profil.lignes:  # hachures décomposées en traits
        if l.couleur in ("#ffffff", "#000000"):
            continue
        blocs = unary_union([box(*c.min(0), *c.max(0)).buffer(0.6 * max(np.ptp(c[:, 0]), np.ptp(c[:, 1])))
                             for c in l.chaines]) if len(l.chaines) >= 5 else Polygon()
        for g in contours(blocs):
            pts = [c for c in l.chaines if g.intersects(LineString(c))]
            if len(pts) >= 5:
                q = np.vstack(pts)
                nom = _textes_a_droite((*q.min(0), *q.max(0)), profil.libelles)
                if nom:
                    out.append((l.calque, l.couleur, nom))
    return out


def _legende(formations, libelles, lignes):
    """Associe chaque cartouche hachuré placé sous le titre « Légende » aux textes à sa droite."""
    titres = [(x, y) for x, y, t in libelles if t.lower().replace("é", "e") in ("legende", "legende :")]
    out = {}
    if not titres or not lignes:
        return out
    etendue = lignes[0].etendue
    for f in formations:
        cadres = [p.bounds for p in contours(f.geom)]
        # Cartouche dont la hachure est décomposée en traits : reconnu par sa couleur.
        for l in lignes:
            if l.couleur == f.couleur and l.couleur not in ("#ffffff", "#000000") and not est_symbole(f, etendue):
                q = [c for c in l.chaines if np.ptp(c[:, 0]) < 0.05 * etendue
                     and any(c[:, 1].max() < ty and abs(c[0, 0] - tx) < 0.2 * etendue for tx, ty in titres)]
                if len(q) >= 5:
                    q = np.vstack(q)
                    cadres.append((*q.min(0), *q.max(0)))
        for x0, y0, x1, y1 in cadres:
            if x1 - x0 > 0.05 * etendue or not any(
                    y1 < ty and abs(x0 - tx) < 0.2 * etendue for tx, ty in titres):
                continue
            nom = _textes_a_droite((x0, y0, x1, y1), libelles)
            if nom:
                out[f.cle] = nom
                break
    return out


def _echelle_y(cotes):
    """Échelle verticale (m par unité) lue sur une colonne de cotes régulières, sinon None."""
    colonnes = defaultdict(list)
    for x, y, v in cotes:
        colonnes[round(x)].append((y, v))
    for pts in sorted(colonnes.values(), key=len, reverse=True):
        q = np.array(sorted(set(pts)), float)
        if len(q) < 4:
            break
        if np.ptp(q[:, 0]) == 0 or (np.diff(q[:, 1]) <= 0).any():
            continue
        a, b = np.polyfit(q[:, 0], q[:, 1], 1)
        if a > 0 and np.abs(a * q[:, 0] + b - q[:, 1]).max() < 0.02 * np.ptp(q[:, 1]):
            return float(a)
    return None


TERRAIN = (("mnt", "tn", "terrain", "naturel", "ground"), 1)  # noms de calque, puis canal vert
PROJET = (("projet", "baseline", "ligne rouge", "lr_", "finished"), 2)  # puis canal bleu


def deviner(lignes, motifs, teinte):
    """Indice de la ligne probable et critère : « calque », « couleur » ou « défaut »."""
    longues = [i for i, l in enumerate(lignes) if l.etendue > 0.3 * lignes[0].etendue]
    for i in longues:
        mots = re.split(r"[^a-z]+", lignes[i].calque.lower())
        if any(m in mots or (len(m) > 2 and m in lignes[i].calque.lower()) for m in motifs):
            return i, "calque"
    for i in longues:
        rvb = [int(lignes[i].couleur[k:k + 2], 16) for k in (1, 3, 5)]
        if rvb[teinte] > 150 and rvb[teinte] > 1.5 * max(v for k, v in enumerate(rvb) if k != teinte):
            return i, "couleur"
    return 0, "défaut"


def est_symbole(f, etendue):
    """Vrai si la hachure n'est faite que de petites taches (symboles de sondage, flèches…)."""
    return max((p.bounds[2] - p.bounds[0] for p in contours(f.geom)), default=0) < 0.01 * etendue


def _reperes(textes, verticales):
    """Associe chaque texte « PK » au trait vertical le plus proche, sinon à sa propre position."""
    out = []
    for x, y, h, pk in textes:
        cand = [(abs(vx - x), vx) for vx, y0, y1 in verticales
                if y1 - y0 > 2 * h and abs(vx - x) < 12 * h and y0 - 6 * h < y < y1 + 6 * h]
        out.append((min(cand)[1] if cand else x, pk))
    return sorted(set(out))


def caler_pk(reperes):
    """Droite pk = a·x + b robuste (Theil-Sen). Renvoie (a, b, écart médian en m) ou None."""
    if len(reperes) < 2:
        return None
    r = np.array(reperes, float)
    i, j = np.triu_indices(len(r), 1)
    dx = r[j, 0] - r[i, 0]
    ok = np.abs(dx) > 1e-6
    if not ok.any():
        return None
    a = float(np.median((r[j, 1] - r[i, 1])[ok] / dx[ok]))
    if abs(a) < 1e-9:
        return None
    b = float(np.median(r[:, 1] - a * r[:, 0]))
    # Export Civil 3D courant : X est le PK en mètres, seules les étiquettes sont décalées du trait.
    if abs(a - 1) < 0.005 and abs(np.median(r[:, 1] - r[:, 0])) < 50:
        a, b = 1.0, 0.0
    return a, b, float(np.median(np.abs(a * r[:, 0] + b - r[:, 1])))


# ---------------------------------------------------------------- calcul

class Ligne:
    """Fonction y(x) d'une ligne du profil. NaN là où la ligne n'est pas dessinée."""

    def __init__(self, chaines, fenetre=None):
        self.morceaux = []
        for c in chaines:
            if fenetre:
                xm, ym = (c.min(0) + c.max(0)) / 2
                x0, x1, y0, y1 = fenetre
                if not (x0 <= xm <= x1 and y0 <= ym <= y1):
                    continue
            c = c if c[0, 0] <= c[-1, 0] else c[::-1]
            x = np.maximum.accumulate(c[:, 0])
            if x[-1] > x[0]:
                self.morceaux.append((x, c[:, 1]))
        if not self.morceaux:
            raise ValueError("Aucun tracé exploitable pour la ligne choisie.")
        self.xmin = min(m[0][0] for m in self.morceaux)
        self.xmax = max(m[0][-1] for m in self.morceaux)

    def abscisses(self):
        return np.concatenate([m[0] for m in self.morceaux])

    def __call__(self, x):
        """La chaîne la plus étendue prime ; les suivantes ne comblent que ses lacunes."""
        x = np.asarray(x, float)
        y = np.full(x.shape, np.nan)
        for mx, my in self.morceaux:
            libre = np.isnan(y) & (x >= mx[0]) & (x <= mx[-1])
            y[libre] = np.interp(x[libre], mx, my)
        return y


def _echantillon(tn, proj):
    x0, x1 = max(tn.xmin, proj.xmin), min(tn.xmax, proj.xmax)
    if x1 <= x0:
        raise ValueError("Le terrain naturel et la ligne projet ne se recouvrent pas en abscisse.")
    xs = np.unique(np.concatenate([tn.abscisses(), proj.abscisses(), np.linspace(x0, x1, 2000)]))
    xs = xs[(xs >= x0) & (xs <= x1)]
    d = tn(xs) - proj(xs)
    a, b = d[:-1], d[1:]
    with np.errstate(invalid="ignore", divide="ignore"):
        k = np.where(a * b < 0)[0]
        crois = xs[k] + (xs[k + 1] - xs[k]) * a[k] / (a[k] - b[k])
    return np.unique(np.concatenate([xs, crois]))


def surface_deblai(tn, proj):
    """Surface (unités du dessin) entre TN et projet là où le TN est au-dessus, et limites en x."""
    xs = _echantillon(tn, proj)
    yt, yp = tn(xs), proj(xs)
    tol = 1e-9 * max(1.0, float(np.nanmax(np.abs(yt))))
    polys, zones, debut = [], [], None
    for i in range(len(xs) - 1):
        ymil = tn((xs[i] + xs[i + 1]) / 2) - proj((xs[i] + xs[i + 1]) / 2)
        haut = ymil > tol and not np.isnan([yt[i], yt[i + 1], yp[i], yp[i + 1]]).any()
        if haut and debut is None:
            debut = i
        if debut is not None and (not haut or i == len(xs) - 2):
            fin = i + 1 if haut else i
            s = slice(debut, fin + 1)
            haut_pts = np.column_stack([xs[s], np.maximum(yt[s], yp[s])])
            bas_pts = np.column_stack([xs[s], yp[s]])[::-1]
            polys.append(_poly(np.vstack([haut_pts, bas_pts])))
            zones.append((float(xs[debut]), float(xs[fin])))
            debut = None
    return (unary_union(polys) if polys else Polygon()), zones


def zones_deblai(limites_x, a, b, long_min=20.0, ecart_max=20.0):
    """Zones en PK : regroupe celles séparées de moins de `ecart_max` m, écarte les très courtes."""
    pks = sorted(tuple(sorted((a * x0 + b, a * x1 + b))) for x0, x1 in limites_x)
    fus = []
    for d, f in pks:
        if fus and d - fus[-1][1] <= ecart_max:
            fus[-1][1] = max(f, fus[-1][1])
        else:
            fus.append([d, f])
    return [(f"D{round((d + f) / 20):d}", d, f) for d, f in fus if f - d >= long_min]


def completer_zones(officiels, auto):
    """Déblais cotés sur le dessin, puis zones détectées qui n'en font pas partie."""
    return officiels + [z for z in auto
                        if not any(min(z[2], f) - max(z[1], d) > 0.5 * (z[2] - z[1]) for _, d, f in officiels)]


def repartition(deblai, formations, zones, a, b, ech_y):
    """Surface de chaque formation par zone.

    formations : [(nom, géométrie)] par priorité décroissante ; un même nom peut revenir.
    zones      : [(nom, pk_debut, pk_fin)]
    ech_y      : mètres réels par unité verticale du dessin.
    Renvoie (lignes, recouvrement) ; chaque ligne = {zone, debut, fin, total, surfaces}.
    """
    k = abs(a) * abs(ech_y)
    visibles, occupe, recouvrement = [], Polygon(), 0.0
    for nom, g in formations:
        g = _surfacique(g.intersection(deblai))
        recouvrement += _surfacique(g.intersection(occupe)).area
        visibles.append((nom, _surfacique(g.difference(occupe))))
        occupe = _surfacique(occupe.union(g))
    y0, y1 = (deblai.bounds[1] - 1, deblai.bounds[3] + 1) if not deblai.is_empty else (0, 1)
    out = []
    for nom_z, d, f in zones:
        xa, xb = sorted(((d - b) / a, (f - b) / a))
        cadre = box(xa, y0, xb, y1)
        total = deblai.intersection(cadre).area * k
        surf = defaultdict(float)
        for nom, g in visibles:
            surf[nom] += g.intersection(cadre).area * k
        reste = total - sum(surf.values())
        if reste > 5e-4 * max(total, 1e-12):
            surf[NON_ATTRIBUE] = reste
        else:  # simple écart de dessin entre la hachure et le terrain
            surf[NON_ATTRIBUE], total = 0.0, sum(surf.values())
        out.append({"zone": nom_z, "debut": d, "fin": f, "total": total, "surfaces": dict(surf)})
    part = recouvrement / deblai.area if deblai.area else 0.0
    return out, part


def format_pk(pk):
    signe, pk = ("-", -pk) if pk < 0 else ("", pk)
    m = int(round(pk))
    return f"{signe}{m // 1000}+{m % 1000:03d}"


def lire_pk(texte):
    """« 21+744 », « PK 21+744.5 » ou « 21744 » -> mètres."""
    t = str(texte).upper().replace("PK", "").replace(" ", "").replace(",", ".")
    if "+" in t:
        km, m = t.split("+", 1)
        return float(km) * 1000 + float(m)
    return float(t)


def contours(g):
    """Contours extérieurs et trous, pour le dessin."""
    polys = g.geoms if isinstance(g, MultiPolygon) else ([g] if g.geom_type == "Polygon" else [])
    return [p for p in polys if not p.is_empty]

# ==================================================================
# 2. Conversion DWG vers DXF
# ==================================================================

# LibreDWG (licence GPL-3.0) est téléchargé au premier DWG, puis gardé dans le dossier temporaire.
LIBREDWG_URL = "https://registry.npmjs.org/@mlightcad/libredwg-web/-/libredwg-web-0.10.1.tgz"
LIBREDWG_SHA512 = "01zQdAh04AFSBq5Q3AKh+TBHFohFuo1Rwj4HbVizHQgXmI9EADqsgIQ+yuoSz2SyTK0lwLkpTnRrrn3tLXrbxA=="
CONVERTIR_JS = """
import fs from 'node:fs'
import { createModule } from './package/dist/libredwg-web.js'
const [entree, sortie] = process.argv.slice(2)
const m = await createModule()
m.FS.writeFile('/entree.dwg', fs.readFileSync(entree))
m.dwg_write_dxf('/entree.dwg', '/sortie.dxf')
const dxf = m.FS.readFile('/sortie.dxf')
if (!dxf.length) throw new Error('DXF vide')
fs.writeFileSync(sortie, dxf)
"""


@st.cache_resource(show_spinner="Installation du lecteur DWG (une seule fois)…")
def installer_convertisseur():
    """Télécharge LibreDWG, vérifie son empreinte et renvoie le chemin du script de conversion."""
    dossier = Path(tempfile.mkdtemp(prefix="libredwg_"))
    with urllib.request.urlopen(LIBREDWG_URL, timeout=120) as r:
        archive = r.read()
    if base64.b64encode(hashlib.sha512(archive).digest()).decode() != LIBREDWG_SHA512:
        raise RuntimeError("le lecteur DWG téléchargé est corrompu, réessayez.")
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:gz") as t:
        t.extractall(dossier, filter="data")
    script = dossier / "convertir.mjs"
    script.write_text(CONVERTIR_JS, encoding="utf-8")
    return script


def dwg_en_dxf(source, cible):
    r = call_node([str(installer_convertisseur()), source, cible], return_completed_process=True,
                  capture_output=True, text=True, timeout=300)
    if r.returncode or not os.path.exists(cible):
        raise RuntimeError(f"conversion du DWG impossible, essayez un DXF. {r.stderr[-400:]}")


def lire_dessin(contenu: bytes, extension: str):
    with tempfile.TemporaryDirectory() as dossier:
        source, dxf = os.path.join(dossier, "source" + extension), os.path.join(dossier, "profil.dxf")
        Path(dxf if extension == ".dxf" else source).write_bytes(contenu)
        if extension == ".dwg":
            dwg_en_dxf(source, dxf)
        return lire_dxf(dxf)

# ==================================================================
# 3. Lecture de la légende
# ==================================================================

def _rvb(c):
    return tuple(int(c[k:k + 2], 16) for k in (1, 3, 5))


def _proche(a, b):
    return max(abs(u - v) for u, v in zip(a, b)) <= 24


def _lignes(page):
    """Lignes de texte : (cadre, texte), les fragments voisins d'une même ligne étant réunis."""
    frag = [(pymupdf.Rect(l["bbox"]), "".join(s["text"] for s in l["spans"]).strip())
            for b in page.get_text("dict")["blocks"] for l in b.get("lines", [])]
    return sorted(((r, t) for r, t in frag if t), key=lambda q: (round(q[0].y0), q[0].x0))


def _a_droite(cadre, lignes, exclus=()):
    """Textes placés juste à droite d'un cadre, de haut en bas, dans sa hauteur."""
    marge = max(3 * cadre.width, 60)
    out = [(r.y0, r.x0, t) for r, t in lignes if t not in exclus
           and cadre.x1 - 0.2 * cadre.width <= r.x0 <= cadre.x1 + marge
           and cadre.y0 - 2 <= (r.y0 + r.y1) / 2 <= cadre.y1 + 2]
    return " ".join(t for _, _, t in sorted(out))


def lire_legende_dessin(profil, calques):
    """Même résultat que `lire_legende_pdf`, à partir d'un dessin DWG ou DXF."""
    codes = {}
    for x, y, t in profil.libelles:
        for c in calques:
            m = re.match(rf"[\s\W]*{re.escape(c)}(?![\w])\s*[:=–—-]+\s*(.+)", t) if c != "0" else None
            if m:
                codes.setdefault(c, m[1].strip())
    if profil.legende:  # profil complet dont la légende est titrée : on ne lit que celle-ci
        cart = [(f.calque, f.couleur, profil.legende[f.cle]) for f in profil.formations if f.cle in profil.legende]
    else:
        cart = cartouches(profil)
    return codes, [(_rvb(k), n) for _, k, n in cart], {(c, k): n for c, k, n in cart}


def lire_legende_pdf(contenu: bytes, calques):
    """Renvoie (codes, cartouches, texte_present) : {calque: nom} et [(rvb, nom)]."""
    codes, cartouches, texte = {}, [], False
    calques = [c for c in calques if c != "0"]
    with pymupdf.open(stream=contenu, filetype="pdf") as doc:
        for page in doc:
            lignes = _lignes(page)
            texte = texte or bool(lignes)
            for r, t in lignes:
                for c in calques:
                    m = re.match(rf"[\s\W]*{re.escape(c)}(?![\w])\s*[:=–—-]*\s*(.*)", t)
                    if m and c not in codes:
                        nom = m[1].strip() or _a_droite(r, lignes, exclus=calques)
                        if nom:
                            codes[c] = nom
            aire = page.rect.width * page.rect.height
            vus = {}
            for d in page.get_drawings():
                coul = d.get("fill") or d.get("color")
                if not coul or len(coul) != 3:
                    continue
                rvb = tuple(round(255 * v) for v in coul)
                if max(rvb) - min(rvb) < 30:  # noir, blanc, gris : cadres et traits
                    continue
                r = pymupdf.Rect(d["rect"])
                # Les traits d'une même hachure sont réunis en un seul cartouche.
                for q in vus.setdefault(rvb, []):
                    if (q + (-6, -6, 6, 6)).intersects(r + (-0.1, -0.1, 0.1, 0.1)):
                        q.include_rect(r)
                        break
                else:
                    vus[rvb].append(r)
            for rvb, cadres in vus.items():
                for r in cadres:
                    if r.width >= 6 and r.height >= 4 and r.width * r.height < 0.05 * aire:
                        nom = _a_droite(r, lignes)
                        if nom:
                            cartouches.append((rvb, nom))
    return codes, cartouches, texte


def nommer(formations, codes, cartouches, exacts=None, source="légende"):
    """formations : {(calque, couleur)}. Renvoie {(calque, couleur): (nom, source)}.

    exacts : noms des cartouches dessinés avec le même calque et la même couleur (légende DWG).
    """
    exacts = exacts or {}
    out = {}
    for calque, coul in formations:
        if calque in codes:
            out[calque, coul] = (codes[calque], f"{source} (code)")
            continue
        if (calque, coul) in exacts:
            out[calque, coul] = (exacts[calque, coul], f"{source} (calque et couleur)")
            continue
        noms = {n for rvb, n in cartouches if _proche(rvb, _rvb(coul))}
        rivaux = {c for c, k in formations if _proche(_rvb(k), _rvb(coul))}
        if len(noms) == 1 and len(rivaux) == 1:
            out[calque, coul] = (noms.pop(), f"{source} (couleur)")
    return out

# ==================================================================
# 4. Traitement de plusieurs dessins
# ==================================================================

EXTENSIONS = (".dwg", ".dxf", ".pdf")


@dataclass
class Dessin:
    fichier: str
    profil: object = None
    a: float = 1.0
    b: float = 0.0
    ech_y: float = 1.0
    tn: object = None
    proj: object = None
    deblai: object = None
    zones: list = field(default_factory=list)       # (nom, pk début, pk fin)
    formations: list = field(default_factory=list)  # objets Formation retenus
    controle: dict = field(default_factory=dict)
    alertes: list = field(default_factory=list)
    erreur: str = ""

    @property
    def limites(self):
        """PK extrêmes du profil."""
        x0, x1 = max(self.tn.xmin, self.proj.xmin), min(self.tn.xmax, self.proj.xmax)
        return tuple(sorted((self.a * x0 + self.b, self.a * x1 + self.b)))


def deplier(fichiers):
    """[(nom, contenu)] -> même liste, archives ZIP ouvertes, fichiers inutiles écartés."""
    out = []
    for nom, contenu in fichiers:
        if nom.lower().endswith(".zip"):
            with zipfile.ZipFile(io.BytesIO(contenu)) as z:
                out += [(PurePosixPath(i.filename).name, z.read(i)) for i in z.infolist()
                        if not i.is_dir() and i.filename.lower().endswith(EXTENSIONS)
                        and not PurePosixPath(i.filename).name.startswith("._")]
        elif nom.lower().endswith(EXTENSIONS):
            out.append((PurePosixPath(nom.replace("\\", "/")).name, contenu))
    return sorted(out, key=lambda q: q[0].lower())


def analyser(fichier, profil, ecart=20.0, lmin=20.0) -> Dessin:
    """Choix automatiques sur un dessin : lignes, calage, formations, zones de déblai."""
    d = Dessin(fichier, profil, alertes=list(profil.avertissements))
    if not profil.lignes or not profil.formations:
        d.erreur = "Pas de lignes ou pas de formations hachurées dans ce dessin."
        return d
    i, ci = deviner(profil.lignes, *TERRAIN)
    j, cj = deviner(profil.lignes, *PROJET)
    d.controle = {"Terrain naturel": f"{profil.lignes[i].calque} (reconnu par : {ci})",
                  "Ligne projet": f"{profil.lignes[j].calque} (reconnue par : {cj})"}
    if i == j or "défaut" in (ci, cj):
        d.erreur = "Terrain naturel ou ligne projet non reconnus. Utilisez « Un dessin en détail »."
        return d
    try:
        d.tn, d.proj = Ligne(profil.lignes[i].chaines), Ligne(profil.lignes[j].chaines)
        d.deblai, limites = surface_deblai(d.tn, d.proj)
    except ValueError as exc:
        d.erreur = str(exc)
        return d
    cal = caler_pk(profil.reperes)
    if cal:
        d.a, d.b = cal[:2]
    else:
        d.alertes.append("Aucune étiquette de PK lue : les PK affichés sont les abscisses du dessin.")
    d.ech_y = profil.ech_y or abs(d.a)
    if not profil.ech_y:
        d.alertes.append("Échelle verticale non lue : m² et hauteurs supposent un profil sans exagération.")
    exag = abs(d.a) / d.ech_y
    if abs(exag - round(exag)) < 0.01 * exag:
        exag = round(exag)
        d.ech_y = abs(d.a) / exag
    d.controle |= {"Étiquettes PK lues": len(profil.reperes), "Exagération verticale": exag}
    etendue = float(np.ptp([d.tn.xmin, d.tn.xmax]))
    grandes = {(f.calque, f.motif) for f in profil.formations
               if f.source == "hachure" and not est_symbole(f, etendue)}
    d.formations = [f for f in profil.formations if f.source == "hachure" and (f.calque, f.motif) in grandes]
    officiels = [(n, *sorted((d.a * u + d.b, d.a * v + d.b))) for n, u, v in profil.deblais]
    d.zones = completer_zones(officiels, zones_deblai(limites, d.a, d.b, lmin, ecart))
    return d


def cle(f):
    """Identité d'une formation d'un dessin à l'autre : calque et couleur."""
    return f.calque, f.couleur


def noms_des_dessins(dessins):
    """Noms lus dans la légende d'un dessin, étendus aux autres dessins par le calque."""
    par_cle, par_calque = {}, defaultdict(set)
    for d in dessins:
        for f in d.formations:
            if f.cle in d.profil.legende:
                nom = d.profil.legende[f.cle]
                par_cle.setdefault(cle(f), (nom, f"légende de {d.fichier}"))
                par_calque[f.calque].add((nom, f"légende de {d.fichier}"))
    out = {}
    for d in dessins:
        for f in d.formations:
            k = cle(f)
            if k in par_cle:
                out[k] = par_cle[k]
            elif f.calque != "0" and len({n for n, _ in par_calque[f.calque]}) == 1:
                out[k] = next(iter(par_calque[f.calque]))
    return out


def utiles(d):
    """Formations qui touchent réellement une zone de déblai."""
    return [f for f in d.formations if f.geom.intersection(d.deblai).area > 1e-6 * max(d.deblai.area, 1e-12)]


def hauteur_max(d, debut, fin):
    x = np.linspace(*sorted(((debut - d.b) / d.a, (fin - d.b) / d.a)), 2000)
    h = (d.tn(x) - d.proj(x)) * d.ech_y
    return max(float(np.nanmax(h)), 0.0) if not np.isnan(h).all() else 0.0


def resultats(dessins, noms):
    """Une ligne par zone de déblai, triée par PK. noms : {(calque, couleur): nom}."""
    out = []
    for d in dessins:
        if d.erreur or not d.zones:
            continue
        res, recouv = repartition(d.deblai, [(noms.get(cle(f), f.calque), f.geom) for f in d.formations],
                                      d.zones, d.a, d.b, d.ech_y)
        d.controle["Superposition de formations"] = recouv
        cotes = {n for n, *_ in d.profil.deblais}
        for r in res:
            if r["total"] <= 0:
                d.alertes.append(f"{r['zone']} est coté en déblai mais le terrain n'y dépasse pas le projet.")
                continue
            out.append(r | {"fichiers": [d.fichier], "hmax": hauteur_max(d, r["debut"], r["fin"]),
                            "origine": "coté sur le dessin" if r["zone"] in cotes else "détecté",
                            "bords": d.limites})
    out.sort(key=lambda r: (r["debut"], r["fin"]))
    return _raccorder(out)


def _raccorder(zones, tol=1.0):
    """Réunit un déblai coupé par la limite de deux dessins qui se suivent, et signale les chevauchements."""
    out = []
    for z in zones:
        p = out[-1] if out else None
        voisin = p and p["fichiers"][-1] != z["fichiers"][0]
        memes = p and (p["zone"] == z["zone"] or "détecté" in (p["origine"], z["origine"]))
        if (voisin and memes and abs(p["fin"] - z["debut"]) <= tol
                and abs(p["bords"][1] - p["fin"]) <= tol and abs(z["bords"][0] - z["debut"]) <= tol):
            for n, v in z["surfaces"].items():
                p["surfaces"][n] = p["surfaces"].get(n, 0.0) + v
            if z["origine"] != "détecté":
                p["zone"], p["origine"] = z["zone"], z["origine"]
            p["total"] += z["total"]
            p["fin"], p["bords"] = z["fin"], z["bords"]
            p["hmax"] = max(p["hmax"], z["hmax"])
            p["fichiers"] = p["fichiers"] + z["fichiers"]
            if p["origine"] == "détecté":
                p["zone"] = f"D{round((p['debut'] + p['fin']) / 20):d}"
            continue
        z = z | {"surfaces": dict(z["surfaces"]), "remarque": ""}
        for q in out:
            if q["fichiers"][-1] != z["fichiers"][0] and min(q["fin"], z["fin"]) - max(q["debut"], z["debut"]) > tol:
                z["remarque"] = f"Chevauche {q['zone']} de {q['fichiers'][-1]}"
        out.append(z)
    return out

# ==================================================================
# 5. Classeurs Excel
# ==================================================================

TETE = PatternFill("solid", fgColor="1F3A4D")
TRAIT = Border(bottom=Side(style="thin", color="D0D5DA"))


def _entete(ws, ligne, titres):
    for j, t in enumerate(titres, 1):
        c = ws.cell(ligne, j, t)
        c.font, c.fill = Font(bold=True, color="FFFFFF"), TETE
        c.alignment = Alignment(horizontal="center", vertical="center", wrap_text=True)
    ws.row_dimensions[ligne].height = 32


def classeur(resultats, noms, hypotheses) -> bytes:
    wb = Workbook()
    wp, ws = wb.active, wb.create_sheet("Surfaces")
    wp.title = "Pourcentages"
    fixe = ["Déblai", "PK début", "PK fin", "Longueur (m)"]
    n, nf = len(resultats), len(noms)
    prem, der, tot = 4, 3 + n, 4 + n
    ws["A1"] = "Surface de chaque formation dans le déblai (m², profil en long)"
    wp["A1"] = "Répartition des formations par déblai (% de la surface sur le profil en long)"
    for w in (ws, wp):
        w["A1"].font = Font(bold=True, size=13)
    _entete(ws, 3, fixe + list(noms) + ["Total (m²)"])
    _entete(wp, 3, fixe + list(noms) + ["Total (%)"])
    for i, r in enumerate(resultats, prem):
        ws.cell(i, 1, r["zone"])
        ws.cell(i, 2, format_pk(r["debut"]))
        ws.cell(i, 3, format_pk(r["fin"]))
        ws.cell(i, 4, r["fin"] - r["debut"])
        for j, nom in enumerate(noms, 5):
            ws.cell(i, j, r["surfaces"].get(nom, 0.0))
    ws.cell(tot, 1, "Ensemble")
    for j in range(4, 5 + nf):
        ws.cell(tot, j, f"=SUM({L(j)}{prem}:{L(j)}{der})")
    ct = L(5 + nf)
    for i in range(prem, tot + 1):
        ws.cell(i, 5 + nf, f"=SUM(E{i}:{L(4 + nf)}{i})")
        for j in range(1, 5):
            wp.cell(i, j, f"=Surfaces!{L(j)}{i}" if not (i == tot and j in (2, 3)) else None)
        for j in range(5, 5 + nf):
            wp.cell(i, j, f"=IF(Surfaces!${ct}{i}=0,0,Surfaces!{L(j)}{i}/Surfaces!${ct}{i})")
        wp.cell(i, 5 + nf, f"=SUM(E{i}:{L(4 + nf)}{i})")
        for w, fmt in ((ws, "#,##0"), (wp, "0.0%")):
            for j in range(1, 6 + nf):
                c = w.cell(i, j)
                c.border = TRAIT
                if j >= 4:
                    c.number_format = "#,##0" if j == 4 else fmt
                if i == tot or j == 5 + nf:
                    c.font = Font(bold=True)
    for w in (ws, wp):
        w.freeze_panes = "B4"
        for j in range(1, 6 + nf):
            w.column_dimensions[L(j)].width = 14 if j <= 4 else 18
    wh = wb.create_sheet("Hypothèses")
    _entete(wh, 1, ["Paramètre", "Valeur"])
    for k, v in hypotheses:
        wh.append([k, v])
    wh.column_dimensions["A"].width, wh.column_dimensions["B"].width = 38, 90
    for row in wh.iter_rows(min_row=2):
        row[1].alignment = Alignment(wrap_text=True, vertical="top", horizontal="left")
    buf = io.BytesIO()
    wb.save(buf)
    return buf.getvalue()


def classeur_lot(zones, noms, formations, controles) -> bytes:
    """Classeur unique d'un dossier.

    zones      : lignes de `resultats`
    noms       : formations, dans l'ordre des colonnes
    formations : [(nom, calque, couleur, source du nom)]
    controles  : [(fichier, rubrique, valeur)]
    """
    wb = Workbook()
    wz, ws = wb.active, wb.create_sheet("Surfaces (m²)")
    wz.title = "Zones de déblai"
    fixe = ["Fichier", "Déblai", "PK début", "PK fin", "Longueur (m)", "Hauteur max (m)"]
    nb, nf, prem = len(fixe), len(noms), 4
    der, tot = prem + len(zones) - 1, prem + len(zones)
    c1, cn, ct = L(nb + 1), L(nb + nf), L(nb + nf + 1)
    wz["A1"] = "Pourcentage de chaque formation par zone de déblai (surface sur le profil en long, à l'axe)"
    ws["A1"] = "Surface de chaque formation dans le déblai (m², profil en long)"
    for w in (wz, ws):
        w["A1"].font = Font(bold=True, size=13)
    _entete(wz, 3, fixe + list(noms) + ["Total", "Surface (m²)", "Origine", "Remarque"])
    _entete(ws, 3, fixe + list(noms) + ["Total (m²)"])
    for i, z in enumerate(zones, prem):
        base = [" + ".join(z["fichiers"]), z["zone"], format_pk(z["debut"]), format_pk(z["fin"]),
                z["fin"] - z["debut"], z["hmax"]]
        for j, v in enumerate(base, 1):
            ws.cell(i, j, v)
            wz.cell(i, j, v)
        for j, n in enumerate(noms, nb + 1):
            ws.cell(i, j, z["surfaces"].get(n, 0.0))
        wz.cell(i, nb + nf + 3, z["origine"])
        wz.cell(i, nb + nf + 4, z["remarque"])
    for w in (ws, wz):
        w.cell(tot, 1, "Ensemble")
        w.cell(tot, 5, f"=SUM(E{prem}:E{der})")
        w.cell(tot, 6, f"=MAX(F{prem}:F{der})")
    for j in range(nb + 1, nb + nf + 1):
        ws.cell(tot, j, f"=SUM({L(j)}{prem}:{L(j)}{der})")
    f = "'Surfaces (m²)'!"
    for i in range(prem, tot + 1):
        ws.cell(i, nb + nf + 1, f"=SUM({c1}{i}:{cn}{i})")
        for j in range(nb + 1, nb + nf + 1):
            wz.cell(i, j, f"=IF({f}${ct}{i}=0,0,{f}{L(j)}{i}/{f}${ct}{i})").number_format = "0.0%"
        wz.cell(i, nb + nf + 1, f"=SUM({c1}{i}:{cn}{i})").number_format = "0.0%"
        wz.cell(i, nb + nf + 2, f"={f}{ct}{i}").number_format = "#,##0"
        for w in (ws, wz):
            w.cell(i, 5).number_format = "#,##0"
            w.cell(i, 6).number_format = "0.0"
            for c in w[i]:
                c.border = TRAIT
                if i == tot:
                    c.font = Font(bold=True)
        for j in range(nb + 1, nb + nf + 2):
            ws.cell(i, j).number_format = "#,##0"
    for w in (ws, wz):
        w.freeze_panes = "E4"
        w.row_dimensions[3].height = 62
        for j in range(1, w.max_column + 1):
            w.column_dimensions[L(j)].width = {1: 26, 2: 11, 3: 11, 4: 11, 5: 11, 6: 11}.get(j, 17)
        w.page_setup.orientation, w.page_setup.fitToWidth, w.page_setup.fitToHeight = "landscape", 1, 0
        w.sheet_properties.pageSetUpPr.fitToPage = True
    wz.column_dimensions[L(nb + nf + 4)].width = 40
    wf = wb.create_sheet("Formations")
    _entete(wf, 1, ["Nom", "Calque", "Couleur", "Origine du nom"])
    for q in formations:
        wf.append(list(q))
    wc = wb.create_sheet("Contrôle")
    _entete(wc, 1, ["Fichier", "Rubrique", "Valeur"])
    for q in controles:
        wc.append(list(q))
    for w, larg in ((wf, (45, 22, 12, 45)), (wc, (28, 32, 100))):
        w.freeze_panes = "A2"
        for j, v in enumerate(larg, 1):
            w.column_dimensions[L(j)].width = v
        for row in w.iter_rows(min_row=2):
            for c in row:
                c.alignment = Alignment(wrap_text=True, vertical="top", horizontal="left")
    buf = io.BytesIO()
    wb.save(buf)
    return buf.getvalue()

# ==================================================================
# 6. Interface : dossier de dessins
# ==================================================================

@st.cache_resource(show_spinner="Lecture du dessin…", max_entries=60)
def charger(_contenu: bytes, empreinte: str, extension: str):
    return lire_dessin(_contenu, extension)


def dessiner(ax, g, vers_pk, **style):
    a, b = vers_pk
    for p in contours(g):
        pts, codes = [], []
        for anneau in (p.exterior, *p.interiors):
            c = [(a * x + b, y) for x, y, *_ in anneau.coords]
            pts += c
            codes += [MplPath.MOVETO] + [MplPath.LINETO] * (len(c) - 2) + [MplPath.CLOSEPOLY]
        ax.add_patch(PathPatch(MplPath(pts, codes), **style))


def epurer(ax):
    for cote in ("top", "right"):
        ax.spines[cote].set_visible(False)
    for cote in ("left", "bottom"):
        ax.spines[cote].set_color(GRIS)
    ax.tick_params(colors=ENCRE, labelsize=8)


def _est_legende(nom):
    n = nom.lower().replace("é", "e").replace("e\u0301", "e")
    return n.endswith(".pdf") or "legend" in n


def _lire(fichiers):
    """Lit chaque dessin ; un fichier illisible n'arrête pas les autres."""
    lus, erreurs = [], {}
    barre = st.progress(0.0, "Lecture des dessins…")
    for i, (nom, contenu) in enumerate(fichiers):
        barre.progress(i / len(fichiers), f"Lecture de {nom} ({i + 1}/{len(fichiers)})")
        try:
            lus.append((nom, charger(contenu, hashlib.md5(contenu).hexdigest(), Path(nom).suffix.lower())))
        except Exception as exc:
            erreurs[nom] = f"Fichier illisible : {exc}"
    barre.empty()
    return lus, erreurs


def _noms_legende(legendes, formations):
    """Noms tirés des fichiers de légende (PDF, DWG ou DXF)."""
    noms, calques = {}, {c for c, _ in formations}
    for nom, contenu in legendes:
        try:
            if nom.lower().endswith(".pdf"):
                codes, cart, texte = lire_legende_pdf(contenu, calques)
                exacts = {}
                if not texte:
                    st.warning(f"{nom} est une image scannée, sans texte lisible. Saisissez les noms ci-dessous.")
            else:
                profil = charger(contenu, hashlib.md5(contenu).hexdigest(), Path(nom).suffix.lower())
                codes, cart, exacts = lire_legende_dessin(profil, calques)
        except Exception as exc:
            st.warning(f"Légende {nom} illisible : {exc}")
            continue
        for k, v in nommer(formations, codes, cart, exacts, nom).items():
            noms.setdefault(k, v)
    return noms


def mode_dossier():
    st.subheader("1. Fichiers")
    dossier = st.toggle("Choisir un dossier entier", value=False,
                        help="Sinon, sélectionnez un ou plusieurs fichiers, ou un ZIP.")
    c1, c2 = st.columns(2)
    depots = c1.file_uploader("Dossier des profils" if dossier else "Profils en long (DWG, DXF ou ZIP)",
                              type=["dwg", "dxf", "pdf", "zip"], key=f"profils{dossier}",
                              accept_multiple_files="directory" if dossier else True)
    legs = c2.file_uploader("Légende (PDF, DWG ou DXF), facultative", type=["pdf", "dwg", "dxf"],
                            accept_multiple_files=True)
    if not depots:
        st.info("Déposez les profils en long. La légende peut aussi se trouver dans le dossier : tout PDF, "
                "ou un dessin dont le nom contient « légende ».")
        return
    try:
        fichiers = deplier([(f.name, f.getvalue()) for f in depots])
    except Exception as exc:
        st.error(f"Archive ZIP illisible : {exc}")
        return
    legendes = [(f.name, f.getvalue()) for f in legs] + [q for q in fichiers if _est_legende(q[0])]
    lus, erreurs = _lire([q for q in fichiers if not _est_legende(q[0])])

    with st.expander("Réglages de détection"):
        z = st.columns(2)
        ecart = z[0].number_input("Regrouper les zones séparées de moins de (m)", value=20.0, min_value=0.0)
        lmin = z[1].number_input("Ignorer les zones plus courtes que (m)", value=20.0, min_value=0.0)
    dessins = [analyser(n, p, ecart, lmin) for n, p in lus]
    erreurs |= {d.fichier: d.erreur for d in dessins if d.erreur}
    for nom, e in erreurs.items():
        st.error(f"{nom} : {e}")
    bons = [d for d in dessins if not d.erreur]
    if not bons:
        st.error("Aucun profil exploitable dans ces fichiers.")
        return

    st.subheader("2. Noms des formations")
    formations = {}
    for d in bons:
        for f in utiles(d):
            formations.setdefault(cle(f), []).append(d.fichier)
    toutes = {cle(f) for d in bons for f in d.formations}
    trouves = noms_des_dessins(bons) | _noms_legende(legendes, toutes)
    st.caption("Seules les formations présentes dans un déblai sont listées. Corrigez un nom si besoin ; deux "
               "lignes portant le même nom sont additionnées.")
    base = pd.DataFrame([{"Nom": f"{k[0]} : {trouves[k][0]}" if k in trouves else k[0], "Calque": k[0],
                          "Couleur": k[1], "Origine du nom": trouves[k][1] if k in trouves else "calque, à compléter",
                          "Dessins": ", ".join(v)} for k, v in sorted(formations.items())],
                        columns=["Nom", "Calque", "Couleur", "Origine du nom", "Dessins"])
    sig = hashlib.md5(base.to_csv().encode()).hexdigest()
    choix = st.data_editor(base, hide_index=True, width="stretch", key=f"noms{sig}",
                           disabled=["Calque", "Couleur", "Origine du nom", "Dessins"])
    noms = {(r["Calque"], r["Couleur"]): str(r["Nom"] or "").strip() or r["Calque"] for _, r in choix.iterrows()}

    st.subheader("3. Zones de déblai")
    zones = resultats(bons, noms)
    for d in bons:
        for a in d.alertes:
            st.warning(f"{d.fichier} : {a}")
        if not d.zones:
            st.info(f"{d.fichier} : aucun déblai, le projet reste au-dessus du terrain.")
    if not zones:
        return
    colonnes = [n for n in dict.fromkeys(noms.values()) if any(z["surfaces"].get(n, 0) > 0 for z in zones)]
    if any(z["surfaces"].get(NON_ATTRIBUE, 0) > 0 for z in zones):
        colonnes.append(NON_ATTRIBUE)
        st.warning("Une partie du déblai n'est couverte par aucune hachure : colonne « Non attribué ».")
    st.dataframe(pd.DataFrame([{
        "Fichier": " + ".join(z["fichiers"]), "Déblai": z["zone"], "PK début": format_pk(z["debut"]),
        "PK fin": format_pk(z["fin"]), "Longueur (m)": z["fin"] - z["debut"],
        **{n: 100 * z["surfaces"].get(n, 0) / z["total"] for n in colonnes},
        "Surface (m²)": z["total"], "Origine": z["origine"], "Remarque": z["remarque"]} for z in zones]),
        hide_index=True, width="stretch", column_config={
            **{n: st.column_config.NumberColumn(format="%.1f %%") for n in colonnes},
            "Longueur (m)": st.column_config.NumberColumn(format="%.0f"),
            "Surface (m²)": st.column_config.NumberColumn(format="%.0f")})
    st.caption(f"{len(zones)} zone(s) dans {len(bons)} dessin(s). Pourcentages de surface à l'axe, pas de volume.")

    controles = [(d.fichier, k, f"{v:.2%}" if k.startswith("Superposition") else v)
                 for d in bons for k, v in (d.controle | {"Zones de déblai": len(d.zones)}).items()]
    controles += [(d.fichier, "Alerte", a) for d in bons for a in d.alertes]
    controles += [(n, "Non traité", e) for n, e in erreurs.items()]
    controles += [(n, "Légende", "Fichier utilisé comme légende") for n, _ in legendes]
    controles.append(("Tous", "Limite", "Pourcentages de surface à l'axe du profil en long, et non de volume"))
    lignes = [(noms[k], *k, trouves[k][1] if k in trouves else "calque") for k in noms]
    st.download_button("Télécharger l'Excel de toutes les zones", classeur_lot(zones, colonnes, lignes, controles),
                       "zones_deblai.xlsx", XLSX, type="primary")

# ==================================================================
# 7. Interface : un dessin en détail
# ==================================================================

def mode_detail():
    # ---------------------------------------------------------------- 1. fichier
    st.subheader("1. Profil en long")
    fichier = st.file_uploader("Fichier DWG ou DXF", type=["dwg", "dxf"])
    if fichier is None:
        st.info("Déposez le profil en long pour commencer.")
        st.stop()
    contenu = fichier.getvalue()
    empreinte = hashlib.md5(contenu).hexdigest()
    try:
        profil = charger(contenu, empreinte, Path(fichier.name).suffix.lower())
    except Exception as exc:
        st.error(f"Fichier illisible : {exc}")
        st.stop()
    for a_ in profil.avertissements:
        st.warning(a_)
    if not profil.lignes or not profil.formations:
        st.error("Le dessin ne contient pas à la fois des lignes et des formations hachurées.")
        st.stop()

    # ---------------------------------------------------------------- 2. lignes et calage
    st.subheader("2. Lignes et calage")
    c1, c2 = st.columns(2)
    idx = range(len(profil.lignes))
    nom_ligne = lambda i: profil.lignes[i].nom
    i_tn = c1.selectbox("Terrain naturel", idx, format_func=nom_ligne, key=f"tn{empreinte}",
                        index=deviner(profil.lignes, *TERRAIN)[0])
    i_pr = c2.selectbox("Ligne projet", idx, format_func=nom_ligne, key=f"pr{empreinte}",
                        index=deviner(profil.lignes, *PROJET)[0])
    if i_tn == i_pr:
        st.error("Choisissez deux lignes différentes pour le terrain naturel et le projet.")
        st.stop()

    cal = caler_pk(profil.reperes)
    if cal:
        st.caption(f"Calage PK proposé d'après {len(profil.reperes)} étiquettes « PK » du dessin "
                   f"(écart médian {cal[2]:.0f} m, dû au décalage des textes). À vérifier sur le profil ci-dessous.")
    else:
        st.warning("Aucun calage PK trouvé dans les textes : saisissez deux points, sinon les PK affichés "
                   "sont les abscisses du dessin. Les pourcentages, eux, n'en dépendent pas.")
    a0, b0 = cal[:2] if cal else (1.0, 0.0)
    xs_l = profil.lignes[i_tn].chaines[0][:, 0]
    xg, xd = float(xs_l.min()), float(xs_l.max())
    c = st.columns(5)
    x1 = c[0].number_input("X du point 1", value=xg, format="%.3f", key=f"x1{empreinte}{i_tn}")
    p1 = c[1].text_input("PK du point 1", value=format_pk(a0 * xg + b0), key=f"p1{empreinte}{i_tn}")
    x2 = c[2].number_input("X du point 2", value=xd, format="%.3f", key=f"x2{empreinte}{i_tn}")
    p2 = c[3].text_input("PK du point 2", value=format_pk(a0 * xd + b0), key=f"p2{empreinte}{i_tn}")
    exag0 = round(abs(a0) / profil.ech_y, 2) if profil.ech_y else 1.0
    if abs(exag0 - round(exag0)) < 0.01 * exag0:
        exag0 = float(round(exag0))  # la position des textes n'est pas exacte
    exag = c[4].number_input("Exagération verticale", value=max(exag0, 0.01), min_value=0.01, key=f"ex{empreinte}",
                             help="Échelle des hauteurs / échelle des longueurs, par exemple 10 pour un profil "
                                  "1/1000 – 1/100. Change les m², pas les pourcentages.")
    try:
        k1, k2 = lire_pk(p1), lire_pk(p2)
        a = (k2 - k1) / (x2 - x1)
        if a == 0:
            raise ZeroDivisionError
        b = k1 - a * x1
    except (ValueError, ZeroDivisionError):
        st.error("Calage invalide : il faut deux X et deux PK différents, par exemple 21+744.")
        st.stop()

    fenetre = None
    with st.expander("Le dessin contient plusieurs profils"):
        if st.checkbox("Limiter le calcul à une fenêtre du dessin", key=f"f{empreinte}"):
            pts = [q for i in (i_tn, i_pr) for q in profil.lignes[i].chaines]
            f = st.columns(4)
            fenetre = tuple(f[j].number_input(t, value=float(v), key=f"f{j}{empreinte}") for j, (t, v) in enumerate((
                ("X min", min(q[:, 0].min() for q in pts)), ("X max", max(q[:, 0].max() for q in pts)),
                ("Y min", min(q[:, 1].min() for q in pts)), ("Y max", max(q[:, 1].max() for q in pts)))))

    # ---------------------------------------------------------------- 3. formations
    st.subheader("3. Formations")
    st.caption("Donnez un nom à chaque formation. Deux lignes portant le même nom sont additionnées. "
               "En cas de superposition, la ligne la plus haute du tableau l'emporte.")
    hach = any(f.source == "hachure" for f in profil.formations)


    def nom_initial(f):
        """Libellé de la légende si elle existe, sinon nom du calque, complété par le motif ou la couleur si le calque porte plusieurs formations."""
        for g in [f, *profil.formations]:  # une petite tache prend le nom de sa formation
            if g.cle in profil.legende and (g.calque, g.motif) == (f.calque, f.motif):
                return f"{f.calque} : {profil.legende[g.cle]}"
        freres = [g for g in profil.formations if g.calque == f.calque]
        if len(freres) == 1:
            return f.calque
        suffixe = [f.couleur] if len({g.couleur for g in freres}) > 1 else []
        suffixe += [f.motif] if f.motif and len({g.motif for g in freres}) > 1 else []
        return " ".join([f.calque, *suffixe])


    grandes = {(f.calque, f.motif) for f in profil.formations if not est_symbole(f, xd - xg)}
    base = pd.DataFrame([{
        "Utiliser": (f.calque, f.motif) in grandes and (f.source == "hachure" or not hach),
        "Nom": nom_initial(f),
        "Calque": f.calque, "Couleur": f.couleur, "Motif": f.motif, "Type": f.source} for f in profil.formations])
    choix = st.data_editor(base, hide_index=True, width="stretch", key=f"form{empreinte}",
                           disabled=["Calque", "Couleur", "Motif", "Type"])
    actives = [(str(r.Nom).strip() or r.Calque, profil.formations[i].geom, r.Couleur)
               for i, r in enumerate(choix.itertuples()) if r.Utiliser]
    if not actives:
        st.error("Cochez au moins une formation.")
        st.stop()

    # ---------------------------------------------------------------- 4. zones
    try:
        tn = Ligne(profil.lignes[i_tn].chaines, fenetre)
        proj = Ligne(profil.lignes[i_pr].chaines, fenetre)
        deblai, limites = surface_deblai(tn, proj)
    except ValueError as exc:
        st.error(str(exc))
        st.stop()

    st.subheader("4. Zones de déblai")
    z = st.columns(2)
    ecart = z[0].number_input("Regrouper les zones séparées de moins de (m)", value=20.0, min_value=0.0)
    lmin = z[1].number_input("Ignorer les zones plus courtes que (m)", value=20.0, min_value=0.0)
    officiels = [(n, *sorted((a * u + b, a * v + b))) for n, u, v in profil.deblais]
    auto = completer_zones(officiels, zones_deblai(limites, a, b, lmin, ecart))
    if officiels:
        st.caption(f"{len(officiels)} déblai(s) lu(s) dans les cotations du dessin.")
    st.caption("Les autres zones sont détectées là où le terrain est au-dessus du projet. Vous pouvez corriger les noms et "
               "les PK, ajouter ou supprimer des lignes.")
    sig = hashlib.md5(repr((empreinte, auto)).encode()).hexdigest()
    tab = st.data_editor(
        pd.DataFrame([(n, format_pk(d), format_pk(f)) for n, d, f in auto],
                     columns=["Déblai", "PK début", "PK fin"], dtype=str),
        num_rows="dynamic", hide_index=True, width="stretch", key=f"zones{sig}")
    exact = {(n, format_pk(d), format_pk(f)): (d, f) for n, d, f in auto}
    zones = []
    for r in tab.itertuples(index=False):
        if any(pd.isna(v) or not str(v).strip() for v in r):
            continue
        try:
            d, f = exact.get(tuple(r)) or sorted((lire_pk(r[1]), lire_pk(r[2])))
            zones.append((str(r[0]), d, f))
        except ValueError:
            st.error(f"PK illisible pour {r[0]} : utilisez la forme 21+744.")
            st.stop()
    if not zones:
        st.error("Aucune zone de déblai : le projet est partout au-dessus du terrain. Vérifiez que le terrain et le projet n'ont pas été inversés.")
        st.stop()
    ordre = sorted(zones, key=lambda q: q[1])
    if any(v[1] < u[2] - 0.5 for u, v in zip(ordre, ordre[1:])):
        st.warning("Des zones se chevauchent : la ligne « Ensemble » compte deux fois la partie commune.")

    res, recouv = repartition(deblai, [(n, g) for n, g, _ in actives], zones, a, b, abs(a) / exag)

    # ---------------------------------------------------------------- 5. résultats
    st.subheader("5. Résultats")
    noms = list(dict.fromkeys(n for n, _, _ in actives))
    noms = [n for n in noms if any(r["surfaces"].get(n, 0) > 0 for r in res)]
    if any(r["surfaces"].get(NON_ATTRIBUE, 0) > 0 for r in res):
        noms.append(NON_ATTRIBUE)
    couleurs = {n: coul for n, _, coul in reversed(actives)}
    couleurs = {n: "#b8bec6" if c.lower() == "#ffffff" else c for n, c in couleurs.items()}  # blanc invisible ici
    couleurs[NON_ATTRIBUE] = "#d5dae0"
    # Deux formations de même couleur dans le dessin sont distinguées par une trame.
    trames, deja = {}, {}
    for n in couleurs:
        rang = deja.get(couleurs[n], 0)
        trames[n] = ("", "////", "....", "xxxx", "----")[rang % 5]
        deja[couleurs[n]] = rang + 1

    total = sum(r["total"] for r in res)
    ens = {n: sum(r["surfaces"].get(n, 0) for r in res) for n in noms}
    if total <= 0:
        st.error("Les zones saisies ne contiennent aucun déblai.")
        st.stop()
    if ens.get(NON_ATTRIBUE, 0) > 0.01 * total:
        st.warning(f"{ens[NON_ATTRIBUE] / total:.1%} du déblai n'est couvert par aucune formation cochée.")
    if recouv > 0.01:
        st.warning(f"Des formations se superposent sur {recouv:.1%} du déblai : vérifiez celles qui sont cochées.")

    pct = pd.DataFrame([{"Déblai": r["zone"], "PK début": format_pk(r["debut"]), "PK fin": format_pk(r["fin"]),
                         **{n: 100 * r["surfaces"].get(n, 0) / r["total"] if r["total"] else 0 for n in noms},
                         "Surface (m²)": r["total"]} for r in res]
                       + [{"Déblai": "Ensemble", "PK début": "", "PK fin": "",
                           **{n: 100 * v / total for n, v in ens.items()}, "Surface (m²)": total}])
    st.dataframe(pct, hide_index=True, width="stretch", column_config={
        **{n: st.column_config.NumberColumn(format="%.1f %%") for n in noms},
        "Surface (m²)": st.column_config.NumberColumn(format="%.0f")})
    if exag == 1 and not profil.ech_y:
        st.caption("Les m² supposent un profil sans exagération verticale. Si le vôtre en a une, saisissez-la à "
                   "l'étape 2 ; les pourcentages ne changent pas.")
    st.caption("Pourcentages de surface sur le profil en long, à l'axe. Ce ne sont pas des pourcentages de volume : "
               "ils n'en sont une approximation que si la largeur du déblai et les couches varient peu en travers.")

    fig, ax = plt.subplots(figsize=(13, 4.2))
    xa, xb = sorted(((zones[0][1] - b) / a, (zones[0][2] - b) / a))
    for _, d, f in zones:
        u, v = sorted(((d - b) / a, (f - b) / a))
        xa, xb = min(xa, u), max(xb, v)
    marge = 0.04 * (xb - xa)
    xx = pd.Series(sorted(set(tn.abscisses()) | set(proj.abscisses())))
    xx = xx[(xx >= xa - marge) & (xx <= xb + marge)].to_numpy()
    yt, yp = tn(xx), proj(xx)
    ymin, ymax = pd.Series([*yt, *yp]).min(), pd.Series([*yt, *yp]).max()
    dy = 0.15 * (ymax - ymin)
    cadre = box(xa - marge, ymin - dy, xb + marge, ymax + dy)
    for n, g, _ in reversed(actives):
        dessiner(ax, g.intersection(cadre), (a, b), facecolor=couleurs[n], alpha=0.25, lw=0)
        for _, d, f in zones:
            u, v = sorted(((d - b) / a, (f - b) / a))
            coupe = g.intersection(deblai).intersection(box(u, ymin - dy, v, ymax + dy))
            dessiner(ax, coupe, (a, b), facecolor=couleurs[n], hatch=trames[n], edgecolor="white", lw=0)
    ax.plot(a * xx + b, yt, color="#128a3a", lw=1.6, label="Terrain naturel")
    ax.plot(a * xx + b, yp, color="#1f4fd8", lw=1.6, label="Ligne projet")
    for n, d, f in zones:
        ax.axvspan(d, f, ymin=0, ymax=0.012, color=ENCRE)
        ax.text((d + f) / 2, ymax + 0.9 * dy, n, ha="center", va="top", fontsize=9, color=ENCRE)
    ax.set_xlim(*sorted((a * (xa - marge) + b, a * (xb + marge) + b)))
    ax.set_ylim(ymin - dy, ymax + dy)
    ax.xaxis.set_major_formatter(lambda v, _: format_pk(v))
    ax.set_xlabel("PK", fontsize=8, color=ENCRE)
    ax.set_ylabel("Y du dessin", fontsize=8, color=ENCRE)
    ax.set_title("Partie en déblai en couleurs vives, le reste du profil estompé", loc="left", fontsize=10, color=ENCRE)
    ax.legend(frameon=False, fontsize=8, loc="lower right")
    epurer(ax)
    fig.tight_layout()
    st.pyplot(fig)
    plt.close(fig)

    fig, ax = plt.subplots(figsize=(13, 0.9 + 0.42 * len(pct)))
    etiq = list(pct["Déblai"])
    gauche = [0.0] * len(pct)
    for n in noms:
        ax.barh(range(len(pct)), pct[n], left=gauche, height=0.6, color=couleurs[n], hatch=trames[n], edgecolor="white",
                lw=2, label=n)
        rvb = [int(couleurs[n][k:k + 2], 16) for k in (1, 3, 5)]
        clair = 0.299 * rvb[0] + 0.587 * rvb[1] + 0.114 * rvb[2] > 140
        for i, v in enumerate(pct[n]):
            if v >= 5:
                ax.text(gauche[i] + v / 2, i, f"{v:.0f} %", ha="center", va="center", fontsize=8,
                        color=ENCRE if clair else "white")
            gauche[i] += v
    ax.set_yticks(range(len(pct)), etiq)
    ax.invert_yaxis()
    ax.set_xlim(0, 100)
    ax.xaxis.set_major_formatter(lambda v, _: f"{v:.0f} %")
    ax.legend(frameon=False, fontsize=8, ncols=min(len(noms), 6), loc="lower left", bbox_to_anchor=(0, 1))
    epurer(ax)
    fig.tight_layout()
    st.pyplot(fig)
    plt.close(fig)

    hypo = [
        ("Fichier", fichier.name),
        ("Terrain naturel", profil.lignes[i_tn].nom), ("Ligne projet", profil.lignes[i_pr].nom),
        ("Calage", f"X = {x1:g} au PK {p1} ; X = {x2:g} au PK {p2}"), ("Exagération verticale", exag),
        ("Déblai", "Surface entre le terrain naturel et la ligne projet, là où le terrain est au-dessus"),
        ("Formations superposées", f"{recouv:.2%} du déblai ; la formation placée la plus haut dans la liste l'emporte"),
        ("Limite", "Pourcentages de surface à l'axe du profil en long, et non de volume"),
    ]
    st.download_button("Télécharger le classeur Excel", classeur(res, noms, hypo), "formations_deblai.xlsx", XLSX,
                       type="primary")

# ==================================================================
# 8. Page
# ==================================================================

def main():
    st.set_page_config(page_title="Zones de déblai", page_icon="⛰️", layout="wide")
    st.title("Zones de déblai et formations")
    st.caption("PK début, PK fin et pourcentage de chaque formation, pour chaque zone de déblai.")
    mode = st.segmented_control("Mode", ["Dossier de dessins", "Un dessin en détail"],
                                default="Dossier de dessins", label_visibility="collapsed")
    if mode == "Un dessin en détail":
        mode_detail()
    else:
        mode_dossier()


if __name__ == "__main__":
    main()
