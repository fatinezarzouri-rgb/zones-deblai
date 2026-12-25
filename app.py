"""Zones de déblai et pourcentages des formations — application Streamlit.

Entrée : profils en long géotechniques (DWG, DXF, dossier ou ZIP) et légende (PDF, PNG ou JPG).
Sortie : un seul classeur Excel, une ligne par zone de déblai (PK début, PK fin, % de chaque formation).

Le déblai est la surface entre le terrain naturel et la ligne projet, là où le terrain est au-dessus.
Les pourcentages sont des pourcentages de surface à l'axe, pas de volume.
"""
from __future__ import annotations

import base64
import difflib
import hashlib
import io
import os
import re
import tarfile
import tempfile
import unicodedata
import urllib.request
import zipfile
from collections import defaultdict
from dataclasses import dataclass, field
from pathlib import Path, PurePosixPath

import ezdxf
import numpy as np
import pandas as pd
import pymupdf
import pytesseract
import streamlit as st
from ezdxf import colors as dxf_colors
from ezdxf import path as dxf_path
from ezdxf import recover
from nodejs_wheel import node as call_node
from PIL import Image, ImageFilter, ImageOps
from openpyxl import Workbook
from openpyxl.styles import Alignment, Border, Font, PatternFill, Side
from openpyxl.utils import get_column_letter as L
from scipy import ndimage
from scipy.optimize import linear_sum_assignment
from shapely.geometry import LineString, MultiPolygon, Polygon, box
from shapely.ops import linemerge, unary_union
from shapely.validation import make_valid

os.environ.setdefault("OMP_THREAD_LIMIT", "1")  # Tesseract est bien plus rapide sur un seul fil
XLSX = "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet"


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
    return joindre([t for *_, t in sorted(
        (-y, x, t) for x, y, t in libelles if t and x1 - 0.1 * l <= x <= x1 + l and y0 <= y <= y1)])


def joindre(lignes):
    """Réunit les lignes d'un libellé ; « / » sépare deux noms, un simple espace suit une ligne coupée."""
    out = ""
    for t in lignes:
        out += (" / " if out and t[:1].isupper() else " " if out else "") + t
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


def _nom_a_droite(cadre, lignes):
    """Texte placé juste à droite d'un cartouche. lignes : [((x0, y0, x1, y1), texte)]."""
    x0, y0, x1, y1 = cadre
    l, h = x1 - x0, y1 - y0
    cand = [(q, t) for q, t in lignes if x1 - 0.2 * l <= q[0] <= x1 + 1.5 * max(l, h)
            and y0 - 0.1 * h <= (q[1] + q[3]) / 2 <= y1 + 0.1 * h]
    if not cand:
        return ""
    bord = min(q[0] for q, _ in cand)  # une seconde colonne de légende n'est pas reprise
    haut = float(np.median([q[3] - q[1] for q, _ in cand]))
    return joindre([t for _, t in sorted(((q[1], t) for q, t in cand if q[0] <= bord + max(3 * haut, 0.5 * l)))])


def _lire_page_pdf(page):
    """PDF vectoriel : [(couleur, nom)] à partir des dessins et des textes de la page."""
    lignes = [(tuple(l["bbox"]), "".join(q["text"] for q in l["spans"]).strip())
              for b in page.get_text("dict")["blocks"] for l in b.get("lines", [])]
    lignes = [(r, " ".join(t.split())) for r, t in lignes if t]
    if not lignes:
        return []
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
    aire = page.rect.width * page.rect.height
    return [(rvb, nom) for rvb, cadres in vus.items() for r in cadres
            if r.width >= 6 and r.height >= 4 and r.width * r.height < 0.05 * aire
            and (nom := _nom_a_droite(tuple(r), lignes))]


def _texte_du_cartouche(encre, cadre):
    """Lit le libellé à droite d'un cartouche. encre : niveaux de gris, texte sombre sur fond blanc."""
    x0, y0, x1, y1 = cadre
    l, h = x1 - x0, y1 - y0
    marge, bord = round(0.12 * h), max(3, round(0.06 * l))
    haut = max(0, y0 - marge)
    zone = encre[haut:y1 + marge + 1, x1 + 1:x1 + 1 + 8 * max(l, h)].copy()
    if zone.shape[1] < 3 * bord:
        return ""
    noir = zone < 255 - 0.4 * (255 - int(zone.min()))
    # Lignes de texte : bandes horizontales d'encre, sans tenir compte du trait du cadre, collé au texte.
    n_col = noir[:, bord:]
    utile = n_col[:, :max(2 * l, 3 * h)]
    bandes, _ = ndimage.label(utile.any(1))
    hauteurs = [b[0].stop - b[0].start for b in ndimage.find_objects(bandes)]
    if not hauteurs or max(hauteurs) < 5:
        return ""
    taille = float(np.median([v for v in hauteurs if v > 0.4 * max(hauteurs)]))
    texte = np.zeros(len(noir), bool)
    for (b,), v in zip(ndimage.find_objects(bandes), hauteurs):
        centre = haut + (b.start + b.stop) / 2
        if v > 0.25 * taille and y0 - 0.05 * h <= centre <= y1 + 0.05 * h:
            texte[max(b.start - 1, 0):b.stop + 1] = True
    if not texte.any():
        return ""
    cadre_col = np.nonzero(noir[marge:marge + h, :bord].mean(0) > 0.8)[0]  # trait vertical du cadre
    zone[~texte] = 255
    # Un grand vide marque la fin du libellé : au-delà commence une autre colonne de la légende.
    vide, fin, vu = 0, zone.shape[1], False
    for j, plein in enumerate((zone < 255 - 0.4 * (255 - int(zone.min())))[:, bord:].any(0), bord):
        vide = 0 if plein else vide + 1
        vu = vu or plein
        if (vu and vide > 0.9 * taille) or vide > 3 * taille:
            fin = j
            break
    if not vu:
        return ""
    zone = zone[:, :fin].astype(float)
    blanc = np.quantile(zone[texte], 0.9)  # fond ramené au blanc, texte au noir
    zone = (np.clip((zone - zone.min()) / max(blanc - zone.min(), 1), 0, 1) * 255).astype(np.uint8)
    lignes = []
    rangs, _ = ndimage.label(texte)
    for (b,) in ndimage.find_objects(rangs):
        ligne, essais = zone[b], []
        sans = ligne.copy()
        if len(cadre_col):
            c = cadre_col[-1] + 1
            sans[:, :c] = 255
            if (ligne[:, c:c + max(2, bord // 2)] < 128).any(0).all():  # le cadre touche le premier caractère
                essais.append(ligne)
        essais.append(sans)
        # Lecture retenue : la plus sûre, sans perdre de lettres. 1.6 : écritures étroites d'AutoCAD.
        lus = [_ocr(z, 40 / taille, etire) for z in essais for etire in (1.0, 1.6)]
        note, lu = max(lus, key=lambda q: q[0] * len(q[1]))
        if lu and note < 75:
            return ""  # libellé illisible : il sera demandé plutôt que deviné
        lignes.append(lu)
    return joindre([t for t in lignes if t])


def _ocr(zone, k, etire):
    """(confiance moyenne, texte) lu par Tesseract."""
    img = Image.fromarray(zone)
    img = img.resize((max(1, round(img.width * k * etire)), max(1, round(img.height * k))), Image.LANCZOS)
    d = pytesseract.image_to_data(ImageOps.expand(img, 30, 255), lang="fra", config="--psm 6",
                                  output_type=pytesseract.Output.DICT)
    lignes, notes = defaultdict(list), []
    for b, p, q, t, c in zip(d["block_num"], d["par_num"], d["line_num"], d["text"], d["conf"]):
        if float(c) >= 20 and re.search(r"\w", t):
            lignes[b, p, q].append(t.strip())
            notes += [float(c)] * len(t.strip())
    texte = " ".join(" ".join(m).strip(" |[]{}_") for m in lignes.values())
    if any(float(c) < 45 and len(re.findall(r"[^\W\d]", t)) >= 4 for t, c in zip(d["text"], d["conf"])):
        return 1.0, texte  # un mot entier est illisible
    return (float(np.mean(notes)) if notes else 0.0), texte


def _lire_image(img, couleurs):
    """Légende en image : [(couleur du cartouche, nom)], pour les cartouches proches des couleurs cherchées."""
    img = ImageOps.exif_transpose(img).convert("RGB")
    k = min(max(1.0, 2400 / img.width), 4.0)
    if k > 1:
        img = img.resize((round(img.width * k), round(img.height * k)), Image.LANCZOS)
    img.thumbnail((4000, 4000))
    gris = np.asarray(img.convert("L"))
    encre = 255 - gris if np.median(gris) < 128 else gris  # fond sombre d'AutoCAD
    # Un léger flou rend leur couleur aux traits fins abîmés par la compression JPG.
    a = np.asarray(img.filter(ImageFilter.GaussianBlur(img.width / 1600))).astype(np.int16)
    fond = np.median(a.reshape(-1, 3), axis=0)
    ecart = a - fond
    norme = np.sqrt((ecart ** 2).sum(-1))
    vif = (norme > 25) & (np.ptp(ecart, axis=-1) > 22)
    larg = max(5, round(0.012 * img.width))
    out = []
    # Chaque pixel coloré va à la couleur de dessin dont la direction, depuis le fond, est la plus proche :
    # un trait fin mélangé au fond garde sa direction même s'il perd son intensité.
    cibles = np.array([_rvb(c) for c in couleurs], float) - fond
    dirs = cibles / np.linalg.norm(cibles, axis=1, keepdims=True)
    ys, xs = np.nonzero(vif)
    if not len(ys) or not len(dirs):
        return out
    cos = (ecart[ys, xs] / norme[ys, xs][:, None]) @ dirs.T
    choix, ok = cos.argmax(1), cos.max(1) > 0.97
    for i in range(len(dirs)):
        m = np.zeros(vif.shape, bool)
        sel = ok & (choix == i)
        m[ys[sel], xs[sel]] = True
        blocs, _ = ndimage.label(ndimage.binary_dilation(m, np.ones((3, 3)), iterations=larg))
        for j, (sy, sx) in enumerate(ndimage.find_objects(blocs), 1):
            dedans = m[sy, sx] & (blocs[sy, sx] == j)
            if dedans.sum() < 0.01 * dedans.size:
                continue
            yy, xx = np.nonzero(dedans)
            r = (sx.start + xx.min(), sy.start + yy.min(), sx.start + xx.max(), sy.start + yy.max())
            l, h = r[2] - r[0], r[3] - r[1]
            if l < 0.015 * img.width or h < 0.008 * img.width or l * h > 0.15 * vif.size or l > 8 * h or h > 4 * l:
                continue
            if any(min(r[2], q[2]) > max(r[0], q[0]) and min(r[3], q[3]) > max(r[1], q[1]) for _, q, _ in out):
                continue  # même cartouche déjà vu avec une couleur voisine
            # Moyenne de l'intérieur du cartouche : elle garde la teinte exacte malgré les traits fins et le JPG.
            m1, m2 = round(0.1 * l), round(0.12 * h)
            teinte = ecart[r[1] + m2:r[3] - m2 + 1, r[0] + m1:r[2] - m1 + 1].reshape(-1, 3).mean(0)
            force = np.linalg.norm(teinte)
            if force < 1:
                continue
            c = int((dirs @ (teinte / force)).argmax())
            rvb = tuple(fond + teinte / force * np.linalg.norm(cibles[c]))
            out.append((rvb, r, l * h))
    grand = max((q[2] for q in out), default=0)  # les petits symboles (sondages, nappe) ne sont pas des formations
    return [(rvb, nom) for rvb, r, s in out if s > 0.3 * grand and (nom := _texte_du_cartouche(encre, r))]


def lire_legende(nom, contenu: bytes, couleurs):
    """[(couleur, nom)] de chaque cartouche d'une légende PDF, PNG ou JPG."""
    if not nom.lower().endswith(".pdf"):
        return _lire_image(Image.open(io.BytesIO(contenu)), couleurs)
    out = []
    with pymupdf.open(stream=contenu, filetype="pdf") as doc:
        for page in doc:
            lus = _lire_page_pdf(page)
            if not lus:  # page scannée, ou textes dessinés en traits
                p = page.get_pixmap(dpi=min(200, int(72 * 5000 / max(page.rect.width, page.rect.height))))
                lus = _lire_image(Image.frombytes("RGB", (p.width, p.height), p.samples), couleurs)
            out += lus
    return out


def corriger(nom, textes):
    """Rétablit l'orthographe d'un libellé lu dans une image si le même texte est écrit dans les dessins."""
    propres = {t for t in textes if len(t) > 3 and re.search(r"[^\W\d]{3}", t)}
    out = []
    for partie in nom.split(" / "):
        mots, i, lu = partie.split(), 0, []
        while i < len(mots):  # le libellé peut réunir plusieurs lignes du dessin
            choix = (0.0, mots[i], i + 1)
            for k in range(len(mots), i, -1):
                morceau = " ".join(mots[i:k])
                for t in difflib.get_close_matches(morceau, propres, 1, 0.8):
                    r = difflib.SequenceMatcher(None, morceau, t).ratio()
                    if (r + 0.02 * (k - i)) > choix[0]:
                        choix = (r + 0.02 * (k - i), t.strip(), k)
            lu.append(choix[1])
            i = choix[2]
        out.append(" ".join(lu))
    return " / ".join(out)


def nommer(formations, cartouches, seuil=24.0, seuil_doute=50.0):
    """Associe les cartouches aux formations {(calque, couleur)} : {(calque, couleur): (nom, sûr)}.

    Chaque cartouche ne sert qu'une fois. Au-delà de `seuil`, la ressemblance est douteuse (image JPG
    compressée, couleur différente) : le nom est proposé, à vérifier. Une couleur portée par deux
    calques n'est pas tranchée.
    """
    couleurs = sorted({k for _, k in formations})
    uniques = {}
    for rvb, nom in cartouches:
        uniques.setdefault(nom, rvb)
    noms = list(uniques)
    if not couleurs or not noms:
        return {}
    d = np.array([[np.linalg.norm(np.subtract(_rvb(c), uniques[n])) for n in noms] for c in couleurs])
    par_couleur = {couleurs[i]: (noms[j], bool(d[i, j] <= seuil))
                   for i, j in zip(*linear_sum_assignment(np.minimum(d, 200))) if d[i, j] <= seuil_doute}
    out = {}
    for calque, coul in formations:
        if coul in par_couleur and len({c for c, k in formations if k == coul}) == 1:
            out[calque, coul] = par_couleur[coul]
    # Un même calque dessiné dans une autre couleur sur un autre plan garde le même nom.
    for calque, coul in formations:
        memes = {n for (c, _), (n, sur) in out.items() if c == calque and sur}
        if calque != "0" and len(memes) == 1 and not out.get((calque, coul), ("", False))[1]:
            out[calque, coul] = (memes.pop(), True)
    return out


# ==================================================================
# 4. Traitement de plusieurs dessins
# ==================================================================

EXTENSIONS = (".dwg", ".dxf", ".pdf", ".png", ".jpg", ".jpeg")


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
    if i == j or "défaut" in (ci, cj):
        d.erreur = "Terrain naturel ou ligne projet non reconnus. Renommez leurs calques, par exemple « TN » et « PROJET »."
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
    """Noms lus dans la légende dessinée d'un DWG, étendus aux autres dessins par le calque."""
    par_cle, par_calque = {}, defaultdict(set)
    for d in dessins:
        for f in d.formations:
            if f.cle in d.profil.legende:
                par_cle.setdefault(cle(f), d.profil.legende[f.cle])
                par_calque[f.calque].add(d.profil.legende[f.cle])
    out = {}
    for k in {cle(f) for d in dessins for f in d.formations}:
        if k in par_cle:
            out[k] = par_cle[k]
        elif k[0] != "0" and len(par_calque[k[0]]) == 1:
            out[k] = next(iter(par_calque[k[0]]))
    return out


def utiles(d):
    """Formations réellement présentes dans le déblai (plus de 0,05 % de sa surface)."""
    return [f for f in d.formations if f.geom.intersection(d.deblai).area > 5e-4 * max(d.deblai.area, 1e-12)]


def hauteur_max(d, debut, fin):
    """Hauteur maximale de déblai (m) et son PK."""
    x0, x1 = sorted(((debut - d.b) / d.a, (fin - d.b) / d.a))
    x = np.concatenate([d.tn.abscisses(), d.proj.abscisses(), np.linspace(x0, x1, 2000)])
    x = np.unique(x[(x >= x0) & (x <= x1)])
    h = np.nan_to_num((d.tn(x) - d.proj(x)) * d.ech_y, nan=-np.inf)
    i = int(h.argmax())
    return max(float(h[i]), 0.0), float(d.a * x[i] + d.b)


def resultats(dessins, noms):
    """Une ligne par zone de déblai, triée par PK. noms : {(calque, couleur): nom}."""
    out = []
    for d in dessins:
        if d.erreur or not d.zones:
            continue
        res, recouv = repartition(d.deblai, [(noms.get(cle(f), f.calque), f.geom) for f in utiles(d)],
                                      d.zones, d.a, d.b, d.ech_y)
        if recouv > 0.01:
            d.alertes.append(f"Des hachures se superposent sur {recouv:.0%} du déblai.")
        cotes = {n for n, *_ in d.profil.deblais}
        for r in res:
            if r["total"] <= 0:
                d.alertes.append(f"{r['zone']} est coté en déblai mais le terrain n'y dépasse pas le projet.")
                continue
            h, pk_h = hauteur_max(d, r["debut"], r["fin"])
            out.append(r | {"fichiers": [d.fichier], "hmax": h, "pk_hmax": pk_h,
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
            if z["hmax"] > p["hmax"]:
                p["hmax"], p["pk_hmax"] = z["hmax"], z["pk_hmax"]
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
FIN = Side(style="thin", color="000000")
BORDURE = Border(left=FIN, right=FIN, top=FIN, bottom=FIN)


def tableau(zones, noms):
    """(titres, lignes) du tableau : une ligne par zone de déblai, puis l'ensemble s'il y en a plusieurs."""
    remarques = any(z["remarque"] for z in zones)
    titres = ["Fichier", "Déblai", "PK début", "PK fin", "Longueur (m)", "Hauteur max (m)",
              "PK hauteur max", *noms, "Total"] + ["Remarque"] * remarques
    lignes = []
    for z in zones:
        parts = [z["surfaces"].get(n, 0.0) / z["total"] for n in noms]
        lignes.append([" + ".join(z["fichiers"]), z["zone"], format_pk(z["debut"]), format_pk(z["fin"]),
                       z["fin"] - z["debut"], z["hmax"], format_pk(z["pk_hmax"]), *parts, sum(parts)]
                      + [z["remarque"]] * remarques)
    if len(zones) > 1:
        total, haut = sum(z["total"] for z in zones), max(zones, key=lambda z: z["hmax"])
        parts = [sum(z["surfaces"].get(n, 0.0) for z in zones) / total for n in noms]
        lignes.append(["Ensemble", "", "", "", sum(z["fin"] - z["debut"] for z in zones), haut["hmax"],
                       format_pk(haut["pk_hmax"]), *parts, sum(parts)] + [""] * remarques)
    return titres, lignes


def classeur(zones, noms) -> bytes:
    """Classeur d'une seule feuille : le tableau des zones de déblai, avec bordures."""
    titres, lignes = tableau(zones, noms)
    wb = Workbook()
    ws = wb.active
    ws.title = "Zones de déblai"
    for j, t in enumerate(titres, 1):
        c = ws.cell(1, j, t)
        c.font, c.fill = Font(bold=True, color="FFFFFF"), TETE
    for i, l in enumerate(lignes, 2):
        for j, v in enumerate(l, 1):
            c = ws.cell(i, j, v)
            c.number_format = {5: "#,##0", 6: "0.0"}.get(j, "0.0%" if isinstance(v, float) else "General")
            if l[0] == "Ensemble":
                c.font = Font(bold=True)
    for ligne in ws.iter_rows():
        for c in ligne:
            c.border = BORDURE
            c.alignment = Alignment(horizontal="center", vertical="center", wrap_text=True)
    ws.row_dimensions[1].height = 48
    for j, t in enumerate(titres, 1):
        ws.column_dimensions[L(j)].width = 24 if j == 1 else 40 if t == "Remarque" else 13 if j <= 7 else 18
    ws.freeze_panes = "C2"
    ws.page_setup.orientation, ws.page_setup.fitToWidth, ws.page_setup.fitToHeight = "landscape", 1, 0
    ws.sheet_properties.pageSetUpPr.fitToPage = True
    buf = io.BytesIO()
    wb.save(buf)
    return buf.getvalue()


# ==================================================================
# 6. Interface
# ==================================================================

@st.cache_resource(show_spinner="Lecture du dessin…", max_entries=60)
def charger(_contenu: bytes, empreinte: str, extension: str):
    return lire_dessin(_contenu, extension)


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


def _noms_legende(legendes, formations, couleurs, textes):
    """Noms lus dans les légendes PDF, PNG ou JPG."""
    cartouches = []
    for nom, contenu in legendes:
        try:
            lus = lire_cartouches(contenu, hashlib.md5(contenu).hexdigest(), nom, tuple(sorted(couleurs)))
        except Exception as exc:
            st.error(f"Légende {nom} illisible : {exc}")
            continue
        if not lus:
            st.warning(f"Aucune formation reconnue dans la légende {nom}.")
        cartouches += [(rvb, corriger(t, textes)) for rvb, t in lus]
    return nommer(formations, cartouches)


@st.cache_data(show_spinner="Lecture de la légende…", max_entries=20)
def lire_cartouches(_contenu: bytes, empreinte: str, nom: str, couleurs: tuple):
    return [(tuple(map(float, rvb)), t) for rvb, t in lire_legende(nom, _contenu, couleurs)]


def interface():
    dossier = st.toggle("Choisir un dossier entier", value=False)
    c1, c2 = st.columns(2)
    types = ["dwg", "dxf", "zip"]
    images = ["pdf", "png", "jpg", "jpeg"]
    depots = c1.file_uploader("Dossier des profils" if dossier else "Profils en long (DWG, DXF ou ZIP)",
                              type=types + images if dossier else types, key=f"profils{dossier}",
                              accept_multiple_files="directory" if dossier else True)
    legs = c2.file_uploader("Légende (PDF, PNG ou JPG)", type=images, accept_multiple_files=True)
    if not depots:
        return
    try:
        fichiers = deplier([(f.name, f.getvalue()) for f in depots])
    except Exception as exc:
        st.error(f"Archive ZIP illisible : {exc}")
        return
    est_dessin = lambda n: n.lower().endswith((".dwg", ".dxf"))
    # Dans un dossier, seuls les PDF et images nommés « légende » sont lus comme légende, sauf s'il n'y en a qu'un.
    autres = [q for q in fichiers if not est_dessin(q[0])]
    nommes = [q for q in autres if "legende" in _sans_accent(q[0])]
    legendes = [(f.name, f.getvalue()) for f in legs] or nommes or (autres if len(autres) == 1 else [])
    lus, erreurs = _lire([q for q in fichiers if est_dessin(q[0])])
    dessins = [analyser(n, p) for n, p in lus]
    erreurs |= {d.fichier: d.erreur for d in dessins if d.erreur}
    for nom, e in erreurs.items():
        st.error(f"{nom} : {e}")
    bons = [d for d in dessins if not d.erreur]

    formations = {cle(f) for d in bons for f in utiles(d)}
    couleurs = {f.couleur for d in bons for f in d.formations}
    trouves = {k: (v, True) for k, v in noms_des_dessins(bons).items() if k in formations}
    if legendes and formations:
        textes = {" ".join(t.split()) for d in bons for *_, t in d.profil.libelles}
        for k, (nom, sur) in _noms_legende(legendes, formations, couleurs, textes).items():
            # Le texte écrit dans le DWG est exact : il prime sur une lecture douteuse ou presque identique.
            ecrit = trouves[k][0] if k in trouves else ""
            if not ecrit or (sur and difflib.SequenceMatcher(None, nom, ecrit).ratio() < 0.5):
                trouves[k] = (nom, sur)
    noms = _saisir_noms(formations, trouves)

    zones = resultats(bons, noms)
    for d in bons:
        for a in d.alertes:
            st.warning(f"{d.fichier} : {a}")
        if not d.zones:
            st.info(f"{d.fichier} : aucun déblai, le projet reste au-dessus du terrain.")
    if not zones:
        return
    presents = {n for z in zones for n, v in z["surfaces"].items() if v > 0}
    colonnes = sorted(presents - {NON_ATTRIBUE}, key=lambda n: -sum(z["surfaces"].get(n, 0) for z in zones))
    if NON_ATTRIBUE in presents:
        colonnes.append(NON_ATTRIBUE)
        st.warning("Une partie du déblai n'est couverte par aucune hachure : colonne « Non attribué ».")
    titres, lignes = tableau(zones, colonnes)
    df = pd.DataFrame(lignes, columns=titres)
    st.dataframe(df.style.format({"Longueur (m)": "{:.0f}", "Hauteur max (m)": "{:.1f}",
                                  **{n: "{:.1%}" for n in [*colonnes, "Total"]}}), hide_index=True, width="stretch")
    st.caption("Pourcentages de surface sur le profil en long, pas de volume.")
    st.download_button("Télécharger l'Excel", classeur(zones, colonnes), "zones_deblai.xlsx", XLSX, type="primary")


def _saisir_noms(formations, trouves):
    """Affiche la couleur et le nom de chaque formation ; un nom absent ou douteux est signalé."""
    # Une formation dessinée dans deux couleurs, mais de même calque et de même nom, n'est montrée qu'une fois.
    groupes = {}
    for k in sorted(formations):
        groupes.setdefault((k[0], trouves[k][0]) if k in trouves else k, []).append(k)
    if groupes:
        st.markdown("**Formations en déblai**")
    if any(k not in trouves for k in formations):
        st.warning("Un nom n'a pas été trouvé dans la légende : écrivez-le sous sa couleur.")
    if any(not sur for _, sur in trouves.values()):
        st.warning("Un nom est à vérifier : sa couleur dans la légende diffère de celle du dessin.")
    noms, cols = {}, st.columns(4)
    for i, cles in enumerate(groupes.values()):
        nom, sur = trouves.get(cles[0], ("", False))
        with cols[i % 4]:
            st.markdown(f'<div style="height:14px;border:1px solid #888;background:{cles[0][1]}"></div>',
                        unsafe_allow_html=True)
            etiquette = "Nom" if sur else "Nom à vérifier" if nom else "Nom à écrire"
            saisi = st.text_input(etiquette, value=nom, key=f"nom{cles[0]}{nom}").strip()
        for k in cles:
            noms[k] = saisi or f"Formation {i + 1} sans nom"
    return noms


def _sans_accent(t):
    return unicodedata.normalize("NFKD", t).encode("ascii", "ignore").decode().lower()


# ==================================================================
# 7. Page
# ==================================================================

def main():
    st.set_page_config(page_title="Zones de déblai", page_icon="⛰️", layout="wide")
    st.title("Zones de déblai et formations")
    st.caption("PK début, PK fin et pourcentage de chaque formation, pour chaque zone de déblai.")
    interface()


if __name__ == "__main__":
    main()
