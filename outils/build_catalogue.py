#!/usr/bin/env python3
# Catalogue Sway : extrait d'OpenStreetMap tout ce dont les filtres ont besoin (sauf les rues, lues sur la carte),
# rangé en petits fichiers par carré de 0,05° (~5 km), publiés sur GitHub Pages.
# Usage :  build_catalogue.py <pays> <catalogue.osm.pbf> <lignes.osm.pbf> <contour.poly> <dossier_sortie>
#          build_catalogue.py --manifest <dossier_sortie>
import sys, os, json, math, re, time, gzip
import osmium
import numpy as np
from PIL import Image, ImageDraw, ImageFilter
N = 600                              # trame des arbres : 600 x 600 pixels par carré (~9 m x 6,5 m)
N2 = 300                             # trame verdure et eau : 300 x 300 (~18 m x 13 m), largement assez fin

CELL = 0.05
SCALE = 100000                       # positions en 1/100 000 de degré (~1 m) depuis le coin du carré
DIETS = ["halal", "vegetarian", "vegan", "gluten_free", "kosher"]
MODE = {"subway": "metro", "monorail": "metro", "tram": "tram", "train": "train", "light_rail": "train", "bus": "bus", "trolleybus": "bus"}
FOOD_A = re.compile(r"^(restaurant|cafe|fast_food|ice_cream)$"); FOOD_S = re.compile(r"^(bakery|pastry|confectionery)$")
CULT_T = re.compile(r"^(museum|gallery|attraction|artwork|viewpoint)$"); CULT_A = re.compile(r"^(theatre|arts_centre|library|place_of_worship|fountain|public_bookcase)$")
GREEN = lambda t: t.get("leisure") in ("park", "garden", "nature_reserve") or t.get("landuse") in ("forest", "recreation_ground", "cemetery", "village_green") or t.get("natural") in ("wood", "scrub")
WATER = lambda t: t.get("waterway") in ("river", "canal", "stream", "riverbank") or t.get("natural") in ("water", "coastline", "beach")

def cell_of(la, lo): return "%d_%d" % (math.floor(la / CELL), math.floor(lo / CELL))
def origin(key): i, j = map(int, key.split("_")); return i * CELL, j * CELL
def dist(a, b): return math.hypot((a[0] - b[0]) * 110540, (a[1] - b[1]) * 111320 * math.cos(a[0] * .01745))

# même règle que l'appli (poiOf)
# nom affiché quand la carte n'en donne pas : dans la langue du pays
NOMS = {
    "france": {"wc": "Toilettes publiques", "water": "Point d’eau potable", "pharm": "Pharmacie", "atm": "Distributeur de billets",
               "convenience": "Épicerie", "supermarket": "Épicerie", "flor": "Fleuriste", "play": "Aire de jeux", "dog": "Parc à chiens",
               "hut": "Refuge", "spring": "Source", "picnic": "Aire de pique-nique", "wfall": "Cascade"},
    "italy":  {"wc": "Bagni pubblici", "water": "Acqua potabile", "pharm": "Farmacia", "atm": "Bancomat",
               "convenience": "Alimentari", "supermarket": "Supermercato", "flor": "Fioraio", "play": "Parco giochi", "dog": "Area cani",
               "hut": "Rifugio", "spring": "Sorgente", "picnic": "Area picnic", "wfall": "Cascata"},
    "spain":  {"wc": "Aseos públicos", "water": "Agua potable", "pharm": "Farmacia", "atm": "Cajero automático",
               "convenience": "Tienda de alimentación", "supermarket": "Supermercado", "flor": "Floristería", "play": "Parque infantil", "dog": "Parque para perros",
               "hut": "Refugio", "spring": "Fuente", "picnic": "Área de pícnic", "wfall": "Cascada"},
}
NOM = NOMS["france"]   # remplacé par la langue du pays en cours de construction (voir build)

def _poi_of(t):
    a = t.get("amenity"); n = t.get("name")
    if a == "toilets": return {"c": "wc", "k": "toilets", "n": n or NOM["wc"]}
    if a == "drinking_water" or (a == "fountain" and t.get("drinking_water") == "yes"): return {"c": "water", "k": "drinking_water", "n": n or NOM["water"]}
    # services pratiques, courses, famille : un nom par défaut quand la carte n'en donne pas
    if a == "pharmacy": return {"c": "pharm", "k": "pharmacy", "n": n or NOM["pharm"]}
    if a == "atm" or (a == "bank" and t.get("atm") == "yes"): return {"c": "atm", "k": "atm", "n": n or t.get("operator") or t.get("brand") or NOM["atm"]}
    s = t.get("shop")
    if s in ("convenience", "supermarket"): return {"c": "groc", "k": s, "n": n or t.get("brand") or NOM[s]}
    if s == "florist": return {"c": "flor", "k": "florist", "n": n or NOM["flor"]}
    l = t.get("leisure")
    if l == "playground": return {"c": "play", "k": "playground", "n": n or NOM["play"]}
    if l == "dog_park": return {"c": "dog", "k": "dog_park", "n": n or NOM["dog"]}
    # randonnée : sommets, cascades, refuges et cabanes, sources, aires de pique-nique
    nat = t.get("natural"); tou = t.get("tourism")
    if nat == "peak" and n:
        e = (t.get("ele") or "").split(".")[0].replace(" ", "")
        return {"c": "peak", "k": "peak", "n": n + (" · %s m" % e if e.isdigit() else "")}
    if t.get("waterway") == "waterfall": return {"c": "wfall", "k": "waterfall", "n": n or NOM["wfall"]}
    if tou in ("alpine_hut", "wilderness_hut") or (a == "shelter" and t.get("shelter_type") in ("basic_hut", "lean_to", "weather_shelter")):
        return {"c": "hut", "k": tou or "shelter", "n": n or NOM["hut"]}
    if nat == "spring" and t.get("access") not in ("private", "no"): return {"c": "spring", "k": "spring", "n": n or NOM["spring"]}
    if tou == "picnic_site": return {"c": "picnic", "k": "picnic_site", "n": n or NOM["picnic"]}
    if not n: return None
    if FOOD_A.match(a or "") or FOOD_S.match(t.get("shop") or ""):
        return {"c": "food", "k": a or t.get("shop"), "n": n, "cu": t.get("cuisine", ""), "d": ",".join(x for x in DIETS if t.get("diet:" + x) in ("yes", "only", "limited"))}
    if t.get("leisure") in ("park", "garden"): return {"c": "read", "k": t["leisure"], "n": n}
    if a == "public_bookcase": return {"c": "read", "k": a, "n": n}
    if (t.get("tourism") and CULT_T.match(t["tourism"])) or t.get("historic") or (a and CULT_A.match(a)):
        return {"c": "cult", "k": t.get("tourism") or a or ("h:" + t["historic"]), "n": n}
    return None

def poi_of(t):
    # horaires d'ouverture (opening_hours d'OpenStreetMap), ajoutés seulement quand ils existent
    q = _poi_of(t)
    if q and t.get("opening_hours"): q["oh"] = t["opening_hours"].strip()[:200]
    return q

# Sésame (chasse au trésor) : lieux publics qui peuvent servir de trésor, rangés à part (« x ») pour ne rien changer aux autres fonctions
SES_KIOSQUE = {"france": "Kiosque", "italy": "Chiosco", "spain": "Quiosco"}
# boîtes à livres sans nom : nom générique dans la langue du pays
SES_LIVRES = {"france": "Boîte à livres", "italy": "Casetta dei libri", "spain": "Biblioteca libre", "germany": "Bücherschrank", "switzerland": "Book exchange",
              "luxembourg": "Boîte à livres", "united-kingdom": "Book exchange", "austria": "Bücherschrank", "belgium": "Book exchange", "netherlands": "Minibieb",
              "ireland-and-northern-ireland": "Book exchange", "portugal": "Biblioteca de rua", "denmark": "Bogbytte", "monaco": "Boîte à livres", "andorra": "Biblioteca lliure"}
# ruelles et enclaves (villas, cités, cours…) : seulement si elles sont marquées ouvertes au public
SES_ENCLAVE = re.compile(r"(?i)^(villa|cit[ée]|cour|impasse|hameau|passage|corte|cortile|vicolo|pasaje|callej[oó]n|p[aá]tio|beco|hof|gasse|g[aå]rd|steeg|hofje)\b|\b(mews|court|yard|close|hof|hofje|gang)$")
def ses_oh(t): return (t.get("opening_hours") or "").strip()[:200]
def ses_plus(t, country, n, w):
    """Nouveaux trésors : panoramas, lieux de vie, pépites d'architecture, ruelles ouvertes, boîtes à livres."""
    a = t.get("amenity"); tm = t.get("tourism"); mm = t.get("man_made"); oh = ses_oh(t)
    # jamais d'ambassade ni de lieu diplomatique
    if a == "embassy" or t.get("office") == "diplomatic" or "diplomatic" in t: return None
    # panoramas et « bout du monde » (ouverts en permanence)
    if tm == "viewpoint" and n: return ["viewpoint", n, w, ""]
    if mm == "pier" and n: return ["pontoon" if t.get("floating") == "yes" else "pier", n, w, ""]
    if (t.get("waterway") == "waterfall" or t.get("natural") == "waterfall") and n: return ["waterfall", n, w, ""]
    if mm == "lighthouse" and n: return ["lighthouse", n, w, ""]
    # interaction
    if a == "public_bookcase": return ["bookcase", n or SES_LIVRES.get(country, "Book exchange"), w, ""]
    # lieux de vie toujours accessibles
    if t.get("place") == "square" and n and (t.get("heritage") or t.get("historic") or w): return ["square", n, w, ""]
    if t.get("leisure") == "garden" and t.get("garden:type") == "botanical" and n: return ["botanical", n, w, oh]
    # lieux de vie avec horaires : gardés seulement si leurs horaires sont connus (le site vérifie qu'ils sont ouverts pendant la chasse)
    if n and oh:
        if a == "marketplace": return ["market", n, w, oh]
        if t.get("covered") == "yes" and t.get("highway") in ("footway", "pedestrian", "corridor", "service") and re.search(r"(?i)\b(passage|galerie|galleria|arcade|pasaje)\b", n): return ["passage", n, w, oh]
        if tm == "gallery" or a == "arts_centre": return ["gallery", n, w, oh]
        if a == "library": return ["library", n, w, oh]
        if a == "theatre": return ["theatre", n, w, oh]
        if t.get("building") == "cloister" or t.get("historic") == "cloister": return ["cloister", n, w, oh]
    # ruelles, villas, cités, cours… : uniquement si elles sont marquées ouvertes au public
    if n and t.get("highway") and (t.get("access") in ("yes", "permissive") or t.get("foot") in ("yes", "permissive", "designated")) and SES_ENCLAVE.search(n) and t.get("barrier") not in ("gate",):
        return ["enclave", n, w, ""]
    # adresses mythiques : commerces, artisans, cafés, restaurants, salles et hôtels uniques (fiche Wikipédia ou Wikidata, ou patrimoine),
    # jamais une chaîne, un grand magasin ni une attraction touristique ; le trésor est la devanture, vue de la rue, à toute heure
    myth = t.get("wikipedia") or t.get("wikidata") or t.get("heritage")
    if n and myth and not t.get("brand") and not t.get("brand:wikidata") and tm != "attraction" and t.get("shop") != "department_store":
        k = {"cafe": "mcafe", "restaurant": "mresto", "bar": "mbar", "pub": "mbar", "biergarten": "mbar", "ice_cream": "mglace", "cinema": "mcine", "theatre": "mtheatre",
             "nightclub": "mcabaret", "music_venue": "msalle", "pharmacy": "mpharma"}.get(a)
        if not k and tm == "hotel": k = "mhotel"
        if not k and t.get("shop"): k = {"books": "mlib", "pastry": "mpat", "bakery": "mboul", "chocolate": "mchoc", "confectionery": "mchoc"}.get(t.get("shop"), "mbout")
        if not k and t.get("craft"): k = "matel"
        if k: return [k, n, w, ""]
    # pépites d'architecture : architecte connu, style marqué ou patrimoine classé ; pas les lieux très touristiques ni les lieux de culte ; la façade se voit depuis la rue
    if n and t.get("building") and (t.get("architect") or t.get("building:architecture") or t.get("heritage")) and tm not in ("attraction", "museum") \
       and a != "place_of_worship" and t.get("building") not in ("church", "cathedral", "chapel", "mosque", "synagogue", "temple", "castle", "train_station"):
        return ["facade", n, w, ""]
    return None
def ses_of(t, country):
    if t.get("access") in ("private", "no") or t.get("foot") in ("private", "no"): return None
    n = t.get("name"); a = t.get("amenity"); h = t.get("historic"); w = (t.get("wikipedia") or "")[:120]
    if a == "fountain" and n: return ["fountain", n, w]
    if h in ("monument", "memorial", "statue", "obelisk", "bust") and n: return [{"bust": "statue"}.get(h, h), n, w]
    if t.get("tourism") == "artwork" and n:
        at = t.get("artwork_type") or ""
        if at in ("statue", "bust"): return ["statue", n, w]
        if at == "sculpture": return ["sculpture", n, w]
    if t.get("leisure") == "bandstand": return ["bandstand", n or SES_KIOSQUE.get(country, "Kiosque"), w]
    if t.get("man_made") == "obelisk" and n: return ["obelisk", n, w]
    if a == "clock" and n: return ["clock", n, w]
    return ses_plus(t, country, n, w)

def is_stop(t): return t.get("highway") == "bus_stop" or "public_transport" in t or t.get("railway") in ("station", "halt", "tram_stop")
def stop_modes(t):
    md = set()
    if t.get("railway") == "tram_stop" or t.get("tram") == "yes": md.add("tram")
    if t.get("station") == "subway" or t.get("subway") == "yes": md.add("metro")
    if (t.get("railway") in ("station", "halt") and t.get("station") != "subway" and not t.get("subway")) or t.get("train") == "yes" or t.get("station") == "train" or t.get("light_rail") == "yes": md.add("train")
    if t.get("highway") == "bus_stop" or t.get("bus") == "yes" or t.get("trolleybus") == "yes": md.add("bus")
    return md

def simplify(pts, tol):
    # Douglas-Peucker (pts : [(la,lo)], tol en mètres)
    if len(pts) < 3: return pts
    if pts[0] == pts[-1] and len(pts) > 3:  # anneau fermé : on le coupe en deux au point le plus éloigné du départ
        m = max(range(len(pts)), key=lambda i: dist(pts[0], pts[i]))
        return simplify(pts[:m + 1], tol)[:-1] + simplify(pts[m:], tol)
    keep = [False] * len(pts); keep[0] = keep[-1] = True; st = [(0, len(pts) - 1)]
    while st:
        a, b = st.pop(); A, B = pts[a], pts[b]; bi, bd = -1, tol
        kx = math.cos(A[0] * .01745); dx, dy = (B[1] - A[1]) * kx * 111320, (B[0] - A[0]) * 110540; L = math.hypot(dx, dy) or 1
        for i in range(a + 1, b):
            px, py = (pts[i][1] - A[1]) * kx * 111320, (pts[i][0] - A[0]) * 110540
            d = abs(px * dy - py * dx) / L
            if d > bd: bi, bd = i, d
        if bi >= 0: keep[bi] = True; st += [(a, bi), (bi, b)]
    return [p for p, k in zip(pts, keep) if k]

from array import array
class Out:
    def __init__(s): s.cells = {}; s.geoms = []   # géométries (verdure, eau) partagées entre les carrés qu'elles touchent
    def c(s, key):
        if key not in s.cells: s.cells[key] = {"pois": {}, "stops": {}, "ses": {}, "trees": array("i"), "green": [], "water": [], "hike": []}
        return s.cells[key]
    def tree(s, la, lo):
        k = cell_of(la, lo); o = origin(k); s.c(k)["trees"].extend((int((la - o[0]) / CELL * N), int((lo - o[1]) / CELL * N)))
    def geom(s, kind, pts):
        if len(pts) < 2: return
        gi = len(s.geoms); s.geoms.append(array("d", [v for p in pts for v in p]))
        la0, la1 = min(p[0] for p in pts), max(p[0] for p in pts); lo0, lo1 = min(p[1] for p in pts), max(p[1] for p in pts)
        m = 70 / 110540 if kind == "water" else 0
        for i in range(math.floor((la0 - m) / CELL), math.floor((la1 + m) / CELL) + 1):
            for j in range(math.floor((lo0 - m * 1.5) / CELL), math.floor((lo1 + m * 1.5) / CELL) + 1):
                s.c("%d_%d" % (i, j))[kind].append(gi)
    def raster(s, key):
        c = s.cells[key]; o = origin(key); px = lambda la, lo: ((lo - o[1]) / CELL * N2, (la - o[0]) / CELL * N2)
        out = {}
        if c["trees"] or c["green"]:
            T = Image.new("1", (N, N), 0); d = ImageDraw.Draw(T); tr = c["trees"]
            for x in range(0, len(tr), 2): r, cc = tr[x], tr[x + 1]; d.ellipse([cc - 2, r - 1, cc + 2, r + 1], fill=1)  # ~13 m autour d'un arbre
            out["rt"] = T
            G = Image.new("1", (N2, N2), 0); d = ImageDraw.Draw(G)
            for gi in c["green"]:
                g = s.geoms[gi]; d.polygon([px(g[x], g[x + 1]) for x in range(0, len(g), 2)], fill=1)
            out["rg"] = G
        if c["water"]:
            W = Image.new("L", (N2, N2), 0); d = ImageDraw.Draw(W)
            for gi in c["water"]:
                g = s.geoms[gi]; d.line([px(g[x], g[x + 1]) for x in range(0, len(g), 2)], fill=255, width=1)
            out["rw"] = W.filter(ImageFilter.MaxFilter(9)).point(lambda v: 255 if v else 0).convert("1")  # ~60 m autour de l'eau
        if c["hike"]:
            Hk = Image.new("L", (N2, N2), 0); d = ImageDraw.Draw(Hk)
            for gi in c["hike"]:
                g = s.geoms[gi]; d.line([px(g[x], g[x + 1]) for x in range(0, len(g), 2)], fill=255, width=1)
            out["rh"] = Hk.filter(ImageFilter.MaxFilter(3)).point(lambda v: 255 if v else 0).convert("1")  # ~20 m autour du sentier balisé
        # trames non vides seulement (images noir et blanc : quelques centaines d'octets en PNG)
        return {k: im for k, im in out.items() if np.array(im, dtype=np.uint8).any()}

def build(country, cat_pbf, rt_pbf, poly, outdir, hk_pbf=None, bw_pbf=None):
    global NOM
    NOM = NOMS.get(country, NOMS["france"])
    t0 = time.time(); O = Out()
    # 1) lignes de transport : nom, numéro, couleur, réseau, et leurs arrêts
    stop_lines = {}; stop_md = {}; stop_ord = {}; rel_seq = {}; stop_pos = {}
    class R(osmium.SimpleHandler):
        def relation(self, r):
            t = r.tags; m = MODE.get(t.get("route"))
            if t.get("type") != "route" or not m: return
            lab = "|".join([m, (t.get("ref") or t.get("name") or "")[:40], t.get("colour", ""), t.get("network", ""), (t.get("name") or "")[:90]])
            k = 0
            for mb in r.members:
                if mb.type == "n":
                    stop_lines.setdefault(mb.ref, set()).add(lab); stop_md.setdefault(mb.ref, set()).add(m)
                    # ordre de l'arrêt dans la ligne (sens compris : un trajet OSM = un sens) : [ligne, trajet, rang]
                    # rôle vide = ancien schéma (PTv1), arrêts sans rôle
                    if re.match(r"^((forward|backward):)?(stop|platform)?(_entry_only|_exit_only)?$", mb.role or ""): stop_ord.setdefault(mb.ref, []).append((lab, r.id, k)); k += 1; rel_seq.setdefault(r.id, [lab, []])[1].append(mb.ref)
    R().apply_file(rt_pbf)
    # 2) lieux, arrêts, arbres, verdure, eau
    def add_poi(kind, oid, la, lo, q):
        cell = O.c(cell_of(la, lo)); cell["pois"]["%s%d" % (kind, oid)] = [q["c"], q["k"], q["n"], round(la, 6), round(lo, 6), q.get("cu", ""), q.get("d", ""), q.get("oh", "")]
    def add_ses(kind, oid, la, lo, t):
        x = ses_of(t, country)
        if x: O.c(cell_of(la, lo))["ses"]["%s%d" % (kind, oid)] = [x[0], x[1], round(la, 6), round(lo, 6), x[2]] + ([x[3]] if len(x) > 3 and x[3] else [])
    class H(osmium.SimpleHandler):
        def node(self, n):
            t = dict(n.tags)
            if not n.location.valid(): return
            la, lo = n.location.lat, n.location.lon
            if not t: return
            if t.get("natural") == "tree": O.tree(la, lo); return
            q = poi_of(t)
            if q: add_poi("n", n.id, la, lo, q)
            add_ses("n", n.id, la, lo, t)
            if is_stop(t):
                md = stop_modes(t) | stop_md.get(n.id, set())
                if md: O.c(cell_of(la, lo))["stops"][n.id] = [t.get("name", ""), round(la, 6), round(lo, 6), sorted(md), sorted(stop_lines.get(n.id, ())), sorted(stop_ord.get(n.id, ()))]
                if md and n.id in stop_ord: stop_pos[n.id] = (t.get("name", ""), round(la, 5), round(lo, 5))
        def way(self, w):
            t = dict(w.tags)
            try: pts = [(nd.location.lat, nd.location.lon) for nd in w.nodes if nd.location.valid()]
            except osmium.InvalidLocationError: return
            if not pts: return
            q = poi_of(t)
            if q: add_poi("w", w.id, sum(p[0] for p in pts) / len(pts), sum(p[1] for p in pts) / len(pts), q)
            add_ses("w", w.id, sum(p[0] for p in pts) / len(pts), sum(p[1] for p in pts) / len(pts), t)
            closed = len(pts) > 3 and pts[0] == pts[-1]
            if t.get("natural") == "tree_row":
                prev = None
                for p in pts:
                    if prev:
                        n_ = max(1, math.ceil(dist(prev, p) / 8))
                        for i in range(1, n_ + 1): O.tree(prev[0] + (p[0] - prev[0]) * i / n_, prev[1] + (p[1] - prev[1]) * i / n_)
                    else: O.tree(*p)
                    prev = p
                return
            if WATER(t) and not closed: O.geom("water", pts); return
        def area(self, a):
            t = dict(a.tags); g, wt = GREEN(t), WATER(t)
            if not g and not wt and not (not a.from_way() and poi_of(t)): return
            rings = []
            try:
                for outer in a.outer_rings(): rings.append([(nd.lat, nd.lon) for nd in outer])
            except Exception: return
            if not rings: return
            if not a.from_way():  # lieu dessiné comme multipolygone (grand musée, parc…)
                q = poi_of(t); allp = [p for r in rings for p in r]
                if q: add_poi("r", a.orig_id(), sum(p[0] for p in allp) / len(allp), sum(p[1] for p in allp) / len(allp), q)
            for r in rings:
                r2 = simplify(r, 3)
                if len(r2) < 4: continue
                if wt: O.geom("water", r2)
                elif g: O.geom("green", r2)
    H().apply_file(cat_pbf, locations=True, idx="flex_mem")
    # 2 bis) sentiers balisés de randonnée (GR, PR, GRP…) : tracé des chemins membres des itinéraires
    if hk_pbf and os.path.exists(hk_pbf):
        hw = set()
        class HR(osmium.SimpleHandler):
            def relation(self, r):
                if r.tags.get("route") in ("hiking", "foot") and r.tags.get("state") != "proposed":
                    for mb in r.members:
                        if mb.type == "w": hw.add(mb.ref)
        HR().apply_file(hk_pbf)
        class HW(osmium.SimpleHandler):
            def way(self, w):
                if w.id not in hw: return
                try: pts = [(nd.location.lat, nd.location.lon) for nd in w.nodes if nd.location.valid()]
                except osmium.InvalidLocationError: return
                if len(pts) > 1: O.geom("hike", simplify(pts, 3))
        HW().apply_file(hk_pbf, locations=True, idx="flex_mem")
        print("%s : %d chemins de sentiers balisés" % (country, len(hw)))
    # 2 ter) tracé réel des lignes de bus et de tram (rue par rue, voie par voie, un sens par trajet OSM), simplifié à ~6 m et découpé par carré
    if bw_pbf and os.path.exists(bw_pbf):
        rw = {}; need = set(); wpts = {}
        class BR(osmium.SimpleHandler):
            def relation(self, r):
                if r.tags.get("type") == "route" and r.tags.get("route") in ("bus", "trolleybus", "tram"):
                    ws = [mb.ref for mb in r.members if mb.type == "w" and (mb.role or "") in ("", "forward", "backward", "main")]
                    if ws: rw[r.id] = ws; need.update(ws)
        BR().apply_file(bw_pbf)
        class BW(osmium.SimpleHandler):
            def way(self, w):
                if w.id not in need: return
                try: pts = [(nd.location.lat, nd.location.lon) for nd in w.nodes if nd.location.valid()]
                except osmium.InvalidLocationError: return
                if len(pts) > 1: wpts[w.id] = pts
        BW().apply_file(bw_pbf, locations=True, idx="flex_mem")
        nr = 0
        for rid, ws in rw.items():
            line = []
            for wi, wid in enumerate(ws):
                p_ = wpts.get(wid)
                if not p_: continue
                if len(p_) > 3 and dist(p_[0], p_[-1]) < 2:   # rond-point (anneau fermé) : seulement l'arc parcouru, dans le sens de l'anneau
                    ring = p_[:-1]; n_ = len(ring)
                    nx = next((wpts[w2] for w2 in ws[wi + 1:] if w2 in wpts), None)
                    ent = min(range(n_), key=lambda i: dist(ring[i], line[-1])) if line else None
                    sor = min(range(n_), key=lambda i: min(dist(ring[i], nx[0]), dist(ring[i], nx[-1]))) if nx else None
                    if ent is None: ent = (sor + 1) % n_ if sor is not None else 0
                    if sor is None: sor = ent
                    arc = [ring[(ent + k) % n_] for k in range((sor - ent) % n_ + 1)]
                    line += arc if line else arc
                    continue
                if not line: line = list(p_); continue
                e = line[-1]
                if dist(e, p_[0]) < 15: line += p_[1:]
                elif dist(e, p_[-1]) < 15: line += p_[::-1][1:]
                elif len(line) == len(wpts.get(ws[0], [])) and (dist(line[0], p_[0]) < 15 or dist(line[0], p_[-1]) < 15):
                    line.reverse(); line += (p_[1:] if dist(line[-1], p_[0]) < 15 else p_[::-1][1:])
                else: line += p_   # trou dans la relation : on continue quand même
            if len(line) < 2: continue
            line = simplify(line, 6); nr += 1
            piece = [line[0]]; ck = cell_of(*line[0])
            for q in line[1:]:
                k2 = cell_of(*q); piece.append(q)
                if k2 != ck:
                    if len(piece) > 1: O.c(ck).setdefault("bw", []).append((rid, piece))
                    piece = [piece[-2], q]; ck = k2
            if len(piece) > 1: O.c(ck).setdefault("bw", []).append((rid, piece))
        print("%s : tracé de %d trajets de bus et de tram" % (country, nr))
    # 3) écriture, fusion avec un pays voisin déjà écrit (zones frontalières)
    cdir = os.path.join(outdir, "cells"); os.makedirs(cdir, exist_ok=True); n = 0
    # format compact : lieux en .json.gz (positions en 1/100 000 de degré depuis le coin du carré), ombre et eau en PNG noir et blanc
    for k, c in O.cells.items():
        f = os.path.join(cdir, k + ".json.gz"); o = origin(k)
        old = json.load(gzip.open(f, "rt", encoding="utf-8")) if os.path.exists(f) else None
        lines = []; li = {}
        def L(lab):
            if lab not in li: li[lab] = len(lines); lines.append(lab.split("|"))
            return li[lab]
        pois = dict(c["pois"]); stops = {str(i): s for i, s in c["stops"].items()}; ses = dict(c["ses"])
        rast = O.raster(k)
        if old:
            for p in old["p"]: pois.setdefault(p[0], [p[1], p[2], p[3], o[0] + p[4] / SCALE, o[1] + p[5] / SCALE, p[6], p[7], p[8] if len(p) > 8 else ""])
            for x in old.get("x", []): ses.setdefault(x[0], [x[1], x[2], o[0] + x[3] / SCALE, o[1] + x[4] / SCALE, x[5]])
            for s in old["s"]: stops.setdefault(s[0], [s[1], o[0] + s[2] / SCALE, o[1] + s[3] / SCALE, s[4], ["|".join(old["l"][x]) for x in s[5]], [("|".join(old["l"][x]), r_, k_) for x, r_, k_ in (s[6] if len(s) > 6 else [])]])
        for key, im in list(rast.items()):   # carré frontalier vu par deux pays : on superpose les deux trames
            pf = os.path.join(cdir, "%s-%s.png" % (k, key[1]))
            if os.path.exists(pf): rast[key] = Image.fromarray(np.array(Image.open(pf).convert("1")) | np.array(im)).convert("1")
        for key in ("rt", "rg", "rw", "rh"):
            pf = os.path.join(cdir, "%s-%s.png" % (k, key[1]))
            if key not in rast and os.path.exists(pf): rast[key] = Image.open(pf).convert("1")
        rel = lambda la, lo: [round((la - o[0]) * SCALE), round((lo - o[1]) * SCALE)]
        # tracés de bus : [trajet, [lat, lon, lat, lon, …]] en 1/100 000 de degré depuis le coin du carré
        bw = [[rid, [v for q in pts for v in rel(*q)]] for rid, pts in c.get("bw", [])]
        if old and old.get("g"):
            vus = {g[0] for g in bw}; bw += [g for g in old["g"] if g[0] not in vus]
        out = {"v": 3, "n": N, "n2": N2, "r": "".join(x[1] for x in ("rt", "rg", "rw", "rh") if x in rast),
               "p": [[i, v[0], v[1], v[2]] + rel(v[3], v[4]) + [v[5], v[6]] + ([v[7]] if v[7] else []) for i, v in pois.items()],  # 9e valeur : horaires, seulement s'ils existent
               "s": [[i, s_[0]] + rel(s_[1], s_[2]) + [s_[3], [L(x) for x in s_[4]]] + ([[[L(x), r_, k_] for x, r_, k_ in s_[5]]] if s_[5] else []) for i, s_ in stops.items()], "l": lines}
        if bw: out["g"] = bw
        if ses: out["x"] = [[i, v[0], v[1]] + rel(v[2], v[3]) + v[4:] for i, v in ses.items()]  # Sésame : trésors possibles (+ horaires si besoin)
        with gzip.open(f, "wt", encoding="utf-8", compresslevel=9) as fh: json.dump(out, fh, separators=(",", ":"), ensure_ascii=False)
        for key, im in rast.items(): im.save(os.path.join(cdir, "%s-%s.png" % (k, key[1])), optimize=True)
        n += 1
    # 4) carrés couverts par ce pays (d'après son contour officiel Geofabrik)
    polys = []; cur = None; sect = False; lines_ = [l.strip() for l in open(poly) if l.strip()]
    for s_ in lines_[1:]:
        if s_ == "END":
            if sect and cur is not None: polys.append(cur)
            sect = False; cur = None; continue
        if not sect:  # en-tête d'une section : « 1 » = contour, « !2 » = trou (ignoré)
            sect = True; cur = None if s_.startswith("!") else []; continue
        if cur is not None:
            p = s_.split()
            if len(p) == 2: cur.append((float(p[1]), float(p[0])))
    def inside(la, lo):
        r = False
        for P in polys:
            c = False
            for i in range(len(P)):
                a, b = P[i], P[i - 1]
                if (a[0] > la) != (b[0] > la) and lo < (b[1] - a[1]) * (la - a[0]) / (b[0] - a[0]) + a[1]: c = not c
            r = r or c
        return r
    allp = [p for P in polys for p in P]
    la0, la1 = min(p[0] for p in allp), max(p[0] for p in allp); lo0, lo1 = min(p[1] for p in allp), max(p[1] for p in allp)
    cov = []
    for i in range(math.floor(la0 / CELL), math.floor(la1 / CELL) + 1):
        for j in range(math.floor(lo0 / CELL), math.floor(lo1 / CELL) + 1):
            # carré couvert si son centre et ses quatre coins sont dans le pays (les bords restent sur les serveurs, plus sûrs)
            pts = [((i + .5) * CELL, (j + .5) * CELL), (i * CELL, j * CELL), ((i + 1) * CELL, j * CELL), (i * CELL, (j + 1) * CELL), ((i + 1) * CELL, (j + 1) * CELL)]
            if all(inside(*p) for p in pts): cov.append("%d_%d" % (i, j))
    # 3 bis) un fichier par ligne (un trajet OSM = un sens) : ses arrêts dans l'ordre, nom et position (Balade au terminus, arrêt mystère)
    ldir = os.path.join(outdir, "lignes", country.split("--")[0]); os.makedirs(ldir, exist_ok=True); nl = 0   # rangés par pays : lignes/<pays>/<trajet>.json
    for rid, (lab, refs) in rel_seq.items():
        S = []
        for nid in refs:
            p_ = stop_pos.get(nid)
            if not p_: continue
            if S and (S[-1][0] == p_[0] or not p_[0]) and dist((S[-1][1], S[-1][2]), (p_[1], p_[2])) < 80: continue   # quai et arrêt du même endroit : une seule fois
            S.append(list(p_))
        if len(S) < 2: continue
        f_ = os.path.join(ldir, "%d.json" % rid)
        if os.path.exists(f_):   # ligne déjà écrite par une région voisine : on garde la version la plus complète
            try:
                if len(json.load(open(f_))["s"]) >= len(S): continue
            except Exception: pass
        json.dump({"l": lab.split("|"), "s": S}, open(f_, "w"), ensure_ascii=False, separators=(",", ":")); nl += 1
    print("%s : %d fichiers de lignes" % (country, nl))
    json.dump({"country": country, "cells": cov}, open(os.path.join(outdir, "cov-%s.json" % country), "w"))
    print("%s : %d carrés écrits, %d carrés couverts, %.0f s" % (country, n, len(cov), time.time() - t0))

def manifest(outdir):
    cov = []; countries = []
    for f in sorted(os.listdir(outdir)):
        if f.startswith("cov-"):
            d = json.load(open(os.path.join(outdir, f))); cov += d["cells"]; countries.append(d["country"]); os.remove(os.path.join(outdir, f))
    # lignes compactes : pour chaque rangée de latitude, des intervalles de longitude
    rows = {}
    for k in sorted(set(cov), key=lambda k: tuple(map(int, k.split("_")))):
        i, j = map(int, k.split("_")); r = rows.setdefault(str(i), [])
        if r and r[-1][1] == j - 1: r[-1][1] = j
        else: r.append([j, j])
    size = sum(os.path.getsize(os.path.join(outdir, "cells", f)) for f in os.listdir(os.path.join(outdir, "cells")))
    ld = os.path.join(outdir, "lignes"); li = sorted(os.listdir(ld)) if os.path.isdir(ld) else []
    json.dump({"v": 3, "date": time.strftime("%Y-%m-%d"), "cell": CELL, "scale": SCALE, "countries": countries, "rows": rows, "bytes": size, "li": li},
              open(os.path.join(outdir, "manifest.json"), "w"), separators=(",", ":"))
    print("manifeste : pays %s, %d carrés couverts, %.1f Mo de données" % (countries, len(set(cov)), size / 1e6))

if __name__ == "__main__":
    if sys.argv[1] == "--manifest": manifest(sys.argv[2])
    else: build(*sys.argv[1:8])
