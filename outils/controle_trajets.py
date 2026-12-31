"""Contrôle automatique des trajets en transport d'Odyslo (Balade au terminus).

Pour chaque grande ville des pays du catalogue, le contrôle ouvre l'appli (site innovation) dans un navigateur,
se place au centre-ville, prend les lignes de transport autour (bus, tram, métro, train) et laisse l'appli
calculer la balade au terminus exactement comme sur un téléphone. Il repère ensuite les tracés suspects :
  - terminus introuvable ;
  - tracé réduit à une ligne droite entre la station et le terminus ;
  - arrêts de la ligne oubliés entre la station et le terminus ;
  - long trait droit (le tracé ne suit plus la ligne) ;
  - grand détour (tracé bien plus long que la ligne ne devrait l'être).
Résultat : resultats/<groupe>.json et une image de la carte pour chaque cas suspect (resultats/img/).

Lancement : python outils/controle_trajets.py <groupe>   (groupes : voir VILLES)
"""
import json, os, random, sys, time

URL = os.environ.get("ODYSLO_URL", "https://innovation-sway.amineadmane10.workers.dev/")
PAR_VILLE = int(os.environ.get("LIGNES_PAR_VILLE", "10"))

VILLES = {
    "fr-it-es": [("France", "Paris", 48.8566, 2.3522), ("France", "Lyon", 45.7640, 4.8357), ("France", "Marseille", 43.2965, 5.3698),
                 ("France", "Lille", 50.6292, 3.0573), ("France", "Toulouse", 43.6047, 1.4442), ("France", "Bordeaux", 44.8378, -0.5792),
                 ("France", "Nantes", 47.2184, -1.5536), ("France", "Strasbourg", 48.5734, 7.7521),
                 ("Italie", "Rome", 41.9028, 12.4964), ("Italie", "Milan", 45.4642, 9.1900), ("Italie", "Naples", 40.8518, 14.2681), ("Italie", "Turin", 45.0703, 7.6869),
                 ("Espagne", "Madrid", 40.4168, -3.7038), ("Espagne", "Barcelone", 41.3874, 2.1686), ("Espagne", "Valence", 39.4699, -0.3763), ("Espagne", "Séville", 37.3891, -5.9845)],
    "centre": [("Allemagne", "Berlin", 52.5200, 13.4050), ("Allemagne", "Munich", 48.1351, 11.5820), ("Allemagne", "Hambourg", 53.5511, 9.9937),
               ("Allemagne", "Cologne", 50.9375, 6.9603), ("Allemagne", "Francfort", 50.1109, 8.6821),
               ("Suisse", "Zurich", 47.3769, 8.5417), ("Suisse", "Genève", 46.2044, 6.1432), ("Luxembourg", "Luxembourg", 49.6116, 6.1319),
               ("Autriche", "Vienne", 48.2082, 16.3738), ("Belgique", "Bruxelles", 50.8503, 4.3517),
               ("Pays-Bas", "Amsterdam", 52.3676, 4.9041), ("Pays-Bas", "Rotterdam", 51.9244, 4.4777)],
    "ouest-europe": [("Royaume-Uni", "Londres", 51.5072, -0.1276), ("Royaume-Uni", "Manchester", 53.4808, -2.2426), ("Royaume-Uni", "Édimbourg", 55.9533, -3.1883),
                     ("Irlande", "Dublin", 53.3498, -6.2603), ("Portugal", "Lisbonne", 38.7223, -9.1393), ("Portugal", "Porto", 41.1579, -8.6291),
                     ("Danemark", "Copenhague", 55.6761, 12.5683), ("Monaco", "Monaco", 43.7384, 7.4246), ("Andorre", "Andorre-la-Vieille", 42.5063, 1.5218)],
    "etats-unis": [("États-Unis", "New York", 40.7580, -73.9855), ("États-Unis", "Boston", 42.3601, -71.0589), ("États-Unis", "Philadelphie", 39.9526, -75.1652),
                   ("États-Unis", "Chicago", 41.8781, -87.6298), ("États-Unis", "Minneapolis", 44.9778, -93.2650), ("États-Unis", "Washington", 38.9072, -77.0369),
                   ("États-Unis", "Atlanta", 33.7490, -84.3880), ("États-Unis", "Miami", 25.7617, -80.1918), ("États-Unis", "Houston", 29.7604, -95.3698),
                   ("États-Unis", "Los Angeles", 34.0522, -118.2437), ("États-Unis", "San Francisco", 37.7749, -122.4194), ("États-Unis", "Seattle", 47.6062, -122.3321),
                   ("États-Unis", "Denver", 39.7392, -104.9903)],
}

# limites de ce qui est normal (en mètres), selon le transport
# (un long trait droit est normal sur une avenue toute droite ou entre deux gares éloignées : seuls les très longs sont suspects)
TRAIT_MAX = {"bus": 2000, "tram": 2000, "metro": 8000, "train": 40000}

JS_LIGNES = """async([la,lo])=>{pos=[la,lo];TM={used:new Set()};document.body.classList.add('term');
  let ph=0;try{ph=(await fetch("https://photon.komoot.io/api/?limit=1&q=gare&lat="+la.toFixed(2)+"&lon="+lo.toFixed(2))).status}catch(e){ph=String(e).slice(0,40)}
  const L=await tmLignes();window.__ph=ph;return L.map(l=>({rid:l.rid,md:l.md,ref:l.ref,dest:l.dest,board:l.board.n||''}))}"""

# Tour en bus : l'appli trouve-t-elle un tour d'1 h au départ du centre-ville (et des points ajoutés) ?
JS_BUS = r"""async([la,lo])=>{pos=[la,lo];startPt=null;BUS={};BUSD=null;const p=[la,lo];
  try{await busCharge(p,2700)}catch(e){return{err:String(e).slice(0,80)}}
  const L=(BUSD&&BUSD.L)||[],A=L.filter(l=>busActive(l,60));let dep=0;A.forEach(l=>l.s.forEach((q,i)=>{if(dist(p,[q.la,q.lo])<450&&i<l.s.length-3)dep++}));
  let t=null,tram=false;try{t=busTour(p,60,"archi",null);if(!t&&busCharge.length>=3){tram=true;await busCharge(p,2700,true);t=busTour(p,60,"archi",null)}}catch(e){return{err:String(e).slice(0,80)}} // comme l'appli : trams ajoutés si trop peu de bus
  const P0=(BUSD&&BUSD.P)||[],pres=P0.filter(q=>q.c=="stop"&&dist(p,[q.la,q.lo])<450),
    ob=pres.filter(q=>q.od&&q.od.some(([l])=>/^bus\|/.test(l))),lb=pres.filter(q=>(q.ln||[]).some(l=>/^bus\|/.test(l))),
    rids=new Set();ob.forEach(q=>q.od.forEach(([l,r])=>{if(/^bus\|/.test(l))rids.add(r)}));
  const dans=L.filter(l=>rids.has(l.rid)),lon=dans.map(l=>l.s.length).slice(0,8),
    ex=ob.slice(0,2).map(q=>({n:q.n,od:q.od.slice(0,3)}));
  return{lignes:L.length,actives:A.length,departs:dep,tour:!!t,bus:t?t.legs.map(g=>(g.l.md=="tram"?"tram ":"")+g.l.ref):null,avec_tram:tram,
    arrets_450m:pres.length,avec_ordre_bus:ob.length,avec_ligne_bus:lb.length,trajets_ici:rids.size,trajets_ici_charges:dans.length,arrets_par_trajet:lon,ex}}"""

# points en plus pour le tour en bus (quartiers testés sur le terrain)
POINTS_BUS = {"centre": [("Pays-Bas", "Rotterdam Noord", 51.9290, 4.4790)]}

JS_TRACE = r"""async(rid)=>{const L=TM.L||[];TM.used=new Set(L.filter(l=>l.rid!=rid).map(l=>l.rid));TM.cur=null;TM.open=false;
  try{await tmTire()}catch(e){return{err:String(e)}}
  const t0=Date.now();while(Date.now()-t0<45000){const c=TM.cur;if(c&&(c.det===false||c.G))break;await new Promise(r=>setTimeout(r,250))}
  const c=TM.cur;if(!c)return{err:'aucune ligne'};if(c.rid!=rid)return{autre:1};
  if(c.det===false){const dg={};try{const p=pos;const j=await (await fetch("https://photon.komoot.io/api/?limit=10&lang=fr&q="+encodeURIComponent(c.dest.replace(/[-–]\s*(métro|metro|rer|gare)\b.*$/i,"").trim())+"&lat="+p[0].toFixed(2)+"&lon="+p[1].toFixed(2))).json();
      const F=(j.features||[]).map(f=>({n:(f.properties||{}).name,v:(f.properties||{}).osm_value,la:f.geometry.coordinates[1],lo:f.geometry.coordinates[0]}));
      dg.adresses=F.slice(0,5).map(f=>[f.n,f.v,Math.round(dist([c.board.la,c.board.lo],[f.la,f.lo])/1000)]);
      const f0=F.find(f=>dist([c.board.la,c.board.lo],[f.la,f.lo])<60000);
      if(f0){const d=await staticFor({c:[f0.la,f0.lo],R:800,n:"all"});const st=((d&&d.pois)||[]).filter(q=>q.c=="stop"&&q.od&&q.od.some(([l,r])=>r==c.rid||l==c.lab));dg.arrets_ligne_pres=st.slice(0,5).map(q=>q.n)}
      // arrêts de la ligne autour du départ (4 km) et leurs noms
      const d4=await staticFor({c:p,R:4000,n:"all"});const s4=((d4&&d4.pois)||[]).filter(q=>q.c=="stop"&&q.od&&q.od.some(([l,r])=>r==c.rid));dg.arrets_ligne_4km=s4.length;dg.lab=c.lab.slice(0,120)}catch(e){dg.err=String(e).slice(0,80)}
    return{flags:['terminus_introuvable'],diag:dg}}if(!c.G)return{flags:['trace_pas_fini']};
  const B=[c.board.la,c.board.lo],T=c.T,G=c.G,S=c.S||[];let lg=0,mx=0,mi=0;
  for(let k=1;k<G.length;k++){const d=dist(G[k-1],G[k]);lg+=d;if(d>mx){mx=d;mi=k}}
  const d0=dist(B,T),F=[],lim={bus:2000,tram:2000,metro:8000,train:40000}[c.md]||2000;
  // tous les arrêts de la ligne entre la station et le terminus, cherchés très largement
  let nfull=null;try{const pois=await tmZone(B,T,.2);const R=[],vu=new Set();
    pois.forEach(q=>{if(q.c!="stop"||!q.od||vu.has(q.id))return;const o=q.od.find(x=>x[1]==c.rid);if(o){vu.add(q.id);R.push([o[2],q])}});R.sort((u,v)=>u[0]-v[0]);
    const near=P=>{let bi=-1,bd=1e9;R.forEach(([,q],k)=>{const d=dist(P,[q.la,q.lo]);if(d<bd){bd=d;bi=k}});return bi};
    let ib=R.findIndex(([,q])=>q.id==c.board.id);if(ib<0)ib=near(B);const it=near(T);
    if(ib>=0&&it>=0){const Q=(it>ib?R.slice(ib,it+1):R.slice(it,ib+1)).map(x=>x[1]);let n=0,l=null;Q.forEach(q=>{if(l&&dist([l.la,l.lo],[q.la,q.lo])<45)return;n++;l=q});nfull=n}}catch(e){}
  if(S.length<=2)F.push('ligne_droite');
  if(nfull!=null&&nfull>S.length+1)F.push('arrets_oublies');
  if(mx>lim)F.push('long_trait_droit');
  if(lg>4*d0&&lg-d0>5000)F.push('grand_detour');
  // cadrage de la carte sur le tracé, pour l'image
  if(F.length){try{const la=G.map(p=>p[0]),lo=G.map(p=>p[1]);map.fitBounds([[Math.min(...lo),Math.min(...la)],[Math.max(...lo),Math.max(...la)]],{padding:{top:70,bottom:430,left:60,right:60},duration:0})}catch(e){}}
  let dg=null;if(mx>lim){try{const M=c.rid!=null&&BUSG.get(c.rid),PL=M&&M.size?[...M.values()].filter(P=>P&&P.length>1):[],A=G[mi-1],Bq=G[mi];
      const md=X=>PL.length?Math.round(Math.min(...PL.map(P=>Math.min(...P.map(q=>dist(q,X)))))):null;
      dg={traces:PL.length,points:PL.reduce((t,P)=>t+P.length,0),pres_A:md(A),pres_B:md(Bq)}}catch(e){dg={err:String(e).slice(0,60)}}}
  return{flags:F,diag_trait:dg,arrets:S.length,arrets_ligne:nfull,km:+(lg/1000).toFixed(1),km_direct:+(d0/1000).toFixed(1),trait_max_m:Math.round(mx),
    trait:mx>lim?[G[mi-1],G[mi]].map(p=>[+p[0].toFixed(5),+p[1].toFixed(5)]):null,dest:c.dest,board:c.board.n||''}}"""


def choisir(L):
    """Jusqu'à PAR_VILLE lignes, en mélangeant les transports (métros, trains et trams d'abord représentés)."""
    random.shuffle(L)
    par = {}
    for l in L: par.setdefault(l["md"], []).append(l)
    out = []
    while len(out) < PAR_VILLE and any(par.values()):
        for md in ("metro", "train", "tram", "bus"):
            if par.get(md) and len(out) < PAR_VILLE: out.append(par[md].pop())
    return out


def main(groupe):
    from playwright.sync_api import sync_playwright
    random.seed(int(time.strftime("%Y%m")))
    os.makedirs("resultats/img", exist_ok=True)
    res = []
    with sync_playwright() as p:
        b = p.chromium.launch(args=["--use-gl=angle", "--use-angle=swiftshader", "--enable-unsafe-swiftshader"])
        for pays, ville, la, lo in VILLES[groupe]:
            ctx = b.new_context(viewport={"width": 1000, "height": 760}, service_workers="block",
                                geolocation={"latitude": la, "longitude": lo, "accuracy": 10}, permissions=["geolocation"],
                                timezone_id="America/Chicago" if groupe == "etats-unis" else "Europe/Paris")
            # visiteur sans compte (comme quelqu'un qui découvre l'appli) : l'écran d'accueil ne cache pas la carte
            ctx.add_init_script("localStorage.setItem('odyslo-invite','1');localStorage.setItem('sway-mode',JSON.stringify('b'))")
            pg = ctx.new_page(); pg.set_default_timeout(120000)
            try:
                pg.goto(URL, wait_until="domcontentloaded")
                t = time.time()
                while time.time() - t < 90:
                    try:
                        if pg.evaluate("typeof tmLignes=='function'&&typeof map!='undefined'&&!!map&&catReady()"): break
                    except Exception: pass
                    time.sleep(.5)
                L = pg.evaluate(JS_LIGNES, [la, lo])
            except Exception as e:
                print(f"{ville} : appli pas chargée ({e})", flush=True); res.append({"pays": pays, "ville": ville, "erreur": str(e)[:200]}); ctx.close(); continue
            for pv, vb, bla, blo in ([] if groupe == "etats-unis" else [(pays, ville, la, lo)] + [x for x in POINTS_BUS.get(groupe, []) if x[1].startswith(ville)]):  # (États-Unis : calcul du tour en bus trop long, à étudier)
                try: rb = pg.evaluate(JS_BUS, [bla, blo])
                except Exception as e: rb = {"err": str(e)[:150]}
                res.append({"pays": pv, "ville": vb, "tour_bus": rb})
                print(f"  tour en bus {vb} : {rb}", flush=True)
            pg.evaluate("([la,lo])=>{pos=[la,lo]}", [la, lo])
            print(f"{ville} : {len(L)} lignes autour du centre (recherche d'adresses : {pg.evaluate('window.__ph')})", flush=True)
            for l in choisir(L):
                try: r = pg.evaluate(JS_TRACE, l["rid"])
                except Exception as e: r = {"err": str(e)[:200]}
                if r.get("autre"):  # l'appli a écarté cette ligne (terminus introuvable ou trop proche) et en a proposé une autre
                    res.append({"pays": pays, "ville": ville, "transport": l["md"], "ligne": l["ref"], "dest": l["dest"], "ecartee": 1}); continue
                e = {"pays": pays, "ville": ville, "transport": l["md"], "ligne": l["ref"], **r}
                e.setdefault("dest", l["dest"])
                if r.get("flags"):
                    nom = f"{groupe}-{len(res):03d}.jpg"
                    try: pg.wait_for_timeout(2500); pg.screenshot(path="resultats/img/" + nom, type="jpeg", quality=70); e["image"] = nom
                    except Exception: pass
                res.append(e)
                print(f"  {l['md']:5} {l['ref'][:10]:10} → {e.get('dest','')[:40]:40} {','.join(r.get('flags') or []) or ('erreur' if r.get('err') else 'ok')}", flush=True)
            ctx.close()
        b.close()
    json.dump(res, open(f"resultats/{groupe}.json", "w"), ensure_ascii=False, indent=1)


def rapport():
    """Assemble les résultats de tous les groupes en un rapport lisible (resultats/RAPPORT.md)."""
    R = []
    for f in sorted(os.listdir("resultats")):
        if f.endswith(".json"): R += json.load(open("resultats/" + f))
    T = [r for r in R if "flags" in r]
    NOMS = {"terminus_introuvable": "Terminus introuvable", "ligne_droite": "Tracé réduit à une ligne droite", "arrets_oublies": "Arrêts oubliés",
            "long_trait_droit": "Long trait droit", "grand_detour": "Grand détour", "trace_pas_fini": "Tracé jamais terminé"}
    ok = [r for r in T if not r["flags"]]
    L = [f"# Contrôle des trajets en transport — {time.strftime('%d/%m/%Y')}", "",
         f"**{len(T)} lignes testées** : {len(ok)} correctes, {len(T)-len(ok)} suspectes."
         + f" ({sum(1 for r in R if r.get('ecartee'))} lignes écartées par l'appli : terminus introuvable ou trop proche.)"
         + (f" ({sum(1 for r in R if 'err' in r or 'erreur' in r)} erreurs du contrôle lui-même.)" if any('err' in r or 'erreur' in r for r in R) else ""), "",
         "| Problème | Nombre |", "|---|---|"]
    for k, n in NOMS.items():
        c = sum(1 for r in T if k in r["flags"])
        if c: L.append(f"| {n} | {c} |")
    B = [r for r in R if "tour_bus" in r]
    if B:
        ko = [r for r in B if not r["tour_bus"].get("tour")]
        L += ["", f"## Tour en bus : {len(B)-len(ko)} villes sur {len(B)} ont un tour d'1 h", ""]
        for r in ko:
            b = r["tour_bus"]; L.append(f"- {r['ville']} : pas de tour ({b.get('lignes','?')} lignes de bus chargées, {b.get('actives','?')} en service, {b.get('departs','?')} départs à moins de 450 m)" + (f" — erreur {b['err']}" if b.get('err') else ""))
    L += ["", "## Par pays", "", "| Pays | Testées | Suspectes |", "|---|---|---|"]
    for pays in sorted({r["pays"] for r in T}):
        P = [r for r in T if r["pays"] == pays]; L.append(f"| {pays} | {len(P)} | {sum(1 for r in P if r['flags'])} |")
    for k, n in NOMS.items():
        P = [r for r in T if k in r["flags"]]
        if not P: continue
        L += ["", f"## {n}", ""]
        for r in P:
            L.append(f"- {r['ville']} · {r['transport']} {r['ligne']} → {r.get('dest','')} : {r.get('arrets','?')} arrêts affichés"
                     + (f" sur {r['arrets_ligne']}" if r.get("arrets_ligne") else "") + f", {r.get('km','?')} km (direct {r.get('km_direct','?')} km)"
                     + (f", trait de {r['trait_max_m']} m" if 'long_trait_droit' in r["flags"] else "") + (f" — image `{r['image']}`" if r.get("image") else ""))
    open("resultats/RAPPORT.md", "w").write("\n".join(L) + "\n")
    print("\n".join(L))


if __name__ == "__main__":
    rapport() if sys.argv[1] == "rapport" else main(sys.argv[1])
