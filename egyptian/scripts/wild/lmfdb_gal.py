import json, urllib.request, sys, time
def fetch(n):
    gals=set(); off=0; tot=0
    while True:
        url=f"https://www.lmfdb.org/api/lf_fields/?p=2&n={n}&_format=json&_fields=gal&_max_count=1000&_offset={off}"
        for t in range(3):
            try:
                d=json.load(urllib.request.urlopen(url,timeout=60)); break
            except Exception as ex:
                time.sleep(3)
        else: return None, tot
        rows=d.get('data',[])
        for r in rows: gals.add(r['gal'])
        tot+=len(rows)
        if len(rows)<1000: return sorted(gals), tot
        off+=1000
        if off>200000: return sorted(gals), tot   # cap
res={}
for n in range(2,16):
    g,t=fetch(n); res[n]=g; print(n,t,"fields; Galois groups nTk, k in",g,flush=True)
json.dump(res,open("lmfdb_q2_gal.json","w"))
