import sys
sys_argv=list(sys.argv); sys.argv=["x"]
src=open('gram_window.py').read().split("for k,t in")[0]
exec(src)
from math import ceil
PAIRS=[tuple(map(int,a.split(","))) for a in sys_argv[1:]]
for k,t in PAIRS:
    G,bad=fails(k,t,2000)
    info=[]
    for f in bad[:6]:
        # minimal e at which the Gram bound fails
        e=0
        while k*t-(k-1)*f+sqrt(2*e*t*(f-t)/f)<=G+1e-12: e+=1
        info.append((f,e,f*(f-1)//2))
    print(f"k={k} t={t} g={G}: failing f {bad[:10]} (count {len(bad)}); (f, min e needing a check, C(f,2)): {info}")
