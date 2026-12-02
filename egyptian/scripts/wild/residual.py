import io,sys
_o=sys.stdout; sys.stdout=io.StringIO(); exec(open('obstrF.py').read().split("import time")[0]); sys.stdout=_o
from collections import Counter
for key in [(2,6),(3,6)]:
    p,N=key; n=p**N
    for (pp,NN,ce),ok in prof.items():
        if (pp,NN)==key and not ok and F(p,n,ce):
            print(key, "surviving fake: |Z|=",ce.count(n)," class sizes:",sorted(Counter(n//c for c in ce).items()))
