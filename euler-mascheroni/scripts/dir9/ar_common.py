# Claim tested: g_n = gcd(d_n ce_n, d_n cE_n) also divides d_n c1_n (a hidden common factor of the whole form)
import importlib.util,sys
spec=importlib.util.spec_from_file_location("ar","ar_depth.py")
src=open("ar_depth.py").read().split("M=600")[0]
exec(src)
from math import gcd, log, factorial as fact
for n in (10,20,30,40,50):
    C,A,B=form(n); d=dn(n); c,a,b=int(d*C),int(d*A),int(d*B)
    g=gcd(a,b); G=gcd(g,c)
    print(f"n={n} log gcd(a,b)={log(g):.1f}  log gcd(a,b,c)={log(G):.1f}  log d_n={log(d):.1f}  log n!={log(fact(n)):.1f}")
