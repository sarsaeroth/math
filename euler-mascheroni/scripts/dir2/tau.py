import sys; sys.path.insert(0,'.')
from rivoal_forms import form, value
from math import lcm, log
import mpmath as mp
mp.mp.dps = 2500
out = []
for n in (60,80,100,120):
    f = form(n); D = lcm(*[x.denominator for x in f])
    ints = [x*D for x in f]; H = max(abs(int(x)) for x in ints)
    L = abs(value(f))*D
    tau = -float(mp.log(L))/float(mp.log(H))
    print(n, "D=", D, "log10 H=%.1f" % (float(mp.log10(H))), "log10|L|=%.1f" % float(mp.log10(L)), "tau=%.4f" % tau)
