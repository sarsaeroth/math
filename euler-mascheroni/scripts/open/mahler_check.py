"""Checks for the corrected Mahler claim (note 02 §5).
g_{b,k}(z) = sum z^n/(n!(n+b)^(k+1)),  h_{b,k} = z^b g_{b,k},  theta h_{b,k} = h_{b,k-1}, h_{b,-1}=z^b e^z.
(1) congruent b, b+1: predicted relations
      h_{b+1,0} = z^b e^z - b h_{b,0}
      h_{b+1,1} + b h_{b,1} - h_{b,0} = 0
    i.e. g_{b+1,0} = (e^z - b g_{b,0})/z,  z g_{b+1,1} + b g_{b,1} - g_{b,0} = 0.
(2) incongruent b in {1/2, 1/3, 1}: PSLQ finds no degree-<=2 relation among
    1, e, g_{1/2,0}, g_{1/2,1}, g_{1/3,0}, g_{1/3,1}, g_{1,1}, g_{1,2} at z=1.
"""
import itertools
import mpmath as mp
mp.mp.dps = 400
def g(b, k, z):
    return mp.nsum(lambda n: z**n / (mp.factorial(n) * (n + b) ** (k + 1)), [0, mp.inf])
z = mp.mpf(1) / 3
for b in [mp.mpf(1) / 2, mp.mpf(2) / 5]:
    r0 = g(b + 1, 0, z) - (mp.e**z - b * g(b, 0, z)) / z
    r1 = z * g(b + 1, 1, z) + b * g(b, 1, z) - g(b, 0, z)
    print("congruent relation residuals", mp.nstr(r0, 5), mp.nstr(r1, 5))
z = mp.mpf(1)
names = ["e", "g(1/2,0)", "g(1/2,1)", "g(1/3,0)", "g(1/3,1)", "g(1,1)", "g(1,2)"]
vals = [mp.e, g(mp.mpf(1)/2, 0, z), g(mp.mpf(1)/2, 1, z), g(mp.mpf(1)/3, 0, z),
        g(mp.mpf(1)/3, 1, z), g(1, 1, z), g(1, 2, z)]
mons = [mp.mpf(1)] + vals + [a * b for a, b in itertools.combinations_with_replacement(vals, 2)]
print("number of monomials", len(mons))
rel = mp.pslq(mons, maxcoeff=10**6, maxsteps=10**6)
print("PSLQ degree<=2 relation with coeffs <= 1e6:", rel)
