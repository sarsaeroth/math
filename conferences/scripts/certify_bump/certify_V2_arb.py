# Interval-certified value of V(F,omega) at the Theorem-F explicit point, using Arb (python-flint) rigorous integration.
# V = E[eps F]·E[d_z F] + E[omega eta F]·E[d_w F], with F = 2Phi((c1 eps + z + c3 eta g(eps z) + c4 w)/tau) - 1, w ~ N(0, v*).
# The w-integral is closed form: E_w F = 2Phi(L/s) - 1 and E_w d_wF = 2 c4 phi(L/s)/s, with s = sqrt(tau^2 + c4^2 v*).
# The z-derivative is total: dL/dz = 1 + c3 eta eps g'(eps z).
# Integrals run over [-R, R] with acb.integral (rigorous for analytic integrands); the tails |z| > R are added as
# +-sup|f|·2Phi(-R) with an explicit crude sup bound.
from flint import arb, acb, ctx
ctx.prec = 80
c1, c3, c4, tau = arb("0.9196"), arb("1.0692"), arb("1.5987"), arb("0.01")
mu, sg = arb("-0.9192"), arb("0.4741")
R = 12
SQ2, SQ2PI = arb(2).sqrt(), (2 * arb.pi()).sqrt()
def g(u): return (-(((u - mu) / sg) ** 4) / 2).exp()
def gp(u): return g(u) * (-2 * (u - mu) ** 3 / sg ** 4)
def phi(x): return (-x * x / 2).exp() / SQ2PI
def Phi(x): return (1 + (x / SQ2).erf()) / 2
def integ(f):
    val = acb.integral(lambda z, a: f(z) * phi(z), -R, R, rel_tol=arb(2) ** -60).real
    return val
TAIL = (2 * Phi(arb(-R))).upper()  # Gaussian mass beyond R (enclosure)
def tailpad(x, supf): return x + arb(0, float(supf) * float(TAIL) * 1.01 + 1e-300)
# v* = E g(eps Z)^2
v = sum(integ(lambda z, e=e: g(e * z) ** 2) for e in (1, -1)) / 2
v = tailpad(v, 1)
s = (tau ** 2 + c4 ** 2 * v).sqrt()
E1 = E2 = E3 = E4 = arb(0)
for e in (1, -1):
    for h in (1, -1):
        L = lambda z, e=e, h=h: c1 * e + z + c3 * h * g(e * z)
        E1 += tailpad(integ(lambda z, e=e, L=L: e * (2 * Phi(L(z) / s) - 1)) / 4, 1)
        E2 += tailpad(integ(lambda z, e=e, h=h, L=L: 2 * phi(L(z) / s) / s * (1 + c3 * h * e * gp(e * z))) / 4, 10 / float(s.lower()))
        E3 += tailpad(integ(lambda z, e=e, h=h, L=L: g(e * z) * h * (2 * Phi(L(z) / s) - 1)) / 4, 1)
        E4 += tailpad(integ(lambda z, L=L: 2 * c4 * phi(L(z) / s) / s) / 4, 2 * 1.6 / float(s.lower()))
V = E1 * E2 + E3 * E4
print("v* =", v); print("E[eps F] =", E1); print("E[d_zF] =", E2); print("E[omega eta F] =", E3); print("E[d_wF] =", E4)
print("V  =", V)
print("V > 0.3364933644 + 0.02 :", bool(V > arb("0.3564933644")), "  lower endpoint:", V.lower())
