# Exact checks for note 08b (shape 2). Each assert tests one stated claim.
import sympy as sp
x, s, z = sp.symbols('x s z', positive=True)
N = 12
# E(x) = sum x^n/(n n!) truncated; L = x D^3 + (2-x) D^2 - D
E = sum(x**n/(n*sp.factorial(n)) for n in range(1, N+1))
LE = sp.expand(x*sp.diff(E, x, 3) + (2-x)*sp.diff(E, x, 2) - sp.diff(E, x))
# residual should only contain degree >= N-? terms (truncation)
assert all(sp.Poly(LE, x).coeff_monomial(x**k) == 0 for k in range(0, N-2)), LE
# L kills 1 and log x
for f in [sp.Integer(1), sp.log(x)]:
    assert sp.simplify(x*sp.diff(f, x, 3) + (2-x)*sp.diff(f, x, 2) - sp.diff(f, x)) == 0
# L = d/dx (d/dx - 1) x d/dx   (factorisation)
f = sp.Function('f')(x)
fact = sp.diff(sp.diff(x*sp.diff(f, x), x) - x*sp.diff(f, x), x)
assert sp.simplify(sp.expand(fact - (x*sp.diff(f, x, 3) + (2-x)*sp.diff(f, x, 2) - sp.diff(f, x)))) == 0
# Fourier transform F(z)=d/dx, F(d/dz)=-x : D = -z(z-1)(z d/dz + 1) maps to L.
# Check via action on monomials: F(D) applied to x^m must equal L x^m.
# Represent D = -z^3 dz + z^2 dz - z^2 + z ; F: z^a dz -> d^a/dx^a o (-x)  (order: z^a then dz in D means z^a * dz; F(z^a dz) = F(z)^a F(dz) = D_x^a (-x))
def FD(h):
    t1 = -sp.diff(-x*h, x, 3)   # -z^3 dz
    t2 = sp.diff(-x*h, x, 2)    # +z^2 dz
    t3 = -sp.diff(h, x, 2)      # -z^2
    t4 = sp.diff(h, x)          # +z
    return sp.expand(t1+t2+t3+t4)
for m in range(0, 6):
    h = x**m
    assert sp.simplify(FD(h) - (x*sp.diff(h, x, 3) + (2-x)*sp.diff(h, x, 2) - sp.diff(h, x))) == 0
# Laplace transform of E term by term: int x^n/(n n!) e^{-sx} = 1/(n s^{n+1}); sum = (1/s) log(s/(s-1))
g = sp.log(s/(s-1))/s
ser = sp.series(g.subs(s, 1/z), z, 0, 10).removeO()
assert sp.expand(ser - sum(z**(n+1)/n for n in range(1, 9))) == 0
# D g = 1 with D = -s(s-1) d/ds s
assert sp.simplify(-s*(s-1)*sp.diff(s*g, s) - 1) == 0
# kernel of D: 1/s only
assert sp.simplify(-s*(s-1)*sp.diff(s*(1/s), s)) == 0
# Laplace of log x: int_0^oo e^{-sx} log x dx = -(EulerGamma + log s)/s
I = sp.integrate(sp.exp(-s*x)*sp.log(x), (x, 0, sp.oo))
assert sp.simplify(I + (sp.EulerGamma + sp.log(s))/s) == 0
# Gompertz: G0(z) = int_0^oo e^{-zu}/(1+u) du is Laplace of the G-function 1/(1+u): check via e^z E1(z)
G0 = sp.integrate(sp.exp(-z*x)/(1+x), (x, 0, sp.oo))
assert sp.simplify(sp.expand_func(G0 - sp.exp(z)*sp.expint(1, z))) == 0 or abs(sp.N((G0 - sp.exp(z)*sp.expint(1, z)).subs(z, 1))) < 1e-30
Dop = lambda h: -s*(s-1)*sp.diff(s*h, s)
assert sp.simplify(Dop(sp.log(s)/s) + (s-1)) == 0 and sp.simplify(Dop(sp.log(s-1)/s) + s) == 0
print("all checks passed")
