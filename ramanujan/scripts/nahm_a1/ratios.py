"""Term ratio T(m+2)/T(m) of the Euler-collapsed rank-3 sum, as rational function of u=p^m."""
import sympy as sp, family as F, sys, ast
p,u=sp.symbols('p u')
def ratio(X,b):
    G=F.G_of(X,3); g2=G[1][1]
    # T(m)= p^{g2 m^2/2 + b2 m}/(p^g2;p^g2)_m * prod_i (-p^{a_i(m)};p^{g_i})_inf
    num=p**sp.Rational(g2,2)*( (u**2)**0 )  # build exponent of p^{g2((m+2)^2-m^2)/2 + 2 b2} = p^{2 g2 m + 2 g2 + 2 b2}
    R=u**(2*g2)*p**(2*g2+2*b[1])/((1-u**g2*p**g2)*(1-u**g2*p**(2*g2)))
    for i in (0,2):
        gi=G[i][i]; a0=sp.Rational(gi,2)+b[i]   # a_i(m)=a0+G_i2*m
        sh=-2*G[i][1]  # positive decrease of a
        assert sh%gi==0
        for t in range(1,sh//gi+1):
            R*= (1+p**(a0-t*gi)*u**G[i][1])   # factor (1+p^{a_i(m)-t g_i}), a_i(m)=a0+G_i2 m -> p^a0 * u^{G_i2}
    return sp.factor(sp.simplify(R))
for X,b in [('C',(0,0,0)),('C',(-1,0,0)),('C',(-1,0,2)),('C',(0,-1,2)),('C',(0,0,2)),('B',(0,0,0))]:
    print(X,b,ratio(X,b))
