#!/usr/bin/env python3
"""Independent GAP cross-check of class equations of Gamma/mZ^n.

Gamma/mZ^n is realised in GAP as the permutation group induced by the (D-scaled) affine
generators on the orbit of the origin in (Z/Dm)^n (faithful for Dm >= 3, since the orbit contains
all lattice points mod m). GAP computes ConjugacyClasses; we compare the multiset of class sizes
with the brute-force Python computation (cryst_verify.brute).
Usage: cryst_gap_check.py   (writes and runs a GAP script in $TMPDIR or /tmp)
"""
import json, os, subprocess, sys, tempfile
from collections import Counter
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cryst_verify import SG, brute, HERE

def G_D_ok(s, m):
    """faithfulness of the GAP model needs D*m >= 3; skip m = 2 for symmorphic-in-this-setting data (D = 1)."""
    r = [r for r in json.load(open(os.path.join(HERE, "cryst_groups.json"))) if r["dim"] == 3 and r["number"] == s][0]
    D = max(b for t in r["t"] for _, b in t)
    return D * m >= 3


TESTS = [("2", w, m) for w in range(1, 18) for m in (4, 6)]
TESTS += [("3", s, m) for s in (2, 4, 14, 19, 33, 61, 76, 92, 144, 166, 169, 176, 198, 205, 212, 220, 227, 230) for m in (2, 3, 4) if G_D_ok(s, m)]
TESTS += [("3", s, 6) for s in (4, 14, 76, 169)]


def gapmat(G, k, m):
    n, D = G.n, G.D
    M = np.zeros((n + 1, n + 1), dtype=np.int64)
    M[:n, :n] = G.H[k]; M[:n, n] = G.T[k]; M[n, n] = 1
    return "[" + ",".join("[" + ",".join(str(int(x)) for x in row) + "]" for row in M.T) + "]"


def main():
    data = {(str(r["dim"]), r["number"]): r for r in json.load(open(os.path.join(HERE, "cryst_groups.json")))}
    lines = ["SetInfoLevel(InfoWarning,0);"]
    expect = []
    for dim, num, m in TESTS:
        G = SG(data[(dim, num)])
        n, D = G.n, G.D
        R = D * m
        gens = [gapmat(G, k, m) for k in G.gens()]
        for i in range(n):
            M = np.eye(n + 1, dtype=np.int64); M[i, n] = D
            gens.append("[" + ",".join("[" + ",".join(str(int(x)) for x in row) + "]" for row in M.T) + "]")
        v0 = "[" + ",".join(["0"] * n + ["1"]) + "]"
        lines.append(f"R:={R}; gens:=List([{','.join(gens)}], x->x*ZmodnZObj(1,R)); v:={v0}*ZmodnZObj(1,R);")
        lines.append("orb:=Orbit(Group(gens),v,OnRight); P:=Group(List(gens,g->Permutation(g,orb,OnRight)));")
        lines.append(f'Print("{dim}:{num}:{m}:",Size(P),":",List(Collected(List(ConjugacyClasses(P),Size)),x->[x[1],x[2]]),"\\n");')
        B = brute(G, m)
        tot = len(G.H) * m ** n
        expect.append(((dim, num, m), tot, Counter(int(t * tot) for t, _, _ in B), G.name))
    lines.append("QUIT;")
    fn = os.path.join(tempfile.gettempdir(), "cryst_gap_check.g")
    open(fn, "w").write("\n".join(lines))
    out = subprocess.run(["gap", "-q", "-o", "2g", fn], capture_output=True, text=True).stdout
    got = {}
    buf = out.replace("\n", "").replace(" ", "").replace("\\", "")
    for chunk in buf.split("]]")[:-1]:
        head, rest = chunk.split(":[[") if ":[[" in chunk else (chunk, "")
        d, nu, m, sz = head.split(":")[-4:]
        pairs = rest.split("],[")
        c = Counter({int(a): int(b) for a, b in (p.split(",") for p in pairs)})
        got[(d, int(nu), int(m))] = (int(sz), c)
    ok = 0
    for key, tot, c, name in expect:
        g = got.get(key)
        good = g is not None and g[0] == tot and g[1] == c
        ok += good
        print(key, name, "|G|=", tot, "#classes=", sum(c.values()), "GAP agrees" if good else f"DISAGREE {g}")
    print(f"{ok}/{len(expect)} agree")


if __name__ == "__main__":
    main()
