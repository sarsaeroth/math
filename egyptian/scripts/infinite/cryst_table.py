#!/usr/bin/env python3
"""Turn cryst_results.json into markdown tables + summary statistics (printed to stdout)."""
import json, os
from fractions import Fraction as Fr
from collections import Counter, defaultdict
R = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "cryst_results.json")))
BIEB = {1, 4, 7, 9, 19, 29, 33, 76, 78, 144, 145, 169, 170}  # torsion-free 3D (incl. enantiomorphs)
print("| dim | # | group | \\|H\\| | D | atoms {c(x)} | #atoms | Σ | deficit | E | stab@ | max null term m=24 |")
print("|---|---|---|---|---|---|---|---|---|---|---|---|")
for r in R:
    print(f"| {r['dim']} | {r['number']} | {r['name']} | {r['order']} | {r['D']} | {r['atoms'] or '∅'} | {r['nclasses']} | {r['sigma']} | {r['deficit']} | {r['E']} | {r['firststab']} | {r['maxnull_fm']} |")
print()
for dim in (2, 3):
    S = [r for r in R if r["dim"] == dim]
    md = min(Fr(r["deficit"]) for r in S)
    print(f"dim {dim}: min deficit {md}:", [r["name"] for r in S if Fr(r["deficit"]) == md])
    print(f"dim {dim}: deficit distribution:", sorted(Counter(r["deficit"] for r in S).items(), key=lambda x: Fr(x[0])))
    print(f"dim {dim}: deficit-1 groups ({sum(r['deficit']=='1' for r in S)}):", [r["name"] for r in S if r["deficit"] == "1"])
    print(f"dim {dim}: all brute ok:", all(r["ok_brute"] for r in S), " all stab ok:", all(r["ok_fast"] for r in S),
          " firststab==E for all:", all(r["firststab"] == r["E"] for r in S),
          [ (r["name"], r["firststab"], r["E"]) for r in S if r["firststab"] != r["E"]])
    mx = max(S, key=lambda r: r["nclasses"]); print(f"dim {dim}: max #atoms {mx['nclasses']} ({mx['name']}); distinct atom multisets {len(set(r['atoms'] for r in S))}")
    # same point group order & deficit but different atoms
S3 = [r for r in R if r["dim"] == 3]
print("Bieberbach 3D deficits:", [(r["name"], r["deficit"]) for r in S3 if r["number"] in BIEB])
# by deficit, groups with the largest Sigma in 3D
by = defaultdict(list)
for r in S3: by[r["deficit"]].append(r["name"])
print("3D deficit 1/2 groups:", by["1/2"])
# nonsymmorphic vs symmorphic with same point group: compare atoms
