"""For pairs of invariants (X,Y) on the same order: does X determine Y (every X-class inside one Y-class)?
Prints counterexamples (smallest)."""
import glob
from collections import defaultdict
from sm_analyze import load, invariants
data = load(sorted(glob.glob('sm_data/arr_*.txt')))
INV = {g: invariants(g[0], B) for g, B in data.items()}
keys = ['CE', 'DEG', 'FP', 'FPT', 'AP', 'AB', 'APT', 'ABT', 'RANK']
for X in keys:
    for Y in keys:
        if X == Y: continue
        m = defaultdict(set); ex = {}
        for g, I in INV.items():
            m[(g[0], I[X])].add(I[Y]); ex.setdefault((g[0], I[X], I[Y]), g)
        bad = [k for k, s in m.items() if len(s) > 1]
        if bad:
            k = min(bad, key=lambda t: t[0])
            gs = sorted(g for g in INV if g[0] == k[0] and INV[g][X] == k[1])
            ys = defaultdict(list)
            for g in gs: ys[INV[g][Y]].append(g[1])
            print(f'{X} does NOT determine {Y}: {len(bad)} bad classes; smallest order {k[0]}: ' + ' | '.join(str(v[:4]) for v in ys.values()))
        else:
            print(f'{X} determines {Y}')
