"""Details: CE-classes with several A(G); counts of non-trivial A-classes; FPT-classes containing different A."""
import glob
from collections import defaultdict, Counter
from sm_analyze import load, invariants
data = load(sorted(glob.glob('sm_data/arr_*.txt')))
INV = {g: invariants(g[0], B) for g, B in data.items()}
def groupby(key):
    d = defaultdict(list)
    for g, I in INV.items(): d[(g[0], I[key])].append(g)
    return d
print('== CE classes splitting under A (=AB) ==')
for (n, ce), gs in sorted(groupby('CE').items()):
    sub = defaultdict(list)
    for g in gs: sub[INV[g]['AB']].append(g[1])
    if len(sub) > 1:
        print(f'order {n}, CE (|C(x)| list) = {Counter(ce)}')
        abs_ = list(sub)
        common = Counter(abs_[0])
        for a in abs_[1:]: common &= Counter(a)
        for a, ids in sub.items():
            diff = Counter(a) - common
            print('   ids', ids, ' blocks not common:', dict(diff))
for key in ['CE', 'AB', 'ABT', 'FPT']:
    d = groupby(key)
    nontriv = [v for v in d.values() if len(v) > 1]
    print(f'{key}: {len(d)} values on {len(INV)} groups; {len(nontriv)} values shared by >1 group; groups in such: {sum(map(len, nontriv))}; max size {max(map(len, nontriv))}')
print('== FPT classes (first S row + T) containing several A ==')
cnt = 0
for (n, f), gs in sorted(groupby('FPT').items()):
    sub = defaultdict(list)
    for g in gs: sub[INV[g]['AB']].append(g[1])
    if len(sub) > 1:
        cnt += 1
        if n <= 64 or cnt < 25: print(n, list(sub.values()))
print('total such FPT classes', cnt)
