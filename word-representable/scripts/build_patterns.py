"""Pattern list for the audit: R-H finite graphs + family members (fan reading) up to NMAX vertices."""
import sys, json, math, itertools
import networkx as nx
sys.path.insert(0, '.')
from minimal_nonwr_planar import is_wr
from audit_nt import is_wr_compact
NMAX = int(sys.argv[1])
src = open('families.py').read()
exec(src.split("mins = {")[0].replace("fam = {}", "fam = {}\nMAXP = 12"))
# regenerate with longer paths
def members(base, cs):
    out = []
    for choice in itertools.product(range(-1, NMAX), repeat=len(cs)):
        H = base.copy(); tag = []
        for (a, b), t in zip(cs, choice):
            common = set(base[a]) & set(base[b])
            if t == -1:
                H = nx.contracted_nodes(H, a, b, self_loops=False); tag.append('id')
            else:
                prev = a
                for i in range(t):
                    x = ('x', a, b, i); H.add_edge(prev, x); H.add_edges_from((x, c) for c in common); prev = x
                H.add_edge(prev, b); tag.append(f'p{t}')
        H = nx.convert_node_labels_to_integers(nx.Graph(H))
        if H.number_of_nodes() <= NMAX:
            out.append(('/'.join(tag), H))
    return out
fixed = json.load(open('roy_figure_graphs.json'))
pats = [(k, nx.Graph(v)) for k, v in fixed.items() if not k.startswith('?')]
famname = {8: 'F1', 9: 'F2', 10: 'F3', 7: 'W'}
wr_members = []
for comp in nx.connected_components(G):
    if len(comp) < 4: continue
    cs = [c for c in chains if c[0] in comp]
    if not cs: continue
    base = G.subgraph(comp).copy()
    for tag, H in members(base, cs):
        name = f'{famname[len(comp)]}[{tag}] n={H.number_of_nodes()}'
        if is_wr(H): wr_members.append(name)
        else: pats.append((name, H))
# dedupe isomorphic, check all non-WR (both encoders)
uniq = []
for name, H in sorted(pats, key=lambda p: (p[1].number_of_nodes(), p[1].number_of_edges())):
    assert not is_wr(H) and not is_wr_compact(H), name
    if any(nx.is_isomorphic(H, U) for _, U in uniq): continue
    uniq.append((name, H))
json.dump([(n, sorted(H.edges())) for n, H in uniq], open(f'patterns_n{NMAX}.json', 'w'))
print(len(uniq), 'patterns:', [n for n, _ in uniq])
print('WR family members under fan reading (excluded):', wr_members)
