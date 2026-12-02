import sys, json, subprocess
import networkx as nx
sys.path.insert(0, '.')
from minimal_nonwr_planar import is_wr
from audit_nt import is_wr_compact, parse_plantri_ascii
mism = 0; tot = 0
for G in nx.graph_atlas_g()[1:]:
    if G.number_of_nodes() >= 4 and nx.is_connected(G):
        tot += 1
        if is_wr(G) != is_wr_compact(G): mism += 1; print('MISMATCH atlas', sorted(G.edges()))
for d in ('out/minimal_n7.json', 'out/minimal_n8.json', 'out9/minimal_n9.json'):
    for g in json.load(open(d)):
        G = nx.Graph(g['edges']); tot += 1
        if is_wr_compact(G): mism += 1; print('MISMATCH minimal', d)
        for v in list(G):
            H = G.copy(); H.remove_node(v); tot += 1
            if not is_wr_compact(H): mism += 1; print('MISMATCH deletion', d)
nonwr = 0
for n in (9, 10):
    out = subprocess.run(['./plantri', '-Pc2m2', '-a', str(n)], capture_output=True, text=True).stdout
    for line in out.splitlines():
        if not line.strip(): continue
        G = parse_plantri_ascii(line); tot += 1
        a, b = is_wr(G), is_wr_compact(G)
        nonwr += not a
        if a != b: mism += 1; print('MISMATCH nt', n, sorted(G.edges()))
print('compared', tot, 'graphs; non-WR near-tris n=9,10:', nonwr, '; mismatches', mism)
