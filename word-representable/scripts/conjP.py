import os
"""Test of Conjecture P on 2-connected plane graphs: non-WR  <=>  parity certificate.
(=> direction is Theorem A; a COUNTEREXAMPLE is a non-WR graph without certificate.)
Usage: plantri -pc2m2 -a n | python conjP.py n procs [max_triangles]"""
import sys, itertools, json, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multiprocessing import Pool
import networkx as nx
from cert import parity_certificate
from audit_nt import is_wr_compact, three_colourable

MAXTRI = int(sys.argv[3]) if len(sys.argv) > 3 else None

def work(line):
    _, rest = line.split(None, 1)
    adj = {i: {ord(ch) - 97 for ch in nb} for i, nb in enumerate(rest.strip().split(','))}
    if MAXTRI is not None:
        t = sum(len(adj[u] & adj[v]) for u in adj for v in adj[u] if u < v) // 3
        if t > MAXTRI: return ('skipped_triangles', None)
    if three_colourable(adj): return ('3col', None)
    G = nx.Graph([(u, v) for u in adj for v in adj[u] if u < v])
    if parity_certificate(G): return ('cert', None)
    if is_wr_compact(G): return ('WR_nocert', None)
    return ('COUNTEREXAMPLE', sorted(G.edges()))

if __name__ == '__main__':
    n = int(sys.argv[1]); tally = collections.Counter(); bad = []
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 12) as pool:
        while True:
            batch = list(itertools.islice(sys.stdin, 40000))
            if not batch: break
            for t, e in pool.imap_unordered(work, batch, chunksize=500):
                tally[t] += 1
                if e and e not in bad:
                    bad.append(e)
                    open(os.path.dirname(os.path.abspath(__file__)) + f'/cert_data/conjP_bad_n{n}.jsonl', 'a').write(json.dumps(e) + '\n')
            print('progress', n, dict(tally), flush=True)
    json.dump(bad, open(os.path.dirname(os.path.abspath(__file__)) + f'/cert_data/conjP_bad_n{n}' + ('' if MAXTRI is None else f'_t{MAXTRI}') + '.json', 'w'))
    print('DONE', n, dict(tally), 'counterexamples', len(bad))
