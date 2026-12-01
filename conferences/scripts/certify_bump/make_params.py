# Parse a frozen V<k>_point.md table into params.json (decimal strings kept verbatim).
import re, json, sys
src, k, prev, out = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
rows = dict(re.findall(r'^\|\s*([^|]+?)\s*\|\s*([-0-9.eE]+)\s*\|\s*$', open(src).read(), re.M)); rows.pop('---', None)
P = dict(k=k, mu1=rows['mu1'], s1=rows['s1'], d1=rows['d1'], d2=rows['d2'], d3=rows['d3'],
         b={1: rows['d4'], **{r: rows[f'b{r}'] for r in range(2, k)}}, h={r: rows[f'h{r}'] for r in range(2, k)},
         a={r: rows[f'a{r}'] for r in range(2, k)}, tau=rows['τ'], prev_lower=prev)
assert len(rows) == 6 + 3 * (k - 2) + 1, rows
json.dump(P, open(out, 'w'), indent=1); print(json.dumps(P))
