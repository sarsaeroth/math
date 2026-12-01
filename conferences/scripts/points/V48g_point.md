# V48g_point: frozen 48-seed point with general (entire, RBF) weights

**FROZEN 2026-11-30.** This is the same family, functional and layout as V24g_point.md, with k = 48 (stages
r = 2..47).
- Source: the k = 48 general-weight grid optimum `pts/diff48.npy` (numerical V ≥ 0.40884, optimiser unconverged).
- Refit with RBF weights by `rbf.py 48` (1500 L-BFGS iterations, log `logs/rbf48.log`) and frozen by `freeze.py`
  (log `logs/freeze48.log`).
- The decimal literals in `V48g_params.txt` define the point exactly.

## Reference values (freeze.py)

| N | X | M | V | mass leak |
|---|---|---|---|---|
| 801 | 4 | 321 | 0.40926774128 | 2.0e−5 |
| 1601 | 6 | 641 | 0.40926786210 | 3.5e−11 |
| 3201 | 6 | 641 | 0.40926786210 | 3.5e−11 |

**V₄₈g ≈ 0.4092678621.** That is +0.00406 over V24g.

The certificate is computed by step4_cert/k48g (certg.py, unchanged; RU = 14.5 because L spreads more at k = 48).
