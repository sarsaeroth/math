# Scripts

| Path | Contents |
|---|---|
| `certify/` | Interval-arithmetic (Arb, python-flint) certifier `certg.py` for fresh-seed points with general weights. `METHOD.md` gives the rigour argument; `run_cert.sh` runs it; `certV24g.log` (and `certV48g.log` when present) are the certificate logs. |
| `certify_bump/` | Certifier `certk.py` for the bump-weight family (k = 5–8), its exact recursion `RECURSION.md`, frozen parameters `params_k*.json` and logs; `certify_V2_arb.py` certifies the two-seed constant. To rerun level k, copy `params_kk.json` to `params.json` next to `certk.py`. |
| `points/` | Frozen fresh-seed points: the exact decimal parameter files used by the certificates (`V24g_params.txt`, `V48g_params_pos.txt`) and their descriptions. |
| `exact/` | `sd.c`, the exact branch-and-bound solver for min ‖P₋x‖² used for the exact Paley values (sphere decoding over the eigenspace basis; OpenMP). |

Requirements: Python 3 with `python-flint`; a C compiler with OpenMP for `sd.c`.
