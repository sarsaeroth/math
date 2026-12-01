# Results of `run_all.sh`

Run on 2026-12-01 (rerun after round 82) with PARI/GP 2.17.4 (`~/math/galois/tools/local/bin/gp`), each script under
`systemd-run --user --scope -q -p MemoryMax=2G -p MemorySwapMax=0`. Outputs are in `out/`; the outputs of the
original runs are in `reference_out/`.

| script | status | exit | time | lines differing from reference output (timings ignored) |
|---|---|---|---|---|
| check_r69_aurif.gp (with aurif_fields.gp) | ok | 0 | 25 s | 0 |
| check_r69_density.gp | ok | 0 | 3 s | 0 |
| check_r69_density2.gp | ok | 0 | 14 s | 0 |
| check_r69_jacobi.gp | ok | 0 | 0 s | 0 |
| check_r70_c1_pell.gp | ok | 0 | 10 s | 0 |
| check_r71.gp | ok | 0 | 2 s | 0 |
| check_r72.gp | ok | 0 | 55 s | 0 |
| check_r73.gp | ok | 0 | 23 s | 0 |
| check_r74.gp | ok | 0 | 12 s | 0 |
| check_r75.gp | ok | 0 | 2 s | 1 (a blank line left by the shell `time` output in the reference file) |
| check_r76.gp | ok | 0 | 0 s | 0 |
| check_r77.gp | ok | 0 | 3 s | 0 |
| check_r78.gp | ok | 0 | 5 s | 0 |
| check_r80.gp | ok | 0 | 7 s | 4: two block timings (`[1 s]` in the reference, `[0 s]` now), each counted on both sides; no other difference |
| check_r82.gp | ok | 0 | 24 s | 0 (reference output is the output of this run) |

**Scripts with failures: 0 of 15.** No PARI errors, no `FAIL` lines, and every failure count printed is 0.
PARI printed its usual stack-size warnings (`new maximum stack size`) for check_r69_aurif, check_r70_c1_pell and
check_r71, and check_r80 prints `new maximum stack size` once (it sets `parisizemax` to 800 MB); these are not
errors, and all finished under the 2 GB cap.

`check_r82.gp` (added 2026-12-01, round 82) is a copy of `writeup_nonwieferich/checks/check_r82.gp`; it covers the
subsections on Erdős's function h(p) (`bp:sec`, `bp:sec:fixed`, `bp:sec:inv`) and Remark `tb:rem:nosaving`: b_p for
p < 10^5 from the definition (the referee's function), the record p = 19319, alpha_0, the constants of G1 and G2, and all
primes with d_l <= 2000. It runs in about 25 s with `parisizemax` 400 MB and prints `N failures` for each of its 6 blocks
(all 0).

`check_r80.gp` (added 2026-12-01) is a copy of `writeup_nonwieferich/checks/check_r80.gp`; it covers the Silverman
subsections (`sv:sec:crit`, `sv:sec:walls`, `sv:sec:bfks`) of the paper, runs in about 10 s, and prints `N failures`
for each of its 11 blocks (all 0).

Change made to the copies: `check_r75.gp` read its lattice-minima log from an absolute path in the working
directory of the original computation; the log is now `data/r75_lattice_minima.log` and the script reads it by
that relative path (`run_all.sh` runs from this directory). No other script referred to external paths.

The Python and C scripts that the paper also cites (`check_thm1.py`, `check_powerful.py`, `chain_m5.py`,
`check_sylvester.py` with `sylv_orbit.c`, `check_barriers.py`, `check_explicit.py`, `check_bases.py`,
`check_r70_congr.py`, `check_r70_constants.py`) are in `other/` with their original outputs in
`other/reference_out/`; they are not run by `run_all.sh`.
