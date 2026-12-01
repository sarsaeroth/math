# Scripts

These scripts back the computational claims in the preprint. Table `tab:scripts` in §7 of the preprint lists which script checks which statement.

All of them use exact integer or rational arithmetic, except a few high-precision floating-point checks, which the scripts mark as such. Each script prints a failure count after every block. The constants 2.2662 and 2.5678 in the theorem on odd Wieferich exponents are the only results whose *proofs* depend on a computation. The other scripts check finite ranges of proved statements, or produce the data quoted in the paper.

## PARI/GP checks (`check_*.gp`)

Run every script under a 2 GB memory cap:

```sh
GP=/path/to/gp ./run_all.sh            # all check_r*.gp
GP=/path/to/gp ./run_all.sh check_r82.gp
```

Outputs are written to `out/`. They are compared with the outputs of the original runs in `reference_out/`, ignoring timings, and a summary is printed. `RESULTS.md` records the last full run.

- `check_r69_aurif.gp` needs `aurif_fields.gp`, which `run_all.sh` loads automatically.
- `check_r75.gp` reads `data/r75_lattice_minima.log`.

The file names are those of the original check scripts. §7 of the preprint maps each one to the statements it verifies.

## Python and C checks (`other/`)

These are the checks of the Sylvester-sequence statements (`check_sylvester.py`, `sylv_orbit.c`), and of the lemmas on cyclotomic values and powerful numbers. Reference outputs are in `other/reference_out/`.

```sh
gcc -O2 -o sylv_orbit other/sylv_orbit.c && ./sylv_orbit
python3 other/check_sylvester.py
```

## Searches (`search/`)

These are the large searches behind the statements in §2 of the preprint (the arithmetic of Sylvester's sequence).

- `searchB.c` (drivers `runB.sh`, `runB2.sh`) computes, for every prime p up to the given bound, the full orbit of 2 under x ↦ x² − x + 1 modulo p. It records the primes p that divide some term s_n, and tests whether p² divides that term. Coverage reached p < 1.62·10¹⁰ with no prime p having p² | s_n.
- `searchA.c` (driver `runA.sh`) is the fast test for n ≤ 100 only.
- `searchC.c` (driver `run.sh`) is the critical-orbit search.
- `analyze.py`, `stats.py`, `verify.py` and `brute_check.py` post-process and independently re-check the hits.

All of these are multi-threaded C programs; they share `common.h`. The full search B ran for several days on 20 threads. The drivers resume block by block and write to `resultsB/`.
