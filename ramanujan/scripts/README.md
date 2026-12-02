# Scripts

Python 3 (numpy, sympy, mpmath), plus PARI/GP through `cypari2` for `rrcf/`. Run each script from its own directory: scripts in different folders import each other through relative paths (for example `../t1_c3/common.py`). The small `.pkl` files are cached series; the scripts that produce them are listed below.

The main verification scripts come first in each folder's list. The remaining files are exploratory: searches, failed routes, and the experiments behind the "what failed first" remarks in the preprint. They are kept as a record.

## `nahm_a1/`: Theorems A, B and the A1 companions (preprint §3)
- `c3a1.py`, `c3a1b.py`, `b3a1.py`, `b3a1_check.py`: Theorems A and B against the triple sums.
- `bvec*.py`, `match.py`, `verify2.py`, `bvec_closed_forms.json`: the scan over linear terms and the closed forms of the companions.
- `family.py`, `parts.py`, `etasearch.py`, `rank4.py`, `run4.py`: the all-rank families (§5, open problems).
- `prod.py`, `nahm.py`: shared helpers.

## `t1_c3/`: (C3,T1) (preprint §4)
- `t1.py`: series of the T1 sums. `t1_L300.pkl` holds them to q^299.
- `uv.py`, `slater.py`, `W.py`, `theta12.py`: the companion b = (0,−1,2), in the original proof route (Durfee, Slater 107/110, the Γ0(12) step).
- `b0.py`, `b0long.py`, `U0form.py`, `V0.py`, `f0check.py`: B = 0.
- `c3b1.py`, `check_g8.py`, `chk.py`, `chk2.py`: the companions (−1,1,0) and (1,−1,2), and all eight pieces in chain form.
- `common.py`: shared helpers.

## `t1_b3/`: (B3,T1) (preprint §4)
- `verify.py`, `verify_sym.py`, `wtest.py`, `check_fable.py`: B = 0 (the product W, the base pair, f0 = even part of g4, to q^299).
- `comp_num.py`, `comp_alpha.py`, `comp_proof_check.py`, `comp_brute.py`, `chkW.py`: the companions b = (0,0,1) and (2,−2,1), and the chain forms of W_{a,b}.
- `b3*.py`, `guess2.py`, `extract.py`: the failed first attempts and the guessed q-recurrence (preprint, Remark in §4).

## `sl2/`: Result E (preprint §5)
- `modlib.py`, `mod1.py` … `mod8.py`: numerical S and T matrices (38 digits) and the 12-dimensional closures. `S12.pkl` and `S12B.pkl` are cached matrices.
- `t1_pairs.py`, `t1_lemmaC.py`, `t1_steps.py`, `t1_final.py`, `t1_identify.py`: the three base pairs, Lemmas A–C, and every step of the unified T1 proofs.
- `b3_fourth.py`: the fourth (B3,T1) function.
- `a1_duality.py`: the (B3,A1) dissection formula.

## `asymptotics/`: effective central charges (preprint §6)
- `saddle.py`, `run1.py`, `closed.py`: saddle points, the closed forms for all ranks, and the dilogarithm identities to 80 digits.

## `rrcf/`: the Rogers–Ramanujan continued fraction (preprint §7)
- `campbell.py`: Campbell's conjecture.
- `rrtable.py`, `mktable.py`: the minimal-polynomial table. `table_1_16o15.json` holds the 87 entries.
- `degpred.py`: the degree lemma, checked against all 87 entries.

## `other/`: Appendix A
- `Audit.lean`: the axiom audit of Mizuno's Kanade–Russell proof.
- `entry12.py`, `fast.py`, `fit.py`, `tune.py`, `analyze.py`: numerics for the page-335 identity.
