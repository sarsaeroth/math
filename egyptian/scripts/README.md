# Scripts

This directory has the code and small certificates behind the computational claims of the preprint. The files are grouped by topic. Run every script from its own directory: all paths in the scripts are relative to that directory.

| Path | Contents |
|---|---|
| `sylow/` | Sylow normality from the class-size multiset. It holds the SmallGroups bucket searches, the necessary-condition chain D_m/D3/E/EP/F, the prime-order test, the order-192 family, the \|P\| = p² data, the Theorem B / Lemma F checks (`qcomp`), and the `char_*` family searches. |
| `tame/` | Tame Galois groups over Q_p. It holds the class-equation formula, its converse (the reconstruction), the (e, d, m) coincidences, the Goursat count, and a GAP cross-check. |
| `wild/` | Wild (p-group) local class equations. It holds obstructions A–F, T, L and Q for 2-generation, Theorem N, and the GAP profile data. |
| `infinite/` | Profinite and compact groups. It holds the crystallographic completions (17 wallpaper + 230 space groups), deficit sanity checks, the p-adic Weyl formula, SL₂(Z/pⁿ), wreath products, and fusion-category codegrees. |
| `modular/` | Brown's class equation for arithmetic and virtually free groups, the Hecke / trace-formula class equations, Atkin–Lehner quotients, the D(G) S-matrix arrays (`sm_*`), and the rank counterexample (`rank/`). |
| `restricted/` | Egyptian fractions with restricted denominators (Erdős–Graham / Butler–Erdős–Graham). `omega2/` covers ω = 2 and ω = 3. `sphenic/` covers 1 = Σ 1/(pqr), with the 4,799-term record and the 4,544 lower-bound certificate. `a255305/` covers OEIS A255305, b(j), g(j) and a(9). |

## Requirements

- **GAP 4** (tested with 4.16.1) with the SmallGroups library. Order 768 is not needed: the paper covers it by proof. For orders 1001–10000, `dir2_p2b_big.g` uses whatever the installed library provides.
- **Python 3** with `numpy` and `sympy`. Some scripts also need `scipy` (`infinite/appr_sl2.py`, `infinite/cryst_verify.py`) or `mpmath` (`restricted/omega2/omega2_rig_analytic.py`, `omega2_rig_halfwin.py`). The independent checkers `sph_lb_exact_check.py` and `a9check_items.py` are pure Python.
- **PARI/gp** (2.15 or later, for `msinit`, `mfatkineigenvalues`) for `modular/*.gp`.
- **A C compiler** (gcc or clang) with OpenMP and pthreads, for `restricted/*/*.c`. Suggested build commands:
  ```
  gcc -O2 -o oddsum oddsum.c -fopenmp          # run with OMP_NUM_THREADS=1 (OpenMP was much slower on a loaded machine)
  gcc -O2 -o a9check_sums a9check_sums.c -pthread
  gcc -O2 -o semigroup semigroup.c;  gcc -O2 -o hcheck hcheck.c;  gcc -O2 -o frobx frobx.c
  gcc -O2 -fopenmp -o omega2_rig_struct omega2_rig_struct.c   # likewise omega2_rig_pools.c; omega2_rig_window.c, omega2_rig_ehtail.c without -fopenmp
  ```

GAP scripts run as `gap -q file.g`. Some take parameters on the command line, for example `gap -q -c 'p:=3; NMAX:=500;' dir2_p2b_claimR.g`. Others take them from a short driver file, for example `dir2_char_modexp3.g` or `dir2_char_fam3.g`. Each script's header gives its usage.

## Claims and scripts

Runtimes are wall-clock times on one core of a desktop machine. "(m)" means measured while preparing this release or recorded in the run logs. Unmarked runtimes are rough estimates.

### Sylow normality (`sylow/`)

| Claim | Script(s) → output | How to run | Runtime |
|---|---|---|---|
| (C1) Among groups of order ≤ 1000 (excluding 256, 512, 768), no class-size bucket mixes Sylow-normal and non-normal groups | `dir2_gap_search.g` → `dir2_gap_results.txt`, `dir2_gap_results_{384,576,640,864,896,960}.txt` | `gap -q dir2_gap_search.g`. Edit `STARTN`/`MAXN`/`SKIP` in the script to run the large orders separately. | hours (orders 384, 640, 896, 960 dominate) |
| (C2) Collisions are common; p-nilpotency and abelian Sylow subgroups never vary within a bucket; cyclicity and exponent do vary | `dir2_gap_compare.g` → `dir2_gap_compare.txt` | `gap -q dir2_gap_compare.g` (`MAXN` = 500) | ~1 h |
| (C3) Orders 1001–10000 in the installed library: no mixed bucket. Test M and Conjecture P2 are exact there | `dir2_p2b_big.g` → `dir2_p2b_big_1001_5000.txt`, `dir2_p2b_big_5001_10000.txt` | `gap -q -c 'A:=1001; B:=5000;' dir2_p2b_big.g` | ~1 h per range |
| (C4) 559,132 direct-product coincidences of class equations, none mixed | `dir2_p2b_products.py` (input: `dir2_criterion.txt`) | `gunzip -k dir2_criterion.txt.gz && python3 dir2_p2b_products.py`. The 35 MB listing it writes is not included. | ~10 min |
| Base data for orders ≤ 500 (class sizes, Sylow normality, \|C_G(P)\|) | `dir2_criterion.g` → `dir2_criterion.txt` (shipped gzipped as `dir2_criterion.txt.gz`) | `gap -q dir2_criterion.g` | ~1 h |
| Necessary conditions D_m (Burnside moments), D3, Lemma E, EP, the index-p² step, and Lemma F are together exact on orders ≤ 500 | `dir2_D.py` → `dir2_D2.py` → `dir2_D3.py` → `dir2_Dm.py` → `dir2_E.py` → `dir2_EP.py` → `dir2_E2.py` → `dir2_F.py` (each step loads the previous one). Inputs: `dir2_criterion.txt`, `dir2_pprof.txt` (`dir2_pprof.g`), `dir2_maxcent.txt` (`dir2_maxcent.g`), `dir2_idx4.txt` (`dir2_idx4.g`). Output: `dir2_F.txt` | `gunzip -k dir2_criterion.txt.gz && python3 dir2_F.py` | 1 min 45 s (m) |
| False positives of D1..D3 are never cyclic | `dir2_cyc.g` (input: `dir2_D1fp.txt`) | `gap -q dir2_cyc.g` | seconds |
| Theorem (prime order): P ⊴ G ⇔ \|G\| divides (p−1)·N_p; all 10,282 cases with \|G\|_p = p, \|G\| ≤ 500 | `dir2_orderp.g` → `dir2_orderp.txt` | `gap -q dir2_orderp.g` | ~20 min |
| Order-192 family: 36 groups share 1⁴2⁶4⁸8⁶12⁴24². None has a normal Sylow 2-subgroup, and no normal-Sylow group of order 192 has the same 2-adic profile. Structure: n₂ = 3, \|O₂\| = 32, G/O₂ ≅ S₃, Z ≅ C₂², \|G′\| = 24. Lemma F applies: 96 elements have class size divisible by 3 > 64 = \|P\| | `dir2_order192.g` → `dir2_order192.txt`. The family itself is the residue of the chain in `dir2_F.py`. | `gap -q dir2_order192.g` | 3 s (m) |
| Proposition B (115,774 cases) and Lemma F (251,994 pairs), orders ≤ 1000 excluding 768 | `dir2_qcomp.g` → `dir2_qcomp_<lo>_<hi>.txt` (not included, 7.6 MB in total), then `dir2_qcomp.py` → `dir2_qcomp_summary.txt` | `(echo "lo:=2;; hi:=500;;"; cat dir2_qcomp.g) \| gap -q` for each range, then `python3 dir2_qcomp.py` | several hours for all ranges |
| \|P\| = p² data: 18,334 cases with \|G\|_p = p², non-prime-power order ≤ 1000; Conjecture P2 and test M exact | `dir2_p2.g` → `dir2_p2data.txt`. Then `dir2_p2data.py` → `dir2_p2data_summary.txt`, `dir2_p2.py` → `dir2_p2.txt`, `dir2_p2big.py` (input: `dir2_p2big.txt`) | `gap -q dir2_p2.g; python3 dir2_p2data.py` | ~2 h (GAP), seconds (Python) |
| Theorem C (cyclic P, 4,039 cases) and Theorem Q (\|G\|_2 = 4, 3,155 cases) | `dir2_p2b_cyc.g` → `dir2_p2b_cyc_2_1000.txt` | `gap -q -c 'A:=2; B:=1000;' dir2_p2b_cyc.g` | ~1 h |
| Prop. Z / Cor. Zp2 (4,433 cases) and the Theorem Z step (2,559 cases) | `dir2_char_Zcheck.g` → `dir2_char_Zcheck.txt` (orders 501–1000); `dir2_char_Zcheck.py` (orders ≤ 500, on `dir2_criterion.txt`) | `gap -q dir2_char_Zcheck.g; python3 dir2_char_Zcheck.py` | ~30 min |
| S = {x : p ∤ \|x^G\|} is a subgroup ⇔ P ⊴ G for abelian P; 3,915 counterexample pairs for non-abelian P | `dir2_char_Ssub.g` → `dir2_char_Ssub.txt` | `gap -q dir2_char_Ssub.g` | ~30 min |
| P2 remaining case: about 1.6M configurations G = A ⋊ (C_p² ⋊ W) searched, none passes the base test | `dir2_char_modexp.g` (drivers `dir2_char_modexp3.g`, `dir2_char_modexp3b.g`, `dir2_char_modexp5.g`) → `dir2_char_modexp_{3,3_small,5}.txt`. Then `dir2_char_famsearch.py` → `dir2_char_famsearch_*.txt`, `*.log`. Family check: `dir2_char_fam.g` (driver `dir2_char_fam3.g`) → `dir2_char_fam_3.txt` | `gap -q dir2_char_modexp3.g; python3 dir2_char_famsearch.py 3 1000000000 4` | minutes to an hour per prime |
| Claim R and its failures (K = SmallGroup(392,38), (448,1393)); Example 362700-type p-nilpotent families | `dir2_p2b_claimR.g` → `dir2_p2b_claimR_{3,5,7}.txt`; `dir2_p2b_Rfail.g` → `dir2_p2b_Rfail_3.txt`; `dir2_p2b_R392.g`; `dir2_p2b_wsearch.py` → `dir2_p2b_wsearch.txt`; `dir2_p2b_fibre.g` | see the script headers | minutes |
| Theorem PS: surviving (T_G, T_H) pairs (1 at p = 3) | `dir2_p2c_pairs.g` → `dir2_p2c_pairs.txt` | `gap -q dir2_p2c_pairs.g` | minutes |

### Tame Galois groups (`tame/`) — `tame_class_equations.tex`, "Numerical verification"

| Claim | Script(s) | How to run | Runtime |
|---|---|---|---|
| Proposition (formula) against GAP for 503 groups Γ(e, f, h), p ∈ {2,3,5,7}, e < 40, \|Γ\| ≤ 600, every admissible h | `tame_formula.py` (formula; writes `cases.json`), `gap_check.g` → `gap_check.txt` | `python3 tame_formula.py; gap -q gap_check.g` | minutes |
| g ↦ F is injective for fixed (e, d) over 10,680,644 admissible (e, d, g) with ed ≤ 10⁶; the reconstruction algorithm returns the true g | `converse4.py`, `converse5.py` | `python3 converse4.py 1000000; python3 converse5.py 1000000` | hours at 10⁶ (`converse5.py 3000`: 0.5 s (m)) |
| F determines H = m·G: 4,180,963 tuples with edm ≤ 10⁵ | `ed_check.py` | `python3 ed_check.py 100000` | ~1 h |
| Canonical form for 141,560 classes with edm ≤ 2·10⁴ | `ed_canon.py` | `python3 ed_canon.py 20000` | minutes |
| Ratio-based reconstruction, 183,145 cases with edm ≤ 8000, including gcd(m, e) > 1 | `recH.py` | `python3 recH.py 8000` | minutes |
| Proposition (Goursat) for all odd e < 4000 | `goursat.py` (imports `tame_structure.py`, `coincide.py`) | `python3 goursat.py` | minutes |
| Earlier versions and supporting checks | `converse.py`, `converse2.py`, `converse3.py`, `canon.py`, `coincide*.py`, `tame_invariant.py`, `tame_structure.py`, `c91.g` | — | — |

### Wild case (`wild/`) — remarks on the wild case

| Claim | Script(s) | How to run |
|---|---|---|
| Class equations and generator rank of all groups of order p^N | `char_profiles.g` → `char_profiles.txt` (appends; set `PRS` first); older 2-group run `prof2.g` → `profiles_rank.txt`; `q2_small.g` → `q2_profiles.txt` | `gap -q -c 'PRS:=[[3,5]];' char_profiles.g` |
| Obstructions A–F, T (two class sizes) and P | `obstr.py` → `obstrF.py` → `obstrFT.py` → `obstrFTP.py`; `residual.py` lists survivors; `twosizes.g`, `twogen*.g` | `python3 obstrFTP.py` (seconds) |
| Obstructions L (Φ-coset lines) and Q (capable 2-generated central quotient): with A–F, T exact at orders ≤ 2⁶, 3⁵, 5⁴, 7³; 2 fakes left at 3⁶ and 4 at 2⁷ | `char_obstr.py`, `char_quot.py`; data from `char_hcl.g` → `char_hcl.txt`, `char_nu.g` → `char_nu.txt`, `char_struct.g` → `char_struct.txt` | `python3 char_obstr.py; python3 char_quot.py` (seconds to minutes) |
| Theorem N: nilpotent fractions with tame quotient | `nilptheorem.py` (imports `../tame/tame_structure.py`); data `tamequot.g` → `tamequot.txt`, `tametype.g` → `tametype.txt` | `python3 nilptheorem.py` (seconds; prints `agree 1112 disagree 0` (m)) |
| Demushkin / Q₂ examples, LMFDB cross-check | `demushkin.g`, `sanity.g`, `lmfdb_gal.py` (needs network) → `lmfdb_q2_gal.json` | — |

### Infinite groups (`infinite/`)

| Claim | Script(s) | How to run | Runtime |
|---|---|---|---|
| Crystallographic completions: μ(x^Γ̂) = 1/(\|det(1−h)\|·\|C_Γ(x)\|) and the deficit formula, for all 17 wallpaper and 230 space groups, quotients m ≤ 24 | `cryst_data.py` → `cryst_groups.json`; `cryst_verify.py` → `cryst_results.json`, log `cryst_verify.log`; `cryst_table.py` → `cryst_table.md` | `python3 cryst_verify.py` | ~30 min |
| Independent GAP cross-check of Γ/mZⁿ (90/90 agree) | `cryst_gap_check.py` (writes a temporary GAP file in `$TMPDIR`) → `cryst_gap_check.log` | `python3 cryst_gap_check.py` | ~10 min |
| Z[ζ_p] ⋊ C_p has deficit 1/p | `cryst_cyclotomic.py` | `python3 cryst_cyclotomic.py` | seconds |
| Deficit sanity checks (Theorem A context) | `deficit_check.py` | `python3 deficit_check.py` | seconds |
| Theorem W (p-adic Weyl formula): three Heisenberg-type examples | `padic_weyl_check.py` → `padic_weyl_check.log` | `python3 padic_weyl_check.py` | minutes |
| Class equation of SL₂(Z/pⁿ) in closed form; Heisenberg mod pⁿ | `appr_sl2.py`, `appr_sl2_gf.py` | `python3 appr_sl2_gf.py` | minutes |
| Class equation of G ≀ S_n from that of G | `appr_wreath.py`, `appr_wreath.g` | — | seconds |
| Tambara–Yamagami codegrees; group-only filters | `appr_fusion.py` (contains its own copy of the filters) | `python3 appr_fusion.py` | seconds |

### Modular groups (`modular/`)

| Claim | Script(s) → output | How to run |
|---|---|---|
| Brown's equation for Γ0/Γ1/Γ(N) (genus formula) | `brown_congruence.py` → `brown_congruence_out.txt`; it also writes `brown_gap_check.g` → `brown_gap_check_out.txt` | `python3 brown_congruence.py; gap -q brown_gap_check.g` |
| About 29k finite-index subgroups of Fuchsian / triangle groups | `brown_fuchsian.g` → `brown_fuchsian_out.txt` | `gap -q brown_fuchsian.g` (~1 h) |
| SL₂(Z[1/p]), Bianchi d = 1, 3, SL₃(Z) | `brown_sl2zp.py`, `brown_bianchi.py`, `brown_sl3.py` → `*_out.txt` | `python3 <script>` (seconds to minutes) |
| Virtually free groups: Brown class-graph form; PSL₂(Z) shares its equation only with S₃ ∗_{C₂} S₃; Frobenius pairs; failure of the Landau analogue (F_p² ⋊ (C₃∗C₃)) | `vf_lib.g` (library); `vf_psl2z.g` → `vf_psl2z_out.txt`; `vf_frobenius.g` → `vf_frobenius_out.txt`; `vf_landau.g`; `vf_amalgams.g`, `vf_hnn.g`, `vf_classeq.g` → `vf_classeq_24.txt`; `vf_analyze.py`, `vf_analyze2.py` → `vf_*_collisions.txt` | `gap -q vf_psl2z.g`, etc. The full listings `vf_amalgams_24.txt` (2.9 MB) and `vf_hnn_24.txt` (12 MB) are not included. Regenerate them with `vf_amalgams.g` / `vf_hnn.g` (`VF_MAXN` = 24, ~1 h) before running `vf_analyze*.py`. |
| Large-N means of ε₂, ε₃, μ/N for Γ0(N) | `ell_means.py` | `python3 ell_means.py` (~1 min) |
| Kronecker–Hurwitz = Brown at n = 1; mass formula at n = p | `ell_hurwitz_check.py` | `python3 ell_hurwitz_check.py` |
| Level-N trace formula as class equations: elliptic terms equal Γ0(N)-class counts (22,000 cases); trace formula against PARI modular symbols (4,500 cases); mass formula over (E, C)/F_p | `hecke_lib.py`; `hecke_classes.py` → `hecke_classes_out.txt`; `hecke_ms.gp` → `hecke_ms_out.txt` with `hecke_trace_check.py` → `hecke_trace_check_out.txt`; `hecke_count.gp`, `hecke_count_ms.gp` → `hecke_count*_out.txt` with `hecke_mass_check.py` → `hecke_mass_check_out.txt`; `hecke_examples.py` | `gp -q hecke_ms.gp > hecke_ms_out.txt; python3 hecke_trace_check.py` (minutes) |
| Γ0(p)⁺ / composite-N Atkin–Lehner quotients: fixed points via class numbers, generalized Ogg, genus-0 lists, N ≤ 300 vs PARI | `al_lib.py`; `al_pari_eigs.gp` → `al_data/eigs_*.txt`; `al_verify.py` → `al_data/signatures_300.json`; `al_supersingular.gp`; `al_analysis.py` | `LMIN=1 LMAX=300 STEP=3 OFF=0 gp -q al_pari_eigs.gp` (×3 offsets), then `python3 al_verify.py 300`. `al_analysis.py` also reads `al_data/supersingular_2000.txt`; generate it first with `al_supersingular.gp`. |
| D(G) arrays: the class equation determines A(G) for orders ≤ 200 except 128; (CE, DEG) conditions C1–C10; 21 fake pairs to order 128 | `sm_array.g` → `sm_data/arr_*.txt` (not included, 7–106 MB each); `sm_analyze.py`, `sm_details.py`, `sm_refine.py` → `sm_data/analyze_out.txt`, `sm_data/details_out.txt`; `sm_pair.g` → `sm_data/pair_1_128.txt` with `sm_pair.py` | `gap -q sm_array.g` (hours; see its header for the order ranges a–e), then `python3 sm_analyze.py` |
| Naidu pairs (32#27/49, 192#1493/955): same braided D(G) but different class equations; modular data (S, T) | `sm_dual.g` → `sm_data/dual_*.txt`; `sm_dualcmp.py` (needs `arr_[abc].txt`); `sm_smat.g` → `sm_data/S_*.txt`; `sm_modiso.py` | `python3 sm_modiso.py` (seconds) |
| Modular representation of D(G) equals the permutation representation on commuting pairs | `sm_sl2.g`, `sm_sl2run.g` → `sm_data/sl2_*.txt`; `sm_permcheck.g` → `sm_data/P_*.txt` with `sm_permcheck.py` | — |
| The class equation does not determine rank D(G): SmallGroup(256,326) vs (256,469), r = 688 vs 604 | `rank/rkv.g` → `rank/rkv_out.txt` (0.6 s (m)); `rank/ex.g` (structure, plus an independent element-wise count); `rank/rk.g` with `rank/run_rk.sh` (scan by order) → `rank/rk_scan_out.txt` (orders 201–511 and 729: splits only at 256) | `gap -q rank/rkv.g`; `sh rank/run_rk.sh 256` (hours for 256) |

### Restricted denominators (`restricted/`)

| Claim | Script(s) | How to run | Runtime |
|---|---|---|---|
| Every positive integer is Σ of distinct 1/(pq) (BEG induction, base blocks) | `omega2/omega2_base8.py`, `omega2_base9.py`, `omega2_blocks.py`, `base_blocks.py` (`base*.txt`), `omega2_ell*.py`, `omega2_exactcheck.py`, `beg_checks.py`, `omega2_skip.py`, `omega2_construct.py` | see the headers | minutes |
| Thresholds q ≥ 1.4·10⁻⁴ (Theorem 3; base G gap-free from 263, pools for p ≤ 10⁵) | `omega2_small_stars.py`, `omega2_small_pools.py`, `omega2_small_window.py`, `omega2_small_ehtail.py`, `omega2_small_threshold.py`, `omega2_small_verify.py`; logs `omega2_small_window_*.txt`, `omega2_small_ehtail_*.txt`, `omega2_small_threshold_out.txt` | `python3 omega2_small_pools.py 100000` writes the pool certificate `omega2_small_pools_100000.pkl` (6.3 MB, not included; `omega2_small_pools_2000.pkl` is). Then `python3 omega2_small_verify.py 100000`. | ~1 h for the pools |
| Threshold 5·10⁻⁶ (Theorem 4; exact 2⁻⁹⁶ rounding; Balandraud tail) | `omega2_rig_window.c`, `omega2_rig_ehtail.c`, `omega2_rig_analytic.py`, `omega2_rig_step1.py`, `omega2_rig_sample.py`, `omega2_rig_pools.c` + `omega2_rig_poolcheck.py`, `omega2_rig_struct.c` + `omega2_rig_structcheck.py`, `omega2_rig_halfwin.py`, `omega2_rig_threshold4.py`; logs `omega2_rig_*_out.txt`, `omega2_rig_struct_samples.txt` | The 35M-star pool (~350 MB) is not included. `omega2_rig_pools.c` regenerates it deterministically (~25 min on 3 cores). | hours in total |
| Star-base floors to y = 61 (Theorem R context) | `omega2_floor_stars.py`, `omega2_floor_check.py`; star list `omega2_floor_stars37.txt` | `python3 omega2_floor_stars.py 37 0 1000000` | minutes |
| Explicit representations of 1/101, 1/210, 1/2310, 1/30030, 1/510510, 1/10403, 2/1001, 3/1000003 | `omega2_small_target.py` → `omega2_small_rep_*.txt` | `python3 omega2_small_target.py 1/101 out.txt` | seconds to minutes |
| 2 = Σ 1/(pq) with 15,399 terms; 1 = Σ 1/(pq) with 47 terms (known) | `omega2_construct.py 2` → `two_as_semiprimes_m2.txt`; `semiprime_min.py`, `semiprime_target.py` → `semiprime_*.txt`, `one_as_semiprimes_47terms.txt` | — | minutes |
| ω = 3: C₃ ≤ 0.0054; N(m) asymptotics | `omega3_ell.py` | `python3 omega3_ell.py 400` | minutes |
| 1 = Σ 1/(pqr) with 4,799 distinct sphenic terms | `sphenic/sph_opt.py` → `one_as_sphenic_dense_4799.txt`; checker `sph_verify.py` | `python3 sph_verify.py one_as_sphenic_dense_4799.txt`; to rebuild: `python3 sph_opt.py 25420 19 25547.1` | 0.2 s (m) to verify |
| Lower bound 4,544 terms (exact certificate) | `sphenic/sph_lb_exact.py` → `sph_lb_exact_cert_24000.txt`; independent checker `sph_lb_exact_check.py`; float version `sph_lb.py` | `python3 sph_lb_exact_check.py sph_lb_exact_cert_24000.txt one_as_sphenic_dense_4799.txt` | 4 s / 9 s (m) |
| b(j), g(j) for j ≤ 8; b(8) = 4,865,343,766; criterion a(k) = O₁ + 2b(k−1) for k = 3..9 | `a255305/bk.py` (items), `gen_items.py`, `oddsum.c` → `b*_out.txt`, `semigroup.c` → `g8_out.txt`, `eq_check.py` → `eq_check_out.txt`, `eq_check8_out.txt`; `frob_check.py`, `top_gaps.py`, `b5.py` | `python3 gen_items.py 8 10000000000 it8.txt; OMP_NUM_THREADS=1 ./oddsum it8.txt 10000000000 R8.bin` (the large bitset dumps are not included) | b(8): 30 min (m); b(7): 4 s |
| a(9) = 12,965,534,147 computed directly (independent code) | `a255305/a9check_items.py`, `a9check_sums.c`, `a9check_direct.py` → `a9check_{b8,a8,a9,small}_out.txt` | `python3 a9check_items.py 9 13000000000 all it9.txt; ./a9check_sums it9.txt 17000000000 2 r` (window C = 1.7·10¹⁰, 2 threads, certificate mode `r`). For b(8): `a9check_items.py 8 6500000000 odd it8o.txt`, then `a9check_sums it8o.txt 6500000000 2 r` | 22 min (m) |
| Avoidance lemma; H_j verified for j = 2..8; Frobenius numbers of ⟨T_j ∖ {x}⟩ | `a255305/hcheck.c` (reads an `oddsum` dump), `frobx.c`, `avoid_lemma_check.py DIR` (DIR holds `it{j}.txt` from `gen_items.py`) | see the headers | j = 8: 14 s after the dump |

## Not included

- Data files over 2 MB, all regenerable with the scripts above: `dir2_p2b_products.txt` (35 MB), the raw `dir2_qcomp_*_*.txt` (7.6 MB), `sm_data/arr_*.txt` (7–106 MB), `vf_hnn_24.txt`, `vf_amalgams_24.txt`, `omega2_small_pools_100000.pkl`, the ω = 2 pool binaries, and the `R*.bin` bitsets. `dir2_criterion.txt` (3.7 MB) is included gzipped.
- The research notes (Markdown) and the exploratory scripts that support no claim in the paper.
- Order 768: the SmallGroups data was not installed. The paper settles this order by proof (Corollary on \|G\| = p^a q).
