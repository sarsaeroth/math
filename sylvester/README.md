# Squarefree terms of Sylvester's sequence and the non-Wieferich problem: exact criteria, partial results and barriers

Preprint, LaTeX source, and Lean 4 formalization.

| Path | Contents |
|---|---|
| `preprint.pdf` | Preprint |
| `preprint/` | LaTeX source (main file `preprint.tex`, section files, bibliography `refs.bib`) |
| `lean/` | Lean 4 + Mathlib formalization (Lake project, library `SylvesterLean`; all `.lean` files flat in `lean/`) |
| `scripts/` | Check scripts: PARI/GP (`*.gp`, run by `run_all.sh`), Python and C (`other/`), and the long Sylvester-sequence searches in C (`search/`) |

## Results

Sylvester's sequence is s₁ = 2, sₙ₊₁ = sₙ² − sₙ + 1. Whether infinitely many sₙ are squarefree is open. This paper
does not settle it. It proves the following.

- **Theorem A** (moving target, Theorem 2.7 and Corollary 2.8). Let p | sₘ be an odd prime that is not critical.
  Then p² | sₘ if and only if the Fermat quotient q_p(2) is congruent mod p to a target τ_p, which is computed from the
  orbit of 2 modulo p alone. Exactly one of the p lifts of the seed modulo p² gives a square factor. So squarefreeness
  is a Wieferich problem whose target moves with p.
- **Theorem B** (Theorems 2.12 and 2.14). The target cannot be removed by a conserved quantity: the jet maps of
  x² − x + 1 have no arithmetic first integrals of degree below p/2. Over 𝔽_q[T], where the derivative is additive,
  the squarefreeness question can be answered.
- **Theorem C** (partial results on Sylvester's sequence, Theorems 2.15, 2.17 and 2.18).
  - sₘ ≡ 3 or 7 (mod 8) and sₘ ≡ 7 (mod 9), with a parity dichotomy for the exponents.
  - d² | sₙ forces d ≢ ±1 (mod sₙ₋₂).
  - The squarefree part uₙ of sₙ satisfies uₙ ≫ (log sₙ)²/(log log sₙ)⁴.
- **Theorem D** (odd Wieferich exponents, Theorem 3.13). With w_p = v_p(2^(p−1) − 1), at least (C − o(1)) log₂ x
  primes p ≤ x have w_p odd. C = 1.6478 by hand, C = 2.2662 with an exact finite computation, and C = 2.5678 with a
  computer-assisted refinement.
- **Theorem E** (few prime factors, Theorems 3.16–3.19). The n with 2ⁿ − 1 powerful are described exactly. If
  Ω(2ⁿ − 1) ≤ 4, or Ω(2ⁿ − 1) ≤ 6 and 2ⁿ − 1 is not of the shape p³q², then some prime p ∥ 2ⁿ − 1 is non-Wieferich.
- **Theorem F** (Small Derivatives Conjecture for ω(2ⁿ − 1) = 2, Theorem 3.27). On this family the Leibniz form of
  the missing step holds, with the sharp exponent 1/2. There it carries no information about the rungs of the ladder.
- **Theorem G** (two bases, Lemma 4.12, Theorem 4.13, Corollary 4.14). Every prime factor of
  G(p) = gcd(2^p − 1, 3^p − 1) is below e^(1.0077√p). So G(p) = 1 whenever 2^p − 1 has no prime factor below that
  bound, in particular at every Mersenne prime exponent.
- **Theorem H** (Erdős's h(p), Theorems 4.24 and 4.26, using the Burgess and Konyagin–Pomerance bounds).
  - h(p) ≪ p^(1/(4√e)+ε) for all primes p.
  - h(p) ≤ (8 + o(1)) log² p under GRH.
  - For every α > (5 + √37)/6 = 1.8471…, h(p) ≤ (log p)^α for all but O(y^(1−δ)) primes p ≤ y.
- **Theorem I** (barriers, Section 5).
  - All p-adic data of 2 are shared by an element that is Wieferich at every prime (Theorem 5.2).
  - A sieve for pairwise coprime sequences needs an input as strong as its conclusion (Theorem 5.8).
  - For two bases, the exponent 3/2 in Matthews' bound is optimal for certificates that are blind to the individual
    primes (Proposition 5.20). Sets of virtual primes satisfy five specified types of counting input and have mass of
    order y^(3/2) (Theorem 5.21). For three bases the corresponding mass is y^(4/3) (Proposition 5.23).
  - Per-prime data cannot separate real from virtual primes (Lemma 5.24).

**Not proved.** The paper does not prove that infinitely many sₙ are squarefree, not powerful, or composite. It does
not prove that there are infinitely many non-Wieferich primes, or that 2 or 3 is non-Wieferich at infinitely many
primes, or that rad(2ⁿ − 1) ≥ 2^(εn) infinitely often. It does not prove that G(p) = 1 for infinitely many primes p,
or that h(p) ≤ B for infinitely many p for any fixed B. The conditional statements are implications from open
hypotheses; Section 6 collects them in one dependency table.

## Formalized results

Only finite and elementary statements are formalized. All results below depend only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide` and no new axiom.
`lean/Axioms.lean` prints the axioms of all 213 main theorems. Where only part of a statement is formalized, the
table says which part; Table 6 of the preprint and `lean/README.md` give the details.

File paths are relative to `lean/`.

| Paper statement | Lean name | File |
|---|---|---|
| Lemma 2.1 (basic facts on sₙ) | `sylv_succ_sub_one_prod`, `sylv_coprime`, `orderOf_sylv_eq_six`, `two_mul_le` | `Sylvester.lean` |
| Theorem 2.3 (Fermat-quotient criterion) | `fq_valuation`, `fq_tp`, `fq_sum` | `Sylvester.lean` |
| Lemma 2.4 (chain rule), Proposition 2.5 (orbit) | `chain_rule`, `Gam_congr`, `delta_orbit`, `AB_congr` | `MovingTarget.lean` |
| **Theorem A**: Theorem 2.7 (moving target), Corollary 2.8 | `moving_target`, `moving_target_generic`, `critical_sq`, `critical_orbit`, `bad_lift_iff` | `MovingTarget.lean` |
| Theorem 2.15 (i), (ii), first part of (iii) | `sylv_mod_eight`, `sylv_mod_nine`; `exists_odd_exp_three_mod_four`, `exists_exp_mod_nine`, `dichotomy_count` | `Sylvester.lean`, `Residues.lean` |
| Theorem 2.17(a) | `sse_a` | `SSE.lean` |
| Lemma 3.1 (lifting the exponent), Lemma 3.2 (valuations of Φₙ(2)) | `lte`, `cyc_valuation`, `primitive_part`, `nonprimitive_part` | `NW.lean`, `Cyc.lean` |
| Theorem 3.16 (powerful values); closure step of Theorem 3.17 | `mem_E_iff`, `F_infinite_iff_no_progression`, `chain_step` | `NW.lean` |
| Theorems 3.18, 3.19 (Ω ≤ 4, Ω ≤ 6) | `omega4`, `omega4_count`, `omega6`, `omega6_b`, `omega6_count` | `Omega4.lean`, `Omega6.lean` |
| Lemma 3.21 (divisibility part), Lemma 3.22(a), Theorem 3.24(a),(b) | `gcd_dvd_leibniz`, `lemmaF`, `MSslack_a`, `MSslack_b` | `MSslack.lean`, `LemmaF.lean` |
| Theorem 3.27(b), lattice identities of (c), (d) | `psiStar_mem`, `two_p_smul_mem_span`, `C2d_min_norm`, `sdc2d`, `sdc2d_unique` | `PastenC2.lean`, `NW.lean` |
| Lemma 4.1 (core), Proposition 4.4(a) | `sq_dvd_two_three_iff`, `prop5a`, `prop5a_padicVal` | `Prop5.lean` |
| Lemma 4.5(c), Lemma 4.6 (Matthews' bound for M(y)), Proposition 4.8(a) (finite form) | `two_le_wEll_iff`, `matthews`, `B10b` | `B10.lean`, `Matthews.lean` |
| Lemma 4.7 (elementary part) | `factK`, `two_dvd_iEll` | `FactK.lean` |
| Lemma 4.11 (witness structure; Sophie Germain forcing) | `witness_orderOf`, `witness_ge`, `G_coprime`, `witness_mod24`, `sophieGermain_dvd_G` | `Witness.lean` |
| Lemma 4.12 via Minkowski (lattices of prime index or in triangular form) | `lemmaM`, `witness_log_lt_cM`, `lemmaM_index_prime` | `Minkowski.lean`, `Sublattice.lean` |
| **Theorem G**: Theorem 4.13 (E ⊆ E₂₄ ⊆ good), Corollary 4.14 (Mersenne prime ⇒ G(p) = 1) | `E_subset_E24`, `E24_good_cM`, `E_good_cM`, `G_eq_one_of_mersenne_prime` | `Minkowski.lean`, `C7.lean` |
| Theorem 4.16, the finite T° core | `dvd_G_mul_pred`, `Tcirc_ge` | `Tcirc.lean` |
| Lemma 4.19 (h(p) and n_ℓ) | `bp_isLeast_prime`, `lt_bp_iff_witness`, `nEll_prime`, `nEll_le_bp`, `bp_eq_three_iff` | `BP.lean` |
| Lemma 4.20 (confinement, first statement) | `F0`, `F0_subgroup` | `F0.lean` |
| Theorem 5.8 (sieve wall) | `sieve_wall`, `sieve_wall_two`, `isP2_of_omega` | `Sieve.lean` |
| Theorem 5.13 (exact additivity) | `additive_a`, `additive_b`, `additive_c` | `NW.lean`, `Additive.lean` |
| Propositions 5.20 and 5.23, combinatorial core (G1 lattice counting) | `G1_count`, `G1_two`, `G1_three`, `exists_latt_eq` | `G1.lean` |
| Lemma 5.24 (Invariance Lemma) | `inv_lemma`, `inv_invariant`, `subgroup_eq_of_card_eq`, `realisation` | `Inv.lean` |

The library also contains results that are not statements of the preprint: G(p) = 1 when (3^p − 1)/2 is prime, and
the exact criterion G(p) = 1 iff gcd(2^p − 1, 3·2^j − 1) = 1 for 1 ≤ j < p (`G_eq_one_of_half_prime`,
`G_eq_one_iff_gcd`, `C7.lean`); and an optimisation lemma, exponent bookkeeping and root bounds ported from earlier
notes (`Opt.lean`, `Bookkeeping.lean`, `Arith.lean`).

Proved in the paper only:
- everything that rests on analytic inputs: the large sieve, Burgess, GRH, the PNT, Mertens, Konyagin–Pomerance,
  Mattarei, Baker, Bombieri–Vinogradov and Chebotarev (among them Theorems D and H);
- all computer-assisted and conditional statements;
- Theorems 2.12 and 2.14 (Theorem B), Theorem 2.18, Theorem 2.17(b) (only sketched in the paper);
- Theorem 5.2, Theorem 5.21 and the bounds in Propositions 5.20 and 5.23;
- Lemma 3.23, Theorem 3.24(c), Corollary 3.25, the count in Theorem 3.17, the size bounds in Lemma 3.21;
- the parts of the statements above that the table of the preprint marks as not formalized.

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain (`v4.37.0-rc1`) and Mathlib revision are pinned.

```sh
cd lean
lake exe cache get        # download prebuilt Mathlib
lake build
lake env lean Axioms.lean # print axioms of all main theorems
```

The preprint builds with `pdflatex preprint && bibtex preprint && pdflatex preprint && pdflatex preprint` in `preprint/`.
