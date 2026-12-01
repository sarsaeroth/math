# Below the square-root barrier for Giuga and Lehmer numbers

Preprint, LaTeX source, Lean 4 formalization, and verification scripts.

| Path | Contents |
|---|---|
| `preprint.pdf` | Preprint |
| `preprint/` | LaTeX source (main file `preprint.tex`, section files, bibliography `refs.bib`) |
| `lean/` | Lean 4 + Mathlib formalization (Lake project, library `AgohGiugaLean`; all `.lean` files flat in `lean/`) |
| `scripts/` | Python scripts that test the identities and finite claims used in the preprint (see `scripts/README.md`) |

## Results

Three families are counted by the same method, Pomerance's dense-divisor method:
- **Giuga numbers:** n′ ≡ 1 (mod n), where n′ = Σ_{p|n} n/p.
- **Lehmer numbers:** φ(n) | n − 1.
- **Counterexamples to the Agoh–Giuga conjecture:** numbers that are both Giuga and Carmichael.

For all three the method stops at x^{1/2}. The new idea is this.
- If d | n and d > √n, then n = d·r(d), where r(d) is the inverse of d′ mod d (or of d mod φ(d) for Lehmer numbers).
- A prime factor y of d turns the condition "r(d) is small" into a Kloosterman fraction with a modulus that does not depend on y. The arithmetic twist becomes a translation.

- **Theorem A.** For 0 < ε ≤ 1/120, Giuga numbers n ≤ x with P(n) ≥ x^{7/30+ε} number ≪ x^{1/2−ε/30+o(1)}. Those with P₂(n) ≥ x^{1/6+ε} number ≪ x^{1/2−ε/5+o(1)}. The basic form (Theorem 3.4) has exponent 1/4 and saving x^{−2ε/3}.
- **Theorem B.** Lehmer numbers n ≤ x with P(n) ≥ x^{1/4+ε} number ≪ x^{1/2−2ε/3+o(1)}.
- **Theorem C.** The number of Giuga numbers up to x is ≪ √(x·log₂x/log₃x).
- **Theorem D** (Agoh–Giuga counterexamples).
  1. Every odd Giuga number has at least 14 prime factors (formally verified).
  2. A power saving for the counterexample count is equivalent to one for the counterexamples with λ(n) ≤ x^δ.
  3. Conditionally on Theorem 1.1 of Pollack (arXiv:2606.19132), the number of counterexamples up to x is ≪ x^{1/2}·𝓛(x)^{−1/2+o(1)}, where 𝓛(x) = exp(log x·log₃x/log₂x).
  4. Under Hypothesis U, divisors with tiny λ are not power-sparse, so λ alone cannot reach the core in part 2.
- **Theorem E.** Over 𝔽_q with q = p^m and 6 | m, the polynomial T^{p²} − T^p + T is a product of p² distinct linear primes and is both Giuga and Korselt. So any proof of the Agoh–Giuga conjecture must use a property of ℤ that 𝔽_q[T] lacks, such as Σ1/p − 1/n ≥ 1.

Section 10 explains where the method stops:
- residue-blind counting cannot beat √x, even with all archimedean constraints;
- three-prime clusters lead to sums in the Burgess range;
- the λ-small core of the counterexamples.

## Formalized results

All results below depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide` and no new axiom. The finite search in the ω ≥ 14 proof is checked by the kernel (`decide +kernel`). `lean/Axioms.lean` prints the axioms of all 58 listed theorems. Names are in the namespace `MathFormal.AgohGiuga`, and file paths are relative to `lean/`.

| Paper statement | Lean name | File |
|---|---|---|
| Lemma 2.1: Giuga ⇔ n′ ≡ 1 (mod n) | `giuga_cond_iff_deriv`, `giuga_iff_deriv` | `Deriv.lean` |
| gcd(d′, d) = 1; product rule | `deriv_coprime`, `deriv_mul` | `Deriv.lean` |
| Lemma 2.8: n = d·r(d) for d > √n | `giuga_div_mod`, `giuga_eq_mul_r` | `Deriv.lean` |
| Lemma 2.9 (explicit formula, integer form) | `rr_mul_cofactor_modEq`, `rr_partial_fraction` | `Deriv.lean` |
| Lemmas 2.3–2.4 (gap lemma, dense divisors) | `gap_lemma`, `gap_lemma_omega`, `dense_divisors`, `giuga_dense_divisors` | `GapDense.lean` |
| Lemma 7.1 (consecutive divisors) | `gap_roughness`, `gap_roughness_not_dvd`, `least_divisor_rough` | `Roughness.lean` |
| Lemma 3.1, congruence form (a permutation of (ℤ/f²)^×) | `bijection_units_sq`, `bijEquiv` | `Bijection.lean` |
| Lemma 2.5 and Proposition 2.6 (the √x bound, explicit constants) | `giuga_sq_dvd_sub`, `card_le_of_dvd_sub`, `giuga_count_le`, `giuga_count_le_sqrt` | `Counting.lean` |
| Lemma 8.2 (mod-4 lemma) | `card_mod_four`, `giuga_eq`, `odd_giuga_card_mod_four` | `ModFour.lean`, `GiugaEq.lean` |
| **Theorem 8.4** (odd Giuga numbers have ω ≥ 14) | `card_ge_fourteen`, `odd_giuga_omega_ge_fourteen`, `IsGiuga.odd_card_ge_fourteen` | `Omega14.lean`, `Deriv.lean` |
| Lemma 6.1 (Lehmer basics) | `IsLehmer.coprime_totient`, `IsLehmer.squarefree`, `IsLehmer.odd`, `IsLehmer.not_dvd_sub_one`, `IsLehmer.coprime_totient_of_dvd` | `Lehmer.lean` |
| Lemma 6.2: n = d·r_L(d) | `rL_spec`, `rL_lt`, `IsLehmer.div_modEq_rL`, `IsLehmer.eq_mul_rL` | `Lehmer.lean` |
| Lemma 6.3: the variable j, with fyk − 1 = (y−1)(jy+1) | `lemma2_identity`, `lemma2_dvd_iff`, `lemma2_totient_dvd_iff`, `lemma2_j_unique`, `IsLehmer.j_unique` | `Lehmer.lean` |
| Lehmer gap lemma and dense divisors | `IsLehmer.gap_lemma`, `IsLehmer.gap_lemma_two_mul`, `IsLehmer.dense_divisors`, `IsLehmer.dense_divisors_div_max` | `Lehmer.lean` |

The full table is in Appendix A of the preprint.

**Proved in the paper only:**
- all exponential-sum arguments (Lemmas 3.3, 4.1, 5.2, 5.3, 6.5, 6.6) and Theorems A and B, since the Weil and Weil–Estermann bounds are not in Mathlib;
- Theorem C;
- Section 8 apart from ω ≥ 14;
- Theorem E;
- Section 10.

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain (`v4.37.0-rc1`) and Mathlib revision are pinned.

```sh
cd lean
lake exe cache get        # download prebuilt Mathlib
lake build
lake env lean Axioms.lean # print axioms of all main theorems
```

The preprint builds with `pdflatex preprint && bibtex preprint && pdflatex preprint && pdflatex preprint` in `preprint/`.
