# Reductions and obstructions for Jacobson's conjecture

Preprint, LaTeX source, and Lean 4 formalization.

| Path | Contents |
|---|---|
| `preprint.pdf` | Preprint |
| `preprint/` | LaTeX source (main file `preprint.tex`, section files, bibliography `refs.bib`) |
| `lean/` | Lean 4 + Mathlib formalization (Lake project, library `JacobsonConjecture`; all `.lean` files flat in `lean/`) |

## Results

Jacobson's conjecture (1956, in its two-sided form) asserts that `⋂ₙ J(R)ⁿ = 0` for every ring `R` that is noetherian on both sides. It is open. Herstein (1965) showed that the one-sided form is false. The known cases are FBN rings, Krull dimension one (Lenagan), the second layer condition (Jategaonkar), and Kosler's FSN rings.

The preprint arranges the reductions of the conjecture into one chain, ending at a precise question about semilocal rings of Krull dimension two.

- **Minimal counterexamples.** A minimal counterexample has a unique minimal ideal `H = ⋂ₙ Jⁿ`, and `J` kills `H` on both sides. The conjecture is equivalent to its form for bimodules finitely generated on both sides. Localizing a minimal counterexample at a suitable finite set of primes gives a semilocal one.
- **Semilocal rings.** For a semilocal ring the following are equivalent:
  - the Artin–Rees property of `J`;
  - the module form of the conjecture;
  - local artinianity of injective hulls of simple modules, `(◇)`;
  - flatness of the `J`-adic completion;
  - the second layer condition at the maximal ideals.

  Most of these equivalences are classical (Jategaonkar).
- **Headline question.** Does some semilocal noetherian ring of Krull dimension two fail `(◇)`? This is the Krull-dimension-two case of a two-sided form of an open localization problem recorded by Bell. A semilocal counterexample of Krull dimension at most two must have a rigid normal form: a bimodule between two prime semilocal rings of Krull dimension exactly two, one failing `(◇)` on each side.
- **Further results:**
  - a zero-socle theorem (`Jᵏ𝔪 ≠ Jᵏ` for every maximal ideal);
  - an Artin–Rees lemma along ideals of corank one;
  - normal-element descent;
  - a reduction of the Krull-dimension-two case with `R/H` semiprime to a module of Krull dimension one;
  - a list of candidate constructions that cannot give counterexamples: complete, graded-local, skew power series, sandwich and Ore-localization families, and `U(𝔰𝔩₂)`.

The introduction states each main theorem together with what is known, what is a reformulation, and what we did not find in the literature. §8 lists the open problems.

## Formalized results

All declarations are in the namespace `JacobsonConjecture`. All 95 theorems in the library depend on at most Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no new axiom. `lean/Axioms.lean` prints the axioms of every theorem in the library.

Conventions: `IsNoetherianRing R` is left noetherian and `IsNoetherianRing Rᵐᵒᵖ` is right noetherian. `J` is `Ring.jacobson R`, and `J_ω = ⋂ₙ Jⁿ` is `jOmega R`. Several results are formalized in their left-module mirror form. The right forms follow by passing to the opposite ring via `mem_jacobson_op_iff`.

File paths are relative to `lean/`. Numbering refers to `preprint.pdf`, whose Appendix A has the same table.

| Paper | Lean name | File |
|---|---|---|
| Statement of JC | `JacobsonConjecture`, `jOmega` | `Basic.lean` |
| Nakayama for J_ω: J·J_ω = J_ω ⇔ J_ω = 0 (left noetherian) | `jacobson_mul_jOmega_eq_iff`, `jOmega_eq_bot_of_jacobson_mul_eq` | `Basic.lean` |
| Table 1, commutative case | `jacobsonConjecture_comm` | `Basic.lean` |
| Table 1, rings module-finite over a central noetherian subring | `iInf_jacobson_pow_eq_bot_of_finite` | `Central.lean` |
| Nakayama on the right: H ⊆ HJ ⇒ H = 0 | `eq_bot_of_le_mul_jacobson`, `jOmega_eq_bot_of_mul_jacobson_eq` | `Reductions.lean` |
| Proposition 3.1(a),(b), minimal counterexample | `exists_minimal_counterexample` | `Reductions.lean` |
| Proposition 3.1(c), for P | `lann_heart_prime`, `lann` | `Heart.lean` |
| Proposition 3.3(b) | `pow_jacobson_ne_succ` | `Symmetry.lean` |
| Jⁿ ∩ H ∈ {0, H} (§3) | `jacobson_pow_inf_dichotomy` | `Symmetry.lean` |
| Lemma 3.5 | `eq_zero_of_mem_inter_mul` | `Witness.lean` |
| Proposition 3.11(a),(b),(d), stable annihilator ideal | `annChain`, `exists_stable_annChain` | `Witness.lean` |
| Theorem 3.14, ring-theoretic core | `heart_le_jOmega`, `jOmega_ne_bot_iff_of_heart` | `Heart.lean` |
| Theorem 4.1, annihilator transfer, right form | `jOmega_eq_bot_of_annihilator_transfer_right` | `Symmetry.lean` |
| Theorem 4.1, left mirror | `jOmega_eq_bot_of_annihilator_transfer` | `Reductions.lean` |
| Theorem 4.4: triangular ring and its noetherianity | `Tri`, `Tri.isNoetherianRing`, `Tri.isNoetherianRing_op` | `Triangular.lean` |
| Equation (1), radical of the triangular ring | `Tri.mem_jacobson_of`, `Tri.inM_mem_jacobson_pow` | `Triangular.lean` |
| Theorem 4.4, (i)⇔(ii), bimodule form | `BimoduleJC`, `bimoduleJC_of_jacobsonConjecture`, `jacobsonConjecture_of_bimoduleJC`, `jacobsonConjecture_iff_bimoduleJC` | `Triangular.lean` |
| Theorem 4.4, the witness in (iii)⇒(i) | `minimal_counterexample_bimodule_witness` | `Reductions.lean` |
| Theorem 4.7, (JT_k) form, left mirror | `jOmega_eq_bot_of_JT` | `Witness.lean` |
| Corollary 6.12, abstract form | `not_principal_cofinal` | `Witness.lean` |
| Proposition 4.12, (⇐) | `jOmega_eq_bot_of_twoSided_AR`, `jOmega_eq_bot_of_twoSided_AR_left` | `Symmetry.lean` |
| Proposition 5.31, first statement | `eq_bot_of_le_mul_add_mul` | `Symmetry.lean` |
| JC for R ⇔ JC for Rᵒᵖ | `mem_jacobson_op_iff`, `op_mem_jacobson_pow_iff`, `op_mem_jOmega_iff`, `jOmega_op_eq_bot_iff` | `Symmetry.lean` |
| Theorem 7.12, sandwich transfer, left mirror | `mem_jacobson_subring`, `leftAR_subring` (predicate `LeftAR`) | `Sandwich.lean` |

Not formalized: Mathlib has no noncommutative Krull dimension, Goldie theory, FBN rings, links or cliques, and no noncommutative completions or Tor in the form needed. So the following are not formalized:
- the semilocal equivalences;
- the zero-socle theorem and the corank-one Artin–Rees lemma;
- normal-element descent and the normal form;
- the Krull-dimension-two reductions;
- the Tor formula;
- the examples (`U(𝔰𝔩₂)`, the habitat ring, Herstein's ring).

| File | Role |
|---|---|
| `Basic.lean` | Statement of JC, `jOmega`, Nakayama for `J_ω`, commutative case |
| `Central.lean` | JC for rings module-finite over a central commutative noetherian subring |
| `Reductions.lean` | Right Nakayama, the minimal counterexample, annihilator transfer, the bimodule witness |
| `Triangular.lean` | Triangular rings, their noetherianity and radical; JC ⇔ bimodule JC |
| `Witness.lean` | Elementary results on the minimal counterexample; the stable annihilator chain; the (JT_k) criterion |
| `Symmetry.lean` | Left–right symmetry of the radical; right-form transfer; two-sided Artin–Rees ⇒ JC; local degeneracy |
| `Sandwich.lean` | Sandwich transfer of the Artin–Rees property to subrings |
| `Heart.lean` | The heart of a subdirectly irreducible ring; primality of its annihilator |

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain (`v4.37.0-rc1`) and Mathlib revision are pinned.

```sh
cd lean
lake exe cache get        # download prebuilt Mathlib
lake build
lake env lean Axioms.lean # print axioms of all theorems
```

The preprint builds with `latexmk -pdf preprint.tex` in `preprint/`.
