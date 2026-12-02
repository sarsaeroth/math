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
- **Formalization.** The reductions to a minimal counterexample and to bimodules, the semilocal equivalences that do not involve the completion, the zero-socle theorem and the reduction in Krull dimension two are formalized in Lean 4 with Mathlib. So are the classical results they rest on that Mathlib lacks: Goldie's, Lenagan's, Ginn–Moss's and Cauchon's theorems, JC for FBN rings, and Jategaonkar's Main Lemma in the case used here. Lenagan's Krull-dimension-one theorem (L) remains a hypothesis.

The introduction states each main theorem together with what is known, what is a reformulation, and what we did not find in the literature. §8 lists the open problems.

## Formalized results

The Lean library has 42 files. Most of the noncommutative ring theory the paper needs is not in Mathlib, so the library builds it first:
- essential submodules, the socle and uniform dimension;
- noncommutative prime and semiprime ideals, the prime radical and minimal primes;
- semilocal rings;
- Gabriel–Rentschler deviation and Krull dimension;
- Goldie's theorem, and the embedding of torsion-free modules in free modules;
- Lenagan's theorem (1975) and the Ginn–Moss theorem;
- bounded and FBN rings, Cauchon's theorem, and JC for FBN rings;
- links, cliques, affiliated primes, Jategaonkar's Main Lemma (case of a torsion-free first layer) and the second layer condition.

All declarations are in the namespace `JacobsonConjecture`. `lean/Axioms.lean` prints the axioms of 712 declarations, including every theorem listed below. Each depends on at most Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`): 594 use all three, 83 use one or two of them, and 35 use none. There is no `sorry`, no `native_decide`, and no new axiom.

Conventions:
- `IsNoetherianRing R` is left noetherian and `IsNoetherianRing Rᵐᵒᵖ` is right noetherian. Right ideals and right modules are ideals and modules over `Rᵐᵒᵖ`.
- `J` is `Ring.jacobson R`, `J_ω = ⋂ₙ Jⁿ` is `jOmega R`, and `rK R`, `lK R` are the right and left Krull dimensions.
- Most results are formalized in their left-module mirror form (`LeftAR`, `LeftModuleJC`, `LeftDiamond`, `LeftSLC`). The right forms follow by passing to `Rᵐᵒᵖ` via `mem_jacobson_op_iff`.
- A minimal counterexample is not a structure. Theorems about it assume only the properties they use, so they are more general than the paper's statements.

File paths are relative to `lean/`. Numbering refers to `preprint.pdf`. The table covers the main results; Appendix A of the preprint has the full table and states where the formal statements differ from the paper.

| Paper | Lean name | File |
|---|---|---|
| Statement of JC | `JacobsonConjecture`, `jOmega` | `Basic.lean` |
| Table 1, commutative rings | `jacobsonConjecture_comm` | `Basic.lean` |
| Table 1, FBN rings (Jategaonkar, Cauchon) | `IsLeftFBN.jOmega_eq_bot`, `IsRightFBN.jOmega_eq_bot` | `Cauchon.lean` |
| Lemma 2.2, witnesses | `not_leftModuleJC_iff_exists_witness` | `SemilocalAR.lean` |
| Theorem 2.6, Ginn–Moss | `ginnMoss` | `GinnMoss.lean` |
| Theorem 2.7, finite annihilation | `finann` | `FinAnn.lean` |
| Goldie's theorem (cited input) | `isSemisimpleRing_oreLocalization`, `isSemisimpleRing_rightQuotientRing` | `Goldie.lean` |
| Lenagan's theorem, 1975 (cited input) | `lenagan`, `lenagan_bimodule` | `Lenagan.lean` |
| Cauchon's theorem, condition (H) for FBN rings (cited input) | `IsLeftFBN.gabrielH`, `IsLeftFBN.leftModuleJC` | `Cauchon.lean` |
| Jategaonkar's Main Lemma, torsion-free first layer (cited input) | `mainLemma` | `Links.lean` |
| Lemma 5.6 (GW Thm 7.11, linked primes) | `isLinked_isArtinian_iff` | `ArtClique.lean` |
| Theorem 5.7 (BCM17 Prop 3.3) | `slcfinite` | `SLC.lean` |
| Proposition 3.1, minimal counterexample | `exists_minimal_counterexample`, `lann_heart_prime`, `isPrimeTwoSided_rann_heart` | `Reductions.lean`, `Heart.lean`, `HeartAnn.lean` |
| Proposition 3.4, H torsion-free, Krull dimensions | `lann_heart_torsionFree`, `rann_heart_torsionFree`, `kdim_ideal_eq_lK` | `HeartTorsion.lean`, `KdimTools.lean` |
| Proposition 3.11, stable annihilator ideal | `exists_stable_annChain`, `exists_mem_jacobson_regular_of_stableAnn` | `Witness.lean`, `MinimalKdim.lean` |
| Theorem 3.12, dimension-free form (generalized) | `dimfree`, `dimfree_witness` | `DimFree.lean` |
| Theorem 4.1, annihilator transfer | `jOmega_eq_bot_of_annihilator_transfer_right` | `Symmetry.lean` |
| Theorem 4.4, (i)⇔(ii), bimodule form | `jacobsonConjecture_iff_bimoduleJC` | `Triangular.lean` |
| Theorem 4.6, residual transfer | `jOmega_eq_bot_of_residual` | `ResidualJT.lean` |
| Theorem 4.7, finite-annihilation criterion | `finanncrit` | `FinAnn.lean` |
| Theorem 4.9, Corollary 4.10 | `JT_iff_leftModuleJC`, `FA_iff_isArtinianRing_quotient_annihilator`, `IsPrimeRing.JT_iff_leftModuleJC` | `ResidualJT.lean`, `Closers.lean` |
| Proposition 4.12, JC ⇔ two-sided AR in a class | `propC_class` | `Closers.lean` |
| Theorem 5.1, (a)⇔(b)⇔(c)⇔(d) | `IsSemilocalRing.leftAR_tfae` | `SemilocalAR.lean` |
| Theorem 5.1(h), Theorem 5.10, (◇) ⇔ second layer condition | `IsSemilocalRing.leftDiamond_iff_leftSLC` | `SLC.lean` |
| Lemma 5.3 | `isRightBounded_quotient_of_rK_le_one` | `Bounded.lean` |
| Corollary 5.4, semilocal rings of Krull dimension ≤ 1 | `isRightFBN_iff`, `semilocalS_b_uncond`, `semilocalS_c_uncond` | `Bounded.lean`, `Cauchon.lean` |
| Theorem 5.8 | `IsSemilocalRing.slcdiamond` | `SLC.lean` |
| Proposition 5.26 | `IsSemilocalRing.faithJ` | `Closers.lean` |
| Theorem 5.27, zero socle | `IsSemilocalRing.thmA` | `Closers.lean` |
| Proposition 5.32 | `not_genA` | `ZeroSocle.lean` |
| Corollary 5.46, semilocal case of 3.12 | `semilocaldimfree` | `SemilocalDimFree.lean` |
| Lemma 6.1 | `jOmega_eq_bot_of_mem_jOmega_of_rann` | `SemiprimeKdim.lean` |
| Theorem 6.2, semiprime rings ((L) as a hypothesis) | `jOmega_eq_bot_of_isSemiprimeRing` | `SemiprimeKdim.lean` |
| Proposition 6.3 | `exists_mem_rann_regMod`, `semiprimeRb_c`, `semiprimeRb_e` | `TorsionFreeEmbed.lean`, `Kdim2.lean` |
| Theorem 6.5, Krull dimension two | `thm_kdim2`, `not_MJC1Quot_of_kdim2` | `Kdim2.lean` |
| Theorem 6.7(a)–(d),(f) | `thmEssential_a` … `thmEssential_d`, `thmEssential_f` | `EssentialPrimes.lean` |
| Proposition 7.6 | `IsPrimeRing.faithsmall` | `Bounded.lean` |
| Theorem 7.12, sandwich transfer | `leftAR_subring` | `Sandwich.lean` |

Where the formal statements differ from the paper (details in Appendix A):
- `IsLeftBounded` asks for a nonzero ideal inside each essential one-sided ideal. This is the standard notion on prime rings, and the library uses it only on prime rings.
- `mainLemma` covers only the case of a torsion-free first layer, which is the case used. `LeftSLC` is the second layer condition in the form "case (b) of the Main Lemma never occurs". Its equivalence with the usual definition (GW Thm 12.1) is not formalized.
- `thm_kdim2` is an existence statement: it gives some `d` and some maximal `𝔡`, not every choice.
- `BimoduleJC` covers the `⋂ₙ M J(B)ⁿ = 0` half of Theorem 4.4(ii). The other half follows by symmetry and is not needed for the equivalence.
- `dimfree` is more general than Theorem 3.12: no minimality, and any `𝔡` in the stated range. `semilocaldimfree` adds `k ≥ 1` and `W H = 0`.

Not formalized:
- the statements about completions, flatness, Tor and Ext (Theorem 5.1(e)–(g), Theorems 2.10, 2.11, 3.7, and the Tor clause of Theorem A(iii));
- Lenagan's Krull-dimension-one theorem (L), which is a hypothesis in Lean, and Theorem 6.7(e), which uses it;
- the general Main Lemma, Bell's form of it, and Theorem 5.25;
- localization (beyond the ring-theoretic core of Theorem 3.14) and Theorem C(iii);
- the normal form, corank-one Artin–Rees, normal-element descent, annihilator avoidance and the central-field induction (§§5.5–5.9);
- §§6.2–6.3 except Corollary 6.12;
- class-level "consequently" sentences, such as the last sentence of Corollary 5.46;
- the examples and constructions of §7 other than Proposition 7.6 and Theorem 7.12 (`U(𝔰𝔩₂)`, the habitat ring, Herstein's ring, skew power series, graded and Ore-localized rings).

| File | Role |
|---|---|
| `Basic.lean` | Statement of JC, `jOmega`, Nakayama for `J_ω`, commutative case |
| `Central.lean` | JC for rings module-finite over a central commutative noetherian subring |
| `Reductions.lean` | Right Nakayama, the minimal counterexample, annihilator transfer, the bimodule witness |
| `Triangular.lean` | Triangular rings, their noetherianity and radical; JC ⇔ bimodule JC |
| `Witness.lean` | The minimal counterexample: Lemma 3.5, the stable annihilator chain, the (JT_k) criterion |
| `Symmetry.lean` | Left–right symmetry of the radical; right-form transfer; two-sided AR ⇒ JC; local degeneracy |
| `Sandwich.lean` | Sandwich transfer of the Artin–Rees property to subrings |
| `Heart.lean` | The heart of a subdirectly irreducible ring; primality of its left annihilator |
| `Deviation.lean` | Gabriel–Rentschler deviation of intervals in a partial order; existence under ACC; exact-sequence formula |
| `KrullDim.lean` | Krull dimension of modules, `lK`, `rK`; Lemma 2.5 |
| `KdimTools.lean` | Krull dimension of factor rings, ideals, and rings modulo a square-zero ideal |
| `Essential.lean` | Essential submodules and extensions, socle, subdirectly irreducible modules |
| `Uniform.lean` | Uniform submodules; finite essential sums of uniforms in noetherian modules |
| `PrimeIdeals.lean` | Noncommutative prime and semiprime ideals and rings, prime radical, one-sided annihilators |
| `MinimalPrimes.lean` | Semiprime ideals as intersections of primes; minimal primes; nilpotent prime radical |
| `Semilocal.lean` | Semilocal rings; finite length ⇔ killed by a power of `J` |
| `Singular.lean` | Singular ideal, nil ideals in semiprime rings, annihilator chain conditions |
| `Goldie.lean` | Goldie's theorem, left and right forms; Ore condition; classical quotient rings |
| `GoldieSimple.lean` | A prime ring with a simple torsion-free module is simple artinian (Lemma 5.21(b)) |
| `TorsionFreeEmbed.lean` | Torsion-free f.g. modules embed in free modules; Proposition 6.3(a),(b) |
| `SemilocalAR.lean` | Witnesses, module AR, module JC, (◇); Theorem 5.1(a)–(d) |
| `ZeroSocle.lean` | The zero-socle theorem (5.27) in one-sided forms; Proposition 5.32 |
| `ResidualJT.lean` | Residual transfer, (JT_k), Lemma 4.8, Theorem 4.9(a), Proposition 4.11 |
| `HeartAnn.lean` | Annihilators of the heart: `R/ann ↪ Hᵗ`, primality of the right annihilator, finite length |
| `HeartTorsion.lean` | Torsion-freeness of the heart (Proposition 3.4); Lemma 5.21(a) |
| `MinimalKdim.lean` | Lemma 3.5 with remark, Proposition 3.11(d),(e), Krull-dimension drops in the minimal counterexample |
| `SemiprimeKdim.lean` | Lemma 6.1 and Theorem 6.2 (semiprime rings) |
| `Bounded.lean` | Bounded and FBN rings, Lemma 5.3, Corollary 5.4(a), Proposition 7.6 |
| `DimFree.lean` | The dimension-free form (Theorem 3.12) |
| `Lenagan.lean` | Lenagan's theorem on artinian ideals and its bimodule form |
| `GinnMoss.lean` | The Ginn–Moss theorem |
| `FinAnn.lean` | Finite annihilation, Theorem 2.7, Corollary 2.8, (FA_k) ⇒ (JT_k), Theorem 4.7 |
| `FBN.lean` | Gabriel's condition (H) ⇒ module JC; primitive factors of FBN rings are artinian |
| `Closers.lean` | Proposition 5.26, Theorem 5.27 as stated, Theorem 4.9(b),(c), Corollary 4.10, Proposition 4.12 |
| `EssentialPrimes.lean` | Lemma 6.6 and Theorem 6.7(a)–(d),(f) |
| `Kdim2.lean` | Proposition 6.3(c),(e) and Theorem 6.5 |
| `SemilocalDimFree.lean` | Corollary 5.46 |
| `Links.lean` | Links, cliques, affiliated primes and series, the Main Lemma, the second layer condition |
| `ArtClique.lean` | Lemma 5.6: linked primes have artinian factors together |
| `SLC.lean` | Theorem 5.7, Theorem 5.8, Theorem 5.10 |
| `Cauchon.lean` | Cauchon's theorem, JC for FBN rings, Corollary 5.4(b),(c) |
| `Sanity.lean` | Sanity checks: simple rings are prime, `M₂(ℚ)` is prime but not a domain, `Kdim ℤ = 1` |

`Axioms.lean` imports all 42 files and prints the axioms of 712 declarations.

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain (`v4.37.0-rc1`) and Mathlib revision are pinned.

```sh
cd lean
lake exe cache get        # download prebuilt Mathlib
lake build
lake env lean Axioms.lean # print axioms of all theorems
```

The preprint builds with `latexmk -pdf preprint.tex` in `preprint/`.
