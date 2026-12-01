# The Lai–Sprang counterexamples to the P(t)-adic Littlewood conjecture: a formal verification, the limits of the descent, and lower bounds for Littlewood exceptional sets

Preprint, LaTeX source, and Lean 4 formalization.

| Path | Contents |
|---|---|
| `preprint.pdf` | Preprint |
| `preprint/` | LaTeX source (main file `preprint.tex`, section files, bibliography `refs.bib`) |
| `lean/` | Lean 4 + Mathlib formalization (Lake project, library `LittlewoodLean`; all `.lean` files flat in `lean/`) |
| `scripts/` | `mahler.c`, which finds the finite certificates of Remark 4.3 |

## Results

- **Theorem A** (Lai–Sprang, arXiv:2606.00633, Thm 1.2; formally verified). Let p be an odd prime and r = v₂(p−1), and let Λ be the Lai–Sprang series. For every field K ⊇ 𝔽_p, every P ∈ K[t] of degree d ≥ 1, every N ≠ 0 and every k ≥ 0:

  `|NPᵏ| · |NPᵏ|_P · |⟨NPᵏ Λ(P(t))⟩| ≥ 2^(−2^(r+1) d)`

  So Λ(P(t)) is a counterexample to the P(t)-adic Littlewood conjecture.
- **Theorem B.** The base-3 analogue of the Lai–Sprang descent (cube roots of unity, non-cubes) fails at its base case, in every characteristic ≠ 3. The sequence is 3^r-periodic on the window (2·3^(r−1), 5·3^(r−1)].
- **Theorem C.** In characteristic 2, the Lai–Sprang elimination collapses to a perfect square, `t^m R_o Q^σ`. The only condition it leaves is exactly the input of a lossless lift `N ↦ N(t²)`, so no base-2 descent of this type exists. Over 𝔽₄ the relevant series are sums `u + ωv` of two Artin–Schreier quadratics.
- **Theorem D** (classical, hyperbolic scale). If `(α,β)` is a Littlewood counterexample with constant c, then so is `((α+a)/d₂, (β+b)/d₃)`, with constant `c/(d₂d₃)`. Hence:
  - every level set E_δ meets every rectangle of area 4δ/c;
  - E_δ misses a rectangle of area 4δ;
  - the conjecture fails iff, for some K and all small δ, E_δ meets every rectangle of area Kδ.
- **Theorem E** (the Badziahin–Pavlenkov–Zorin mechanism off the Littlewood slice).
  - *Wall limits.* Limits of the Littlewood lattice along a wall of the Weyl cone keep the constant. They form a set of positive `r/log(1/r)`-Hausdorff measure.
  - *Quadratic fibre.* For a real quadratic order 𝒪, the set E_𝒪 ⊂ 𝕋² of characters with `inf |N(η)|·‖ℓ(η)‖ > 0` is invariant under a hyperbolic toral automorphism with the same constant. It is either empty or of positive `1/log(1/r)`-measure. If E_𝒪 = ∅, the Littlewood conjecture holds for all pairs with β ∈ K.

## Formalized results

All results below depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide` and no new axiom. `lean/Axioms.lean` prints the axioms of every theorem listed.

File paths are relative to `lean/`.

| Paper statement | Lean name | File |
|---|---|---|
| Lai–Sprang Prop. 2.3 (abstract descent) | `LaiSprang.Setup.prop23` | `LaiSprang.lean` |
| Theorem A for P = t over 𝔽_p (coefficient form) | `LaiSprang.lai_sprang_t` | `LaiSprang.lean` |
| Lai–Sprang Lemma 2.2 (descent from K to 𝔽_p) | `LaiSprang.descend` | `LaiSprang.lean` |
| Theorem A for P = t, any K ⊇ 𝔽_p | `LaiSprang.lai_sprang_K` | `LaiSprang.lean` |
| Theorem A for P = t, stated in `LaurentSeries K` | `LaiSprang.lai_sprang_laurent` | `LaiSprang.lean` |
| Λ satisfies the functional equation (1.2) and is its unique solution | `LaiSprang.lam_functional`, `LaiSprang.lam_unique` | `LaiSprang.lean` |
| Robertson's lemma (t → P(t)) | `LaiSprang.robertson` | `Robertson.lean` |
| **Theorem A** | `LaiSprang.lai_sprang_P` | `Robertson.lean` |
| Theorem B, periodicity on the base window | `LaiSprang.Base3.base_case_periodic` | `Base3.lean` |
| **Theorem B** | `LaiSprang.Base3.base3_prop23_fails` | `Base3.lean` |
| No Lai–Sprang data over a finite field of characteristic 2 | `LaiSprang.no_setup_char_two` | `Classical.lean` |
| Lemma 5.2 (the Littlewood slice `PH = {g₂₃ = g₃₂ = 0}`) | `Littlewood.Classical.slice_iff` | `Classical.lean` |
| Theorem 5.3(1): rational branches, nx, (α, mβ) | `Littlewood.Classical.branch_mem`, `mul_mem`, `scale_mem` | `Classical.lean` |
| Theorem 5.3(2): E_δ meets every rectangle of area 4δ/c; misses one of area 4δ | `Littlewood.Classical.rect_meets`, `rect_misses` | `Classical.lean` |
| Corollary 5.4 (**Theorem D**) | `Littlewood.Classical.littlewood_fails_iff` | `Classical.lean` |
| Theorem 6.4(1): invariance of E_𝒪 under units | `Littlewood.Quadratic.EO_invariant` | `Quadratic.lean` |
| Theorem 6.4(2): return-time bound, arithmetic core | `Littlewood.Quadratic.EO_return` | `Quadratic.lean` |
| Theorem 6.4(4): the character inequality | `Littlewood.Quadratic.character_bound` | `Quadratic.lean` |

`Classical.lean` also keeps an earlier, weaker form of Theorem D: `spacing_card`, `level_sets_fill` and `littlewood_of_sparse`.

Proved in the paper only (see Appendix A):
- Proposition 5.1, a consequence of Dirichlet's unit theorem;
- the precision count of §4.1;
- Proposition 4.1 and Lemma 4.2 (Theorem C);
- Theorems 6.1 and 6.3 and Lemma 6.2 (wall limits);
- the measure-theoretic and limiting parts of Theorem 6.4;
- the certificates of Remark 4.3.

| File | Role |
|---|---|
| `LaiSprang.lean` | Coefficient-window formulation; the descent (Prop. 2.3); Lemma 2.2; the Laurent-series statement; identification of Λ |
| `Robertson.lean` | Λ(P(t)) via `PowerSeries.heval`; base-P decomposition; Theorem A in full |
| `Base3.lean` | Ramanujan sums over primitive 3^r-th roots; Theorem B |
| `Classical.lean` | Littlewood slice; rational branches and the hyperbolic-scale theorem; characteristic-2 remark |
| `Quadratic.lean` | The quadratic fibre E_𝒪 in coordinates (norm form, unit action, character inequality) |

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain (`v4.37.0-rc1`) and Mathlib revision are pinned.

```sh
cd lean
lake exe cache get        # download prebuilt Mathlib
lake build
lake env lean Axioms.lean # print axioms of all main theorems
```

The preprint builds with `pdflatex preprint && bibtex preprint && pdflatex preprint && pdflatex preprint` in `preprint/`.
