# Brouwer's Laplacian conjecture via an M-matrix Riccati equation, its equality cases, and sums of Laplacian eigenvalues of simplicial complexes

Preprint, LaTeX source, and Lean 4 formalization.

| Path | Contents |
|---|---|
| `preprint.pdf` | Preprint |
| `preprint/` | LaTeX source (main file `preprint.tex`, section files, bibliography `refs.bib`) |
| `lean/` | Lean 4 + Mathlib formalization (Lake project, library `BrouwerLean`; all `.lean` files flat in `lean/`) |
| `scripts/` | Certificate generators for the kernel-checked enumerations, and the numerical checks (see `scripts/README.md`) |

## Results

Graphs (S_k is the sum of the k largest Laplacian eigenvalues, m the number of edges, ε_k = S_k − m):

- **Theorem 2.1** (split-graph inequality, weighted). For A ∈ [0,1]^{N×M}, the weighted split-graph Laplacian L satisfies `Σ_i (λ_i(L) − N)₊ ≤ ΣA`. Proved by a nonsymmetric algebraic Riccati equation of M-matrix type, solved by monotone iteration; no homotopy. With Kothari–Tudose this gives self-contained proofs of **Brouwer's conjecture** and of the **Grone–Merris theorem**, both for edge weights in [0,1] (Corollaries 2.2, 2.3).
- **Theorem 6.1.** For arbitrary nonnegative weights, `S_k ≤ W + (sum of the C(k+1,2) largest weights)`; sharp.
- **Theorem 6.3, Corollary 6.4** (equality). A quantitative deficit bound for Kothari–Tudose's Lemma 5.6; `S_k = W + C(k+1,2)` for weights in [0,1] iff W is the adjacency matrix of a threshold graph with clique number k+1 (fractional weights never attain equality), with the spectral gap λ_k ≥ k+1 > k ≥ λ_{k+1}. **Proposition 6.5**: equality in Theorem 2.1 iff A is 0/1 with nested rows.
- **Proposition 7.1.** Lew's Conjecture 7.1 (ε_k ≤ ex(k+1;H) for H-free graphs) is false whenever δ(H) ≥ 2 and k ≥ |V(H)| − 1; smallest instance P₄, H = K₃, k = 2. The refinement ε_k ≤ k + max_{|U|=k} e(G[U]) also fails (2K₄ ∨ 2K₄, k = 13). **Theorem 7.4**: blow-ups of Paley graphs give ε_k − k − ν_k ≥ 0.148·k^{4/3} for infinitely many k; for regular graphs k^{4/3} is the right order.

Simplicial complexes (X pure (k−1)-dimensional with f facets, L = ∂∂ᵀ, S_t the sum of its t largest eigenvalues):

- **Theorem 8.2** (Abebe's conjecture). `S_t ≤ (k−1)f + C(t+k−1, k)` for all k ≥ 3 and all t, via **Theorem 8.1**, `S_t ≤ f + C(t,2) + √(k(k−1)tf)`.
- **Conjecture 8.3** (sharp form). `S_t ≤ (k−1)f + g_k(t)`, with g_k the Kruskal–Katona cascade function. **Theorem 8.5**: g_k(t) is exactly the largest number of k-sets whose boundary vectors have rank ≤ t (new elementary proof: combinatorial shifting never increases this rank, Lemma 10.2). **Theorem 8.4**: Conjecture 8.3 holds for shifted complexes, for pseudomanifolds (every triangulated manifold), for t ≤ k and more generally t ≤ T(k) (Table 1), for t ≥ rank L, for cones and for face-disjoint unions.
- **Theorem 12.1** (complement duality) `S_t(X) = kf − uN + S_u(Xᶜ)`; hence Conjecture 8.3 implies Lew's simplicial conjecture (Corollary 12.3), which holds for shifted complexes, for sparse 2- and 3-dimensional complexes, and for orientable pseudomanifolds at t ≤ 4 (Theorem 12.5).
- **Theorem 13.2** (approximate Conjecture 8.3). `S_t − (k−1)f ≤ g_k(kt) − kt`, the conjectured order up to a factor depending only on k.

## Formalized results

All results below depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide` and no new axiom. `lean/Axioms.lean` prints the axioms of every theorem listed. File paths are relative to `lean/`.

| Paper statement | Lean name | File |
|---|---|---|
| Theorem 2.1 (trace form) | `Brouwer.Split.theoremA` | `Unconditional.lean` |
| Corollary 2.2; Grone–Merris theorem | `Brouwer.Weighted.weighted_gmb'`, `Brouwer.Weighted.groneMerris` | `WeightedGMB.lean` |
| Corollary 2.3; Brouwer's conjecture | `Brouwer.Weighted.weighted_brouwer`, `Brouwer.brouwer` | `WeightedBrouwer.lean`, `Unconditional.lean` |
| Theorem 6.1 and its equality case | `Brouwer.Weighted.weighted_brouwer_any_topSum`, `weighted_brouwer_any_eq_clique` | `Equality.lean`, `GraphEqExtra.lean` |
| Lemma 6.2 (chains = threshold graphs with ω = k+1; spectrum; spectral projection) | `Brouwer.Weighted.isChain_iff_threshold`, `threshold_spectrum`, `chain_proj_eq_spec` | `GraphEqThreshold.lean`, `GraphEqSpec.lean`, `GraphEqExtra.lean` |
| Theorem 6.3 (deficit) | `Brouwer.Weighted.deficit_ge` | `Equality.lean` |
| Corollary 6.4 | `Brouwer.Weighted.weighted_brouwer_eq_iff_threshold` | `GraphEqSpec.lean` |
| Proposition 6.5 | `Brouwer.Split.eqmain_eig` | `GraphEqSplit.lean` |
| Proposition 7.1 | `Brouwer.LewH.not_lewConj`, `Brouwer.LewH.lew_P4` | `LewH.lean` |
| 2K₄ ∨ 2K₄ counterexample | `Brouwer.ConjC.conjC_false` | `ConjC.lean` |
| Lemma 7.2, Theorem 7.3 | `Brouwer.Paley.lemma_reg`, `Brouwer.Paley.blowup_bound_eig` | `PaleyUpper.lean`, `Paley.lean` |
| Theorem 7.4; regular-graph upper bound | `Brouwer.Paley.paley_multiplicity`, `infinite_k43`, `prop44` | `PaleyUpper.lean`, `Paley.lean` |
| Theorem 8.1 | `Simplicial.degree_split_bound` | `Abebe.lean` |
| **Theorem 8.2** (Abebe's conjecture) | `Simplicial.abebe` | `Abebe.lean` |
| g_k and KK_k = g_k − id; Lemma 11.1 | `Simplicial.Cascade.KK_eq`, `Simplicial.Cascade.KK_low` | `Cascade.lean` |
| Lemmas 10.1, 10.2; Theorem 8.5 | `Simplicial.shiftrank_card`, `Simplicial.ShiftRank.shiftRank_mono`, `Simplicial.rank_bound_general`, `Simplicial.rankBound_sharp` | `RankForm.lean`, `ShiftRank.lean`, `RankSharp.lean` |
| Theorem 8.4(a) shifted | `Simplicial.duvalReiner_le`, `Simplicial.conjB_shifted_g` | `DuvalReiner.lean`, `RankForm.lean` |
| Theorem 8.4(b) t ≤ k | `Simplicial.B_le_k` | `ConjB.lean` |
| Theorem 8.4(c) | `Simplicial.B_of_card_le`, `B_cone`, `B_union`, `B_of_rank_le_uncond` | `ConjB.lean`, `ShiftRank.lean` |
| Theorem 8.4(d) and Table 1 | `Simplicial.B_table_analytic`, `Simplicial.enumB_3_4` … `enumB_7_10`, `Simplicial.B_table_full` | `ConjBTable.lean`, `CertBridge.lean` |
| Theorem 8.4(e) sparse, pseudomanifolds | `Simplicial.B_sparse`, `Simplicial.B_pseudomanifold` | `ConjB.lean` |
| Theorem 12.1 | `Simplicial.complement_duality` | `Duality.lean` |
| Lemma 12.2; Corollary 12.3 | `Simplicial.ell_eq`, `Simplicial.ell_le`; `Simplicial.lew_of_conjB` | `Lew.lean`, `LewExtra.lean` |
| Corollary 12.4 | `Simplicial.lew_shifted` | `LewShifted.lean` |
| Theorem 12.5 | `Simplicial.lew_dim2_full`, `lew_dim3_full`, `lew_oriented_le4`, `lew_oriented_k_le8` | `CertBridge.lean`, `Lew.lean` |
| Lemma 13.1; Theorem 13.2 | `Simplicial.lew_degree_sum`; `Simplicial.approxB_KK`, `Simplicial.approxB_asymptotic` | `ApproxB.lean`, `ApproxAsymp.lean` |

The computer-assisted cases (Theorem 8.4(d), the small cases of Theorem 12.5(i)) are checked by the Lean kernel (`decide +kernel`) from certificate data in the `Cert*.lean` modules: Ky Fan dual certificates for each listed isomorphism class, and extension witnesses proving the list complete. One case, Conjecture 8.3 at (k,t) = (5,8) (about 66,000 parent classes, the most expensive), is still being kernel-checked: `B_table_full` takes it as the explicit hypothesis `EnumerationB 5 8`. Every other entry of Table 1 and every other computer-assisted statement is kernel-checked.

Proved in the paper only:
- the exact value ε₁₃(2K₄ ∨ 2K₄) = 72 (Lean proves ε₁₃ ≥ 72, which is what the disproof needs);
- the equality S_t = Σ_v min(d_v, t) for shifted complexes (Lean proves ≤, which is what the proofs use);
- the forbidden-subgraph characterization of threshold graphs (Lean uses the constructive definition).

| File | Role |
|---|---|
| `ProjectionBound.lean`, `Main.lean`, `GMB.lean` | Kothari–Tudose reduction: Brouwer from the split trace inequality |
| `Riccati.lean`, `SplitCase1.lean`, `SplitCase2.lean`, `Unconditional.lean` | Theorem 2.1 via the Riccati equation; Brouwer's conjecture |
| `WeightedGMB.lean`, `WeightedBrouwer.lean` | Corollaries 2.2, 2.3 |
| `Equality.lean`, `GraphEq*.lean` | §6: arbitrary weights, threshold chains, equality cases |
| `LewH.lean`, `ConjC.lean`, `Paley.lean`, `PaleyUpper.lean` | §7: H-free graphs, the 2K₄ ∨ 2K₄ example, Paley blow-ups |
| `Abebe.lean` | Boundary vectors, simplicial Laplacian, Theorem 8.1, Abebe's conjecture |
| `Cascade.lean`, `RankForm.lean`, `RankShift.lean`, `ShiftRank.lean`, `RankSharp.lean` | g_k, Kruskal–Katona, the rank theorem via combinatorial shifting |
| `Shifted.lean`, `DuvalReiner.lean`, `LewShifted.lean` | Shifted complexes |
| `ConjB.lean`, `ConjBTable.lean` | Conjecture 8.3: cases (b), (c), (e), and the analytic part of Table 1 |
| `Duality.lean`, `Lew.lean`, `LewExtra.lean` | Complement duality, Lew's conjecture |
| `ApproxB.lean`, `ApproxAsymp.lean` | Approximate Conjecture 8.3 |
| `Cert*.lean` | Certificate checker, its soundness and completeness proofs, data, and the bridge `CertBridge.lean` |

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain (`v4.37.0-rc1`) and Mathlib revision are pinned.

```sh
cd lean
lake exe cache get        # download prebuilt Mathlib
lake build                # the Cert* data modules take several hours of kernel time and up to ~4 GB each
lake env lean Axioms.lean # print axioms of all main theorems
```

The preprint builds with `pdflatex preprint && bibtex preprint && pdflatex preprint && pdflatex preprint` in `preprint/`.
