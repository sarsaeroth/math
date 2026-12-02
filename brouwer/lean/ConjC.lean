import GraphEqSpec

/-!
# Conjecture C is false: `2K₄ ∨ 2K₄`, `k = 13`

The paper (after Proposition `prop:lew`) notes that the inequality
`ε_k(G) ≤ k + max_{|U| = k} e(G[U])` (Conjecture C, `ε_k = S_k - m`) fails for
`G = 2K₄ ∨ 2K₄` (`n = 16`, `m = 88`) at `k = 13`: `ε₁₃ = 72 > 71`.

* `cG`: the graph `2K₄ ∨ 2K₄` on `Fin 16` (halves `{0,…,7}` and `{8,…,15}`, each split into two
  `K₄`'s on the quarters, and all edges between the halves).
* `card_edges_cG`: `m = 88`.
* `sum13_ge`: `λ₁ + ⋯ + λ₁₃ ≥ 160`, via Ky Fan for the explicit rank-13 projection
  `Q = I - P`, `P` the projection onto `span {𝟙, y₁, y₂}` (`y₁, y₂` the eigenvectors for `8`).
* `maxInduced_cG`: `max_{|U| = 13} e(G[U]) = 58`, where `e(G[U])` (`inducedEdges`) counts pairs
  `a < b` in `U` with `a ~ b`.
* `conjC_false`: `13 + max_{|U|=13} e(G[U]) < λ₁ + ⋯ + λ₁₃ - m`, i.e. `71 < ε₁₃` (`ε₁₃ ≥ 72`).

Kernel `decide` is used only for small finite checks over `Fin 16` (degrees, three integer
vectors and their quadratic forms, a 3-vertex triangle).
-/

open Finset Matrix

namespace Brouwer.ConjC

open Brouwer.Weighted

/-! ### Generic facts on Laplacians -/

section Generic

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma quad_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = (∑ i, ∑ j, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2 := by
  rw [← Matrix.toLinearMap₂'_apply', SimpleGraph.lapMatrix_toLinearMap₂']

lemma trace_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).trace = ∑ i, (G.degree i : ℝ) := by
  unfold SimpleGraph.lapMatrix
  rw [trace_sub]
  simp [SimpleGraph.degMatrix, Matrix.trace, SimpleGraph.adjMatrix_apply]

lemma lapMatrix_symm (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    G.lapMatrix ℝ j i = G.lapMatrix ℝ i j := by
  simpa using (G.isHermitian_lapMatrix ℝ).apply i j

end Generic

/-! ### Induced edge counts -/

section Induced

variable {n : ℕ}

/-- `e(G[U])`: the number of edges of `G` with both ends in `U` (pairs `a < b`). -/
def inducedEdges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset (Fin n)) : ℕ :=
  #((U ×ˢ U).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2))

/-- `max_{|U| = k} e(G[U])`. -/
def maxInduced (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  ((univ : Finset (Finset (Fin n))).filter (fun U => #U = k)).sup (inducedEdges G)

lemma two_mul_inducedEdges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset (Fin n)) :
    (2 * inducedEdges G U : ℤ) = ∑ a ∈ U, ∑ b ∈ U, if G.Adj a b then (1 : ℤ) else 0 := by
  have e : ∀ a b, (if G.Adj a b then (1 : ℤ) else 0) =
      (if a < b ∧ G.Adj a b then 1 else 0) + (if b < a ∧ G.Adj b a then 1 else 0) := by
    intro a b
    by_cases h : G.Adj a b
    · have hne := G.ne_of_adj h
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · rw [if_pos h, if_pos ⟨hlt, h⟩, if_neg (fun h' => absurd h'.1 (not_lt.2 hlt.le))]
        norm_num
      · rw [if_pos h, if_neg (fun h' => absurd h'.1 (not_lt.2 hlt.le)),
          if_pos ⟨hlt, G.adj_symm h⟩]
        norm_num
    · rw [if_neg h, if_neg (fun h' => h h'.2), if_neg (fun h' => h (G.adj_symm h'.2))]
      norm_num
  simp only [e, sum_add_distrib]
  have hcomm : ∑ a ∈ U, ∑ b ∈ U, (if b < a ∧ G.Adj b a then (1 : ℤ) else 0) =
      ∑ a ∈ U, ∑ b ∈ U, (if a < b ∧ G.Adj a b then (1 : ℤ) else 0) := sum_comm
  rw [hcomm, inducedEdges, card_filter, sum_product]
  push_cast
  ring

/-- `∑_{U×U} = ∑_{V×V} - 2 ∑_{W×V} + ∑_{W×W}` for `W = Uᶜ`. -/
lemma sum_UU (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset (Fin n)) :
    let g : Fin n → Fin n → ℤ := fun a b => if G.Adj a b then 1 else 0
    ∑ a ∈ U, ∑ b ∈ U, g a b =
      ∑ a, ∑ b, g a b - 2 * ∑ a ∈ Uᶜ, ∑ b, g a b + ∑ a ∈ Uᶜ, ∑ b ∈ Uᶜ, g a b := by
  intro g
  have hs : ∀ a b, g b a = g a b := fun a b => by
    simp only [g]
    by_cases hh : G.Adj b a
    · rw [if_pos hh, if_pos (G.adj_symm hh)]
    · rw [if_neg hh, if_neg (fun h' => hh (G.adj_symm h'))]
  have h1 : ∑ a, ∑ b, g a b = ∑ a ∈ U, ∑ b, g a b + ∑ a ∈ Uᶜ, ∑ b, g a b :=
    (sum_add_sum_compl U _).symm
  have h2 : ∑ a ∈ U, ∑ b, g a b = ∑ a ∈ U, ∑ b ∈ U, g a b + ∑ a ∈ U, ∑ b ∈ Uᶜ, g a b := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => (sum_add_sum_compl U _).symm
  have h3 : ∑ a ∈ U, ∑ b ∈ Uᶜ, g a b = ∑ b ∈ Uᶜ, ∑ a ∈ U, g b a := by
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => hs b a
  have h4 : ∑ b ∈ Uᶜ, ∑ a, g b a = ∑ b ∈ Uᶜ, ∑ a ∈ U, g b a + ∑ b ∈ Uᶜ, ∑ a ∈ Uᶜ, g b a := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => (sum_add_sum_compl U _).symm
  linarith

end Induced

/-! ### The graph `2K₄ ∨ 2K₄` -/

/-- `2K₄ ∨ 2K₄` on `Fin 16`. -/
def cG : SimpleGraph (Fin 16) where
  Adj i j := i ≠ j ∧ (i.val / 8 ≠ j.val / 8 ∨ i.val / 4 = j.val / 4)
  symm := ⟨fun i j h => ⟨h.1.symm, h.2.imp Ne.symm Eq.symm⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

instance : DecidableRel cG.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (i.val / 8 ≠ j.val / 8 ∨ i.val / 4 = j.val / 4)))

lemma degree_filter_cG : ∀ i : Fin 16, #(univ.filter (fun j => cG.Adj i j)) = 11 := by
  decide

lemma degree_cG (i : Fin 16) : cG.degree i = 11 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  exact degree_filter_cG i

lemma card_edges_cG : #cG.edgeFinset = 88 := by
  have h := cG.sum_degrees_eq_twice_card_edges
  simp only [degree_cG, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

lemma rowsum_cG (a : Fin 16) : ∑ b, (if cG.Adj a b then (1 : ℤ) else 0) = 11 := by
  rw [sum_boole]
  have := degree_filter_cG a
  exact_mod_cast this

/-- The three test vectors `𝟙`, `y₁ = 𝟙_{0..3} - 𝟙_{4..7}`, `y₂ = 𝟙_{8..11} - 𝟙_{12..15}`. -/
def wz : Fin 3 → Fin 16 → ℤ :=
  ![fun _ => 1,
    fun i => if i.val < 4 then 1 else if i.val < 8 then -1 else 0,
    fun i => if i.val < 8 then 0 else if i.val < 12 then 1 else -1]

lemma wz_orth : ∀ r r' : Fin 3, r ≠ r' → ∑ i, wz r i * wz r' i = 0 := by decide

lemma wz_norm : ∑ i, wz 0 i * wz 0 i = 16 ∧ ∑ i, wz 1 i * wz 1 i = 8 ∧
    ∑ i, wz 2 i * wz 2 i = 8 := by decide

lemma wz_quad : (∑ i, ∑ j, if cG.Adj i j then (wz 0 i - wz 0 j) ^ 2 else 0) = 0 ∧
    (∑ i, ∑ j, if cG.Adj i j then (wz 1 i - wz 1 j) ^ 2 else 0) = 128 ∧
    (∑ i, ∑ j, if cG.Adj i j then (wz 2 i - wz 2 j) ^ 2 else 0) = 128 := by decide

/-- The real test vectors. -/
noncomputable def w (r : Fin 3) (i : Fin 16) : ℝ := (wz r i : ℝ)

lemma w_dot (r r' : Fin 3) : w r ⬝ᵥ w r' = ((∑ i, wz r i * wz r' i : ℤ) : ℝ) := by
  simp only [dotProduct, w, Int.cast_sum, Int.cast_mul]

lemma w_quad (r : Fin 3) : w r ⬝ᵥ (cG.lapMatrix ℝ *ᵥ w r) =
    ((∑ i, ∑ j, if cG.Adj i j then (wz r i - wz r j) ^ 2 else 0 : ℤ) : ℝ) / 2 := by
  rw [quad_lapMatrix]
  congr 1
  simp only [w, Int.cast_sum, Int.cast_ite, Int.cast_pow, Int.cast_sub, Int.cast_zero]

lemma w_orth (r r' : Fin 3) (h : r ≠ r') : w r ⬝ᵥ w r' = 0 := by
  rw [w_dot, wz_orth r r' h, Int.cast_zero]

lemma w_pos (r : Fin 3) : w r ⬝ᵥ w r ≠ 0 := by
  rw [w_dot]
  obtain ⟨h0, h1, h2⟩ := wz_norm
  fin_cases r
  · simp [h0]
  · simp [h1]
  · simp [h2]

lemma h13 : 13 ≤ Fintype.card (Fin 16) := by simp

/-- **Ky Fan for an explicit rank-13 projection**: `λ₁ + ⋯ + λ₁₃ ≥ 160` for `2K₄ ∨ 2K₄`. -/
theorem sum13_ge :
    (160 : ℝ) ≤ ∑ i : Fin 13, (cG.isHermitian_lapMatrix ℝ).eigenvalues₀ (Fin.castLE h13 i) := by
  set P := oproj w (univ : Finset (Fin 3)) with hP
  have hPs : Pᵀ = P := oproj_transpose _
  have hPP : P * P = P := oproj_mul_self w_orth w_pos _
  set Q : Matrix (Fin 16) (Fin 16) ℝ := 1 - P with hQ
  have hQs : Qᵀ = Q := by rw [hQ, transpose_sub, transpose_one, hPs]
  have hQQ : Q * Q = Q := by
    rw [hQ]
    simp only [sub_mul, mul_sub, one_mul, mul_one, hPP]
    abel
  have hQt : Q.trace = 13 := by
    rw [hQ, trace_sub, trace_one, hP, oproj_trace w_pos]
    simp only [Fintype.card_fin, card_univ]
    norm_num
  have hKF := trace_mul_le_sum_eigenvalues₀ (cG.isHermitian_lapMatrix ℝ) hQs hQQ 13 h13
    (by rw [hQt]; norm_num)
  have hPL : (P * cG.lapMatrix ℝ).trace = 16 := by
    rw [hP, trace_oproj_mul (lapMatrix_symm cG), Fin.sum_univ_three]
    obtain ⟨q0, q1, q2⟩ := wz_quad
    obtain ⟨n0, n1, n2⟩ := wz_norm
    simp only [w_quad, w_dot, q0, q1, q2, n0, n1, n2]
    norm_num
  have hL : (cG.lapMatrix ℝ).trace = 176 := by
    rw [trace_lapMatrix]
    simp only [degree_cG, sum_const, card_univ, Fintype.card_fin]
    norm_num
  have hQL : (Q * cG.lapMatrix ℝ).trace = 160 := by
    rw [hQ, sub_mul, one_mul, trace_sub, hL, hPL]
    norm_num
  linarith

/-! ### The densest 13-sets -/

lemma triangle_sum : (∑ a ∈ ({0, 1, 2} : Finset (Fin 16)), ∑ b ∈ ({0, 1, 2} : Finset (Fin 16)),
    if cG.Adj a b then (1 : ℤ) else 0) = 6 := by decide

/-- Every 13-set spans at most 58 edges, and the complement of a triangle spans 58. -/
theorem inducedEdges_le (U : Finset (Fin 16)) (hU : #U = 13) : inducedEdges cG U ≤ 58 := by
  have hW : #Uᶜ = 3 := by rw [card_compl, hU]; rfl
  have h := sum_UU cG U
  simp only at h
  have h2 := two_mul_inducedEdges cG U
  have hall : ∑ a, ∑ b, (if cG.Adj a b then (1 : ℤ) else 0) = 176 := by
    simp only [rowsum_cG, sum_const, card_univ, Fintype.card_fin]; rfl
  have hWall : ∑ a ∈ Uᶜ, ∑ b, (if cG.Adj a b then (1 : ℤ) else 0) = 33 := by
    simp only [rowsum_cG, sum_const, hW]; rfl
  have hWW : ∑ a ∈ Uᶜ, ∑ b ∈ Uᶜ, (if cG.Adj a b then (1 : ℤ) else 0) ≤ 6 := by
    have : ∀ a ∈ Uᶜ, ∑ b ∈ Uᶜ, (if cG.Adj a b then (1 : ℤ) else 0) ≤ 2 := by
      intro a ha
      rw [← add_sum_erase _ _ ha, if_neg cG.irrefl, zero_add]
      calc ∑ b ∈ Uᶜ.erase a, (if cG.Adj a b then (1 : ℤ) else 0)
          ≤ ∑ b ∈ Uᶜ.erase a, (1 : ℤ) := sum_le_sum fun b _ => by split_ifs <;> norm_num
        _ = 2 := by rw [sum_const, card_erase_of_mem ha, hW]; rfl
    calc _ ≤ ∑ a ∈ Uᶜ, (2 : ℤ) := sum_le_sum this
      _ = 6 := by rw [sum_const, hW]; rfl
  have : (2 * inducedEdges cG U : ℤ) ≤ 116 := by linarith
  omega

theorem inducedEdges_triangle :
    #(({0, 1, 2} : Finset (Fin 16))ᶜ) = 13 ∧ inducedEdges cG ({0, 1, 2} : Finset (Fin 16))ᶜ = 58 := by
  set U := ({0, 1, 2} : Finset (Fin 16))ᶜ with hUdef
  have hUc : Uᶜ = {0, 1, 2} := by rw [hUdef, compl_compl]
  have hW : #Uᶜ = 3 := by rw [hUc]; rfl
  have hU : #U = 13 := by rw [hUdef, card_compl]; rfl
  refine ⟨hU, ?_⟩
  have h := sum_UU cG U
  simp only at h
  have h2 := two_mul_inducedEdges cG U
  have hall : ∑ a, ∑ b, (if cG.Adj a b then (1 : ℤ) else 0) = 176 := by
    simp only [rowsum_cG, sum_const, card_univ, Fintype.card_fin]; rfl
  have hWall : ∑ a ∈ Uᶜ, ∑ b, (if cG.Adj a b then (1 : ℤ) else 0) = 33 := by
    simp only [rowsum_cG, sum_const, hW]; rfl
  have hWW : ∑ a ∈ Uᶜ, ∑ b ∈ Uᶜ, (if cG.Adj a b then (1 : ℤ) else 0) = 6 := by
    rw [hUc]; exact triangle_sum
  have : (2 * inducedEdges cG U : ℤ) = 116 := by linarith
  omega

/-- `max_{|U| = 13} e(G[U]) = 58` for `G = 2K₄ ∨ 2K₄`. -/
theorem maxInduced_cG : maxInduced cG 13 = 58 := by
  apply le_antisymm
  · refine Finset.sup_le fun U hU => ?_
    exact inducedEdges_le U (mem_filter.1 hU).2
  · obtain ⟨hU, he⟩ := inducedEdges_triangle
    rw [← he]
    exact Finset.le_sup (f := inducedEdges cG) (mem_filter.2 ⟨mem_univ _, hU⟩)

/-- **Conjecture C is false**: for `G = 2K₄ ∨ 2K₄` and `k = 13`,
`k + max_{|U| = k} e(G[U]) = 71 < 72 ≤ ε₁₃(G) = λ₁ + ⋯ + λ₁₃ - m`. -/
theorem conjC_false :
    (13 : ℝ) + maxInduced cG 13 <
      ∑ i : Fin 13, (cG.isHermitian_lapMatrix ℝ).eigenvalues₀ (Fin.castLE h13 i) -
        #cG.edgeFinset := by
  rw [maxInduced_cG, card_edges_cG]
  have := sum13_ge
  push_cast
  linarith

end Brouwer.ConjC
