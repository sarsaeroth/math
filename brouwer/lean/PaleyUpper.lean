import Paley
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.Real.Irrational

/-!
# Regular graphs: the exact identity, the `k^{4/3}` upper bound, the Paley spectrum

Continuation of `Paley.lean` (`brower/directions/11_second_pass.md` §4).

* `lemma_reg` (Lemma 4.1 / `lem:reg`): for a `D`-regular graph and `k + j = n`,
  `ε_k - ν_k = θ₁ + ⋯ + θ_j - ν_j` (`θ` = adjacency eigenvalues, `eigenvalues₀`).
* `exists_dense` (averaging bound): for every `t ≤ n` there is a `t`-set `U` with
  `(n-1) · 2e(U) ≥ D t (t-1)`; hence `nu_ge`: `2 (n-1) ν_t ≥ D t (t-1)`.
* `prop44` (Proposition 4.4): every regular graph on `n ≥ 8` vertices satisfies
  `ε_k - ν_k ≤ 4k + (4k)^{4/3}` for every `k ≤ n`.
* `paley_topSum_eq`: the `(q+1)/2` largest adjacency eigenvalues of `P(q)` sum to exactly
  `(q-1)(√q+1)/4`.
* `paley_multiplicity`: `(q-1)/2` has multiplicity `1`, `(-1 ± √q)/2` each multiplicity
  `(q-1)/2`.
-/

open Finset Matrix

namespace Brouwer.Paley

/-! ### Spectral helpers -/

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma exists_eigvec {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (m : ι) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ A *ᵥ v = hA.eigenvalues m • v := by
  obtain ⟨hUU, -, hAU⟩ := spectral_real hA
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  refine ⟨fun a => U a m, ?_, ?_⟩
  · intro h
    have h1 := congrFun (congrFun hUU m) m
    rw [Matrix.mul_apply, one_apply_eq] at h1
    simp only [transpose_apply] at h1
    have h0 : ∀ a, U a m = 0 := fun a => congrFun h a
    simp [h0] at h1
  · have hLU : A * U = U * diagonal hA.eigenvalues := by
      conv_lhs => rw [hAU]
      rw [Matrix.mul_assoc, hUU, Matrix.mul_one]
    ext a
    have h1 := congrFun (congrFun hLU a) m
    rw [mul_diagonal, Matrix.mul_apply] at h1
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [h1]; ring

lemma exists_eigvec₀ {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : Fin (Fintype.card ι)) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ A *ᵥ v = hA.eigenvalues₀ i • v := by
  rw [← Simplicial.eigenvalues_equiv hA i]
  exact exists_eigvec hA _

lemma sum_ev0 {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : ∑ i, hA.eigenvalues₀ i = A.trace := by
  calc ∑ i, hA.eigenvalues₀ i
      = ∑ i, hA.eigenvalues ((Fintype.equivOfCardEq (Fintype.card_fin _)) i) :=
        sum_congr rfl fun i _ => (Simplicial.eigenvalues_equiv hA i).symm
    _ = ∑ m, hA.eigenvalues m := Equiv.sum_comp _ _
    _ = A.trace := by rw [hA.trace_eq_sum_eigenvalues]; simp

lemma sum_ev0_sq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∑ i, hA.eigenvalues₀ i ^ 2 = (A * A).trace := by
  obtain ⟨hUU, -, hAU⟩ := spectral_real hA
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  have h : A * A = U * (diagonal hA.eigenvalues * diagonal hA.eigenvalues) * Uᵀ := by
    conv_lhs => rw [hAU]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hUU, Matrix.one_mul]
  rw [h, trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, diagonal_mul_diagonal,
    trace_diagonal]
  calc ∑ i, hA.eigenvalues₀ i ^ 2
      = ∑ i, hA.eigenvalues ((Fintype.equivOfCardEq (Fintype.card_fin _)) i) ^ 2 :=
        sum_congr rfl fun i _ => by rw [Simplicial.eigenvalues_equiv]
    _ = ∑ m, hA.eigenvalues m ^ 2 := Equiv.sum_comp _ (fun m => hA.eigenvalues m ^ 2)
    _ = _ := sum_congr rfl fun m _ => sq _

/-- The top-`k` spectral projection. -/
lemma exists_proj_topSum {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ℕ)
    (hk : k ≤ Fintype.card ι) :
    ∃ P : Matrix ι ι ℝ, Pᵀ = P ∧ P * P = P ∧ P.trace = k ∧
      (P * A).trace = ∑ i : Fin k, hA.eigenvalues₀ (Fin.castLE hk i) := by
  obtain ⟨hUU, -, hAU⟩ := spectral_real hA
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  set ev := hA.eigenvalues
  set e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let f : Fin k ↪ ι := ⟨fun i => e (Fin.castLE hk i),
    fun a b hab => Fin.castLE_injective hk (e.injective hab)⟩
  set T := univ.map f
  obtain ⟨hPs, hPi, hPt⟩ := proj_of_orthogonal hUU T
  set dd : ι → ℝ := fun i => if i ∈ T then (1 : ℝ) else 0 with hdd
  set P := U * diagonal dd * Uᵀ with hP
  refine ⟨P, hPs, hPi, by rw [hPt, card_map, card_univ, Fintype.card_fin], ?_⟩
  have htrPA : (P * A).trace = ∑ i ∈ T, ev i := by
    conv_lhs => rw [hP, hAU]
    have : U * diagonal dd * Uᵀ * (U * diagonal ev * Uᵀ) =
        U * (diagonal dd * diagonal ev) * Uᵀ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ U, hUU, Matrix.one_mul]
    rw [this, trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, diagonal_mul_diagonal,
      trace_diagonal]
    simp only [hdd, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  rw [htrPA, sum_map]
  exact sum_congr rfl fun i _ => Simplicial.eigenvalues_equiv hA _

lemma sum_fin_split {n u : ℕ} (hu : u ≤ n) (f : Fin n → ℝ) :
    ∑ j, f j = ∑ i : Fin u, f (Fin.castLE hu i) + ∑ j : Fin n, if (j : ℕ) < u then 0 else f j := by
  rw [Simplicial.sum_castLE_eq hu f, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> ring

/-- The sum over the indices `≥ u` of a constant. -/
lemma sum_tail_const {n u : ℕ} (hu : u ≤ n) (c : ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < u then 0 else c) = ((n : ℝ) - u) * c := by
  have h := sum_fin_split hu (fun _ => c)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

end Spectral

/-! ### Regular graphs -/

section Regular

variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

lemma adj_nonneg (u v : W) : 0 ≤ G.adjMatrix ℝ u v := by
  rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num

lemma abs_adj_eig_le {D : ℕ} (hG : G.IsRegularOfDegree D) {μ : ℝ} {v : W → ℝ} (hv0 : v ≠ 0)
    (hv : G.adjMatrix ℝ *ᵥ v = μ • v) : |μ| ≤ D := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hv0
  obtain ⟨a, -, ha⟩ := exists_max_image univ (fun x => |v x|) ⟨b, mem_univ b⟩
  have hva : 0 < |v a| := lt_of_lt_of_le (abs_pos.2 hb) (ha b (mem_univ _))
  have h := congrFun hv a
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  have h1 : |μ * v a| ≤ ∑ c, G.adjMatrix ℝ a c * |v a| := by
    rw [← h]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
    rw [abs_mul, abs_of_nonneg (adj_nonneg G a c)]
    exact mul_le_mul_of_nonneg_left (ha c (mem_univ _)) (adj_nonneg G a c)
  rw [← sum_mul, rowsum G hG a, abs_mul] at h1
  exact le_of_mul_le_mul_right h1 hva

lemma adj_ev0_ge {D : ℕ} (hG : G.IsRegularOfDegree D) (i : Fin (Fintype.card W)) :
    -(D : ℝ) ≤ (G.isHermitian_adjMatrix ℝ).eigenvalues₀ i := by
  obtain ⟨v, hv0, hv⟩ := exists_eigvec₀ (G.isHermitian_adjMatrix ℝ) i
  have := abs_adj_eig_le G hG hv0 hv
  exact (abs_le.1 this).1

lemma trace_adj_sq {D : ℕ} (hG : G.IsRegularOfDegree D) :
    (G.adjMatrix ℝ * G.adjMatrix ℝ).trace = Fintype.card W * D := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have h : ∀ a b, G.adjMatrix ℝ a b * G.adjMatrix ℝ b a = G.adjMatrix ℝ a b := by
    intro a b
    rw [adj_entry_symm G b a, SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  simp only [h, rowsum G hG, sum_const, card_univ, nsmul_eq_mul]

lemma eIn_compl_eq {D : ℕ} (hG : G.IsRegularOfDegree D) (U : Finset W) :
    (eIn G U : ℝ) = #G.edgeFinset - (#Uᶜ : ℝ) * D + eIn G Uᶜ := by
  have h2 := two_mul_eIn G U
  have h2c := two_mul_eIn G Uᶜ
  have hm := two_mul_card_edges G hG
  have hrow : ∀ u (X : Finset W), ∑ v ∈ X, G.adjMatrix ℝ u v =
      D - ∑ v ∈ Xᶜ, G.adjMatrix ℝ u v := by
    intro u X; rw [← rowsum G hG u, ← sum_add_sum_compl X]; ring
  have hA : ∑ u ∈ U, ∑ v ∈ U, G.adjMatrix ℝ u v
      = #U * D - ∑ v ∈ Uᶜ, ∑ u ∈ U, G.adjMatrix ℝ v u := by
    rw [sum_congr rfl fun u _ => hrow u U, sum_sub_distrib, sum_const, nsmul_eq_mul]
    congr 1
    exact sum_comm.trans (sum_congr rfl fun v _ => sum_congr rfl fun u _ => adj_entry_symm G u v)
  have hB : ∑ v ∈ Uᶜ, ∑ u ∈ U, G.adjMatrix ℝ v u
      = #Uᶜ * D - ∑ v ∈ Uᶜ, ∑ u ∈ Uᶜ, G.adjMatrix ℝ v u := by
    rw [sum_congr rfl fun v _ => hrow v U, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hc : (#U : ℝ) + #Uᶜ = Fintype.card W := by
    exact_mod_cast card_add_card_compl U
  rw [← hc] at hm
  nlinarith

/-- `ν_k = m - jD + ν_j` for `D`-regular graphs and `k + j = n`. -/
lemma nu_compl_eq {D : ℕ} (hG : G.IsRegularOfDegree D) {k j : ℕ}
    (hkj : k + j = Fintype.card W) :
    (nu G k : ℝ) = #G.edgeFinset - (j : ℝ) * D + nu G j := by
  apply le_antisymm
  · obtain ⟨U, hU, hUeq⟩ := exists_mem_eq_sup ((univ : Finset W).powersetCard k)
      (powersetCard_nonempty.2 (by rw [card_univ]; omega)) (eIn G)
    rw [mem_powersetCard] at hU
    have hUc : #Uᶜ = j := by rw [card_compl]; omega
    have hle : eIn G Uᶜ ≤ nu G j :=
      le_sup (f := eIn G) (mem_powersetCard.2 ⟨subset_univ _, hUc⟩)
    have hle' : (eIn G Uᶜ : ℝ) ≤ nu G j := by exact_mod_cast hle
    have hnu : nu G k = eIn G U := hUeq
    rw [hnu, eIn_compl_eq G hG U, hUc]
    linarith
  · obtain ⟨V', hV, hVeq⟩ := exists_mem_eq_sup ((univ : Finset W).powersetCard j)
      (powersetCard_nonempty.2 (by rw [card_univ]; omega)) (eIn G)
    rw [mem_powersetCard] at hV
    have hVc : #V'ᶜ = k := by rw [card_compl]; omega
    have hle : eIn G V'ᶜ ≤ nu G k :=
      le_sup (f := eIn G) (mem_powersetCard.2 ⟨subset_univ _, hVc⟩)
    have hle' : (eIn G V'ᶜ : ℝ) ≤ nu G k := by exact_mod_cast hle
    have hnu : nu G j = eIn G V' := hVeq
    have h := eIn_compl_eq G hG V'ᶜ
    rw [compl_compl, hV.2] at h
    rw [hnu]
    linarith

lemma lap_eq {D : ℕ} (hG : G.IsRegularOfDegree D) :
    G.lapMatrix ℝ = (D : ℝ) • (1 : Matrix W W ℝ) - G.adjMatrix ℝ := by
  ext p p'
  rw [SimpleGraph.lapMatrix, Matrix.sub_apply, Matrix.sub_apply, SimpleGraph.degMatrix,
    diagonal_apply]
  by_cases h : p = p'
  · subst h; simp [hG p]
  · simp [h]

/-- `S_k(L) = k D + θ₁ + ⋯ + θ_j` for `D`-regular graphs and `k + j = n`. -/
lemma topLap_eq {D : ℕ} (hG : G.IsRegularOfDegree D) {k j : ℕ} (hk : k ≤ Fintype.card W)
    (hj : j ≤ Fintype.card W) (hkj : k + j = Fintype.card W) :
    topLap G k hk = k * D +
      ∑ i : Fin j, (G.isHermitian_adjMatrix ℝ).eigenvalues₀ (Fin.castLE hj i) := by
  have hL' := lap_eq G hG
  have hkj' : (k : ℝ) + j = Fintype.card W := by exact_mod_cast hkj
  apply le_antisymm
  · obtain ⟨P, hPs, hPi, hPt, hPL⟩ := exists_proj_topSum (G.isHermitian_lapMatrix ℝ) k hk
    obtain ⟨hKs, hKi⟩ := Simplicial.one_sub_proj hPs hPi
    have hKt : (1 - P).trace = j := by rw [trace_sub, trace_one, hPt]; linarith
    have hKF := trace_le_topSum (G.isHermitian_adjMatrix ℝ) hKs hKi j hj hKt
    unfold topLap
    rw [← hPL]
    have h : (P * G.lapMatrix ℝ).trace = D * k + ((1 - P) * G.adjMatrix ℝ).trace := by
      rw [hL', Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, hPt,
        Matrix.sub_mul, Matrix.one_mul, trace_sub, SimpleGraph.trace_adjMatrix, smul_eq_mul]
      ring
    rw [h]; linarith
  · obtain ⟨R, hRs, hRi, hRt, hRA⟩ := exists_proj_topSum (G.isHermitian_adjMatrix ℝ) j hj
    obtain ⟨hKs, hKi⟩ := Simplicial.one_sub_proj hRs hRi
    have hKt : (1 - R).trace = k := by rw [trace_sub, trace_one, hRt]; linarith
    have hKF := trace_le_topSum (G.isHermitian_lapMatrix ℝ) hKs hKi k hk hKt
    have h : ((1 - R) * G.lapMatrix ℝ).trace = D * k + (R * G.adjMatrix ℝ).trace := by
      rw [hL', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
        trace_sub, trace_sub, trace_sub, trace_smul, trace_smul, trace_one,
        SimpleGraph.trace_adjMatrix, hRt]
      simp only [smul_eq_mul]
      rw [← hkj']; ring
    rw [h, hRA] at hKF
    unfold topLap
    linarith

/-- **Lemma 4.1 (`lem:reg`).** For a `D`-regular graph and `k + j = n`:
`ε_k - ν_k = θ₁ + ⋯ + θ_j - ν_j`. -/
theorem lemma_reg {D : ℕ} (hG : G.IsRegularOfDegree D) {k j : ℕ} (hk : k ≤ Fintype.card W)
    (hj : j ≤ Fintype.card W) (hkj : k + j = Fintype.card W) :
    eps G k hk - nu G k =
      ∑ i : Fin j, (G.isHermitian_adjMatrix ℝ).eigenvalues₀ (Fin.castLE hj i) - nu G j := by
  have h1 := topLap_eq G hG hk hj hkj
  have h2 := nu_compl_eq G hG hkj
  have hm := two_mul_card_edges G hG
  have hkj' : (k : ℝ) + j = Fintype.card W := by exact_mod_cast hkj
  rw [← hkj'] at hm
  unfold eps
  rw [h1, h2]
  linear_combination (-1 : ℝ) * hm

/-- Ordered adjacent pairs inside `U` (`= 2 e(U)`). -/
noncomputable def pairs (U : Finset W) : ℝ := ∑ u ∈ U, ∑ v ∈ U, G.adjMatrix ℝ u v

lemma pairs_erase (U : Finset W) {w : W} (hw : w ∈ U) :
    pairs G (U.erase w) = pairs G U - 2 * ∑ v ∈ U, G.adjMatrix ℝ w v := by
  unfold pairs
  have hin : ∀ u, ∑ v ∈ U.erase w, G.adjMatrix ℝ u v =
      ∑ v ∈ U, G.adjMatrix ℝ u v - G.adjMatrix ℝ u w := fun u => sum_erase_eq_sub hw
  simp only [hin]
  rw [sum_erase_eq_sub hw, sum_sub_distrib]
  have hs : ∑ u ∈ U, G.adjMatrix ℝ u w = ∑ v ∈ U, G.adjMatrix ℝ w v :=
    sum_congr rfl fun u _ => adj_entry_symm G u w
  have hd : G.adjMatrix ℝ w w = 0 := by simp [SimpleGraph.adjMatrix_apply]
  rw [hs, hd]; ring

lemma pairs_nonneg (U : Finset W) : 0 ≤ pairs G U :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => adj_nonneg G _ _

/-- **Averaging bound.** For every `t ≤ n` some `t`-set `U` has `D t (t-1) ≤ (n-1) · 2e(U)`
(deleting a vertex of minimum degree, repeatedly). -/
lemma exists_dense {D : ℕ} (hG : G.IsRegularOfDegree D) :
    ∀ i t : ℕ, t + i = Fintype.card W → ∃ U : Finset W, #U = t ∧
      (D : ℝ) * t * (t - 1) ≤ ((Fintype.card W : ℝ) - 1) * pairs G U := by
  intro i
  induction i with
  | zero =>
    intro t ht
    refine ⟨univ, by rw [card_univ]; omega, ?_⟩
    have hp : pairs G univ = Fintype.card W * D := by
      unfold pairs; simp only [rowsum G hG, sum_const, card_univ, nsmul_eq_mul]
    rw [hp, show (t : ℝ) = Fintype.card W by exact_mod_cast (by omega : t = Fintype.card W)]
    nlinarith
  | succ i ih =>
    intro t ht
    obtain ⟨U, hU, hUd⟩ := ih (t + 1) (by omega)
    rcases Nat.eq_zero_or_pos t with h0 | htpos
    · subst h0
      refine ⟨∅, rfl, ?_⟩
      have : pairs G ∅ = 0 := by simp [pairs]
      rw [this]; simp
    · have hUne : U.Nonempty := card_pos.1 (by omega)
      obtain ⟨w, hwU, hwmin⟩ := exists_min_image U (fun x => ∑ v ∈ U, G.adjMatrix ℝ x v) hUne
      refine ⟨U.erase w, by rw [card_erase_of_mem hwU, hU]; omega, ?_⟩
      rw [pairs_erase G U hwU]
      set r := ∑ v ∈ U, G.adjMatrix ℝ w v
      have hr : (#U : ℝ) * r ≤ pairs G U := by
        have := card_nsmul_le_sum U (fun x => ∑ v ∈ U, G.adjMatrix ℝ x v) r
          (fun x hx => hwmin x hx)
        rw [nsmul_eq_mul] at this
        exact this
      rw [hU] at hr
      push_cast at hr hUd
      have hT : (1 : ℝ) ≤ t := by exact_mod_cast htpos
      have hN : (1 : ℝ) ≤ (Fintype.card W : ℝ) - 1 := by
        have : t + 1 ≤ Fintype.card W := by omega
        have : ((t + 1 : ℕ) : ℝ) ≤ Fintype.card W := by exact_mod_cast this
        push_cast at this; linarith
      have hP0 := pairs_nonneg G U
      have h1 := mul_le_mul_of_nonneg_left hr (by linarith : (0 : ℝ) ≤ (Fintype.card W : ℝ) - 1)
      have h2 := mul_le_mul_of_nonneg_left hUd (by linarith : (0 : ℝ) ≤ (t : ℝ) - 1)
      have key : ((t : ℝ) + 1) * ((D : ℝ) * t * (t - 1)) ≤
          ((t : ℝ) + 1) * (((Fintype.card W : ℝ) - 1) * (pairs G U - 2 * r)) := by
        nlinarith
      exact le_of_mul_le_mul_left key (by linarith)

lemma nu_ge {D : ℕ} (hG : G.IsRegularOfDegree D) (hn1 : 1 ≤ Fintype.card W) {t : ℕ}
    (ht : t ≤ Fintype.card W) :
    (D : ℝ) * t * (t - 1) ≤ ((Fintype.card W : ℝ) - 1) * (2 * nu G t) := by
  obtain ⟨U, hU, hUd⟩ := exists_dense G hG (Fintype.card W - t) t (by omega)
  have hle : eIn G U ≤ nu G t := le_sup (f := eIn G) (mem_powersetCard.2 ⟨subset_univ _, hU⟩)
  have hle' : (eIn G U : ℝ) ≤ nu G t := by exact_mod_cast hle
  have h2 := two_mul_eIn G U
  have hp : pairs G U = 2 * (eIn G U : ℝ) := by rw [h2]; rfl
  have hN : (0 : ℝ) ≤ (Fintype.card W : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Fintype.card W := by exact_mod_cast hn1
    linarith
  rw [hp] at hUd
  nlinarith

lemma rpow43_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ ((4 : ℝ) / 3)) ^ 3 = x ^ 4 := by
  rw [← Real.rpow_natCast (x ^ ((4 : ℝ) / 3)) 3, ← Real.rpow_mul hx,
    show (4 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **Proposition 4.4.** Every regular graph on `n ≥ 8` vertices satisfies
`ε_k - ν_k ≤ 4k + (4k)^{4/3}` for every `k ≤ n`. -/
theorem prop44 {D : ℕ} (hG : G.IsRegularOfDegree D) (hn : 8 ≤ Fintype.card W) (k : ℕ)
    (hk : k ≤ Fintype.card W) :
    eps G k hk - nu G k ≤ 4 * k + (4 * k : ℝ) ^ ((4 : ℝ) / 3) := by
  set n := Fintype.card W with hndef
  set j := n - k with hjdef
  have hj : j ≤ n := Nat.sub_le n k
  have hkj : k + j = n := by omega
  rw [lemma_reg G hG hk hj hkj]
  set hA := G.isHermitian_adjMatrix ℝ
  set T := ∑ i : Fin j, hA.eigenvalues₀ (Fin.castLE hj i) with hT
  set ν := (nu G j : ℝ)
  have hN : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hkj' : (k : ℝ) + j = n := by exact_mod_cast hkj
  have hD : (D : ℝ) ≤ n - 1 := by
    have hne : Nonempty W := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨w⟩ := hne
    have h := G.degree_lt_card_verts w
    rw [hG w] at h
    have : ((D + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h
    push_cast at this; linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hsum : ∑ i, hA.eigenvalues₀ i = 0 := by rw [sum_ev0, SimpleGraph.trace_adjMatrix]
  have hsq : ∑ i, hA.eigenvalues₀ i ^ 2 = n * D := by rw [sum_ev0_sq, trace_adj_sq G hG]
  have hsplit := sum_fin_split hj hA.eigenvalues₀
  have hrest : ((n : ℝ) - j) * (-(D : ℝ)) ≤
      ∑ i : Fin n, (if (i : ℕ) < j then 0 else hA.eigenvalues₀ i) := by
    rw [← sum_tail_const hj]
    exact sum_le_sum fun i _ => by split_ifs; exacts [le_rfl, adj_ev0_ge G hG i]
  have hTk : T ≤ k * D := by
    rw [← hT] at hsplit; nlinarith
  have hT2 : T ^ 2 ≤ j * (n * D) := by
    have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin j)))
      (f := fun i : Fin j => hA.eigenvalues₀ (Fin.castLE hj i))
    rw [card_univ, Fintype.card_fin] at cs
    have hs2 := sum_fin_split hj (fun i => hA.eigenvalues₀ i ^ 2)
    have hr0 : 0 ≤ ∑ i : Fin n, (if (i : ℕ) < j then (0 : ℝ) else hA.eigenvalues₀ i ^ 2) :=
      sum_nonneg fun i _ => by split_ifs; exacts [le_rfl, sq_nonneg _]
    have hle : ∑ i : Fin j, hA.eigenvalues₀ (Fin.castLE hj i) ^ 2 ≤ n * D := by
      rw [← hsq, hs2]; linarith
    calc T ^ 2 ≤ (j : ℝ) * ∑ i : Fin j, hA.eigenvalues₀ (Fin.castLE hj i) ^ 2 := cs
      _ ≤ j * (n * D) := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg j)
  have hν := nu_ge G hG (by omega) hj
  have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  have hRHS : (0 : ℝ) ≤ 4 * k + (4 * k : ℝ) ^ ((4 : ℝ) / 3) := by positivity
  rcases Nat.lt_or_ge (4 * k) n with hcase | hcase
  · -- `4k < n`: `ν_j ≥ kD ≥ T`
    have hc : (4 : ℝ) * k + 1 ≤ n := by exact_mod_cast hcase
    have hjr : (j : ℝ) = n - k := by linarith
    have e1 : 2 * (k : ℝ) * (n - 1) ≤ (j : ℝ) * (j - 1) := by
      rw [hjr]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n) (by linarith : (0 : ℝ) ≤ n - 4 * k - 1),
        sq_nonneg (k : ℝ), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have e2 := mul_le_mul_of_nonneg_left e1 hD0
    have e3 : ((n : ℝ) - 1) * (2 * (k * D)) ≤ ((n : ℝ) - 1) * (2 * ν) := by nlinarith
    have e4 : (k : ℝ) * D ≤ ν := by
      have := le_of_mul_le_mul_left e3 (by linarith)
      linarith
    linarith
  · have hc : (n : ℝ) ≤ 4 * k := by exact_mod_cast hcase
    by_cases hX : T - ν ≤ 0
    · linarith
    push_neg at hX
    set X := T - ν with hXdef
    have hn0 : (0 : ℝ) < n := by linarith
    have hX3 : X ^ 3 ≤ (n : ℝ) ^ 4 := by
      by_cases hjn : j ^ 3 ≤ n ^ 2
      · have hjn' : (j : ℝ) ^ 3 ≤ (n : ℝ) ^ 2 := by exact_mod_cast hjn
        have hXT : X ≤ T := by linarith
        have hX2 : X ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hX.le hXT 2
        have hjn2 : (j : ℝ) * (n * D) ≤ j * (n * n) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg j)
          exact mul_le_mul_of_nonneg_left (by linarith) hn0.le
        have hX2' : X ^ 2 ≤ (j : ℝ) * n ^ 2 := by nlinarith
        have h6 : (X ^ 2) ^ 3 ≤ ((j : ℝ) * n ^ 2) ^ 3 := pow_le_pow_left₀ (sq_nonneg X) hX2' 3
        have h6' : (X ^ 3) ^ 2 ≤ ((n : ℝ) ^ 4) ^ 2 := by
          have hn6 : (0 : ℝ) ≤ (n : ℝ) ^ 6 := by positivity
          calc (X ^ 3) ^ 2 = (X ^ 2) ^ 3 := by ring
            _ ≤ ((j : ℝ) * n ^ 2) ^ 3 := h6
            _ = (j : ℝ) ^ 3 * (n : ℝ) ^ 6 := by ring
            _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 6 := mul_le_mul_of_nonneg_right hjn' hn6
            _ = ((n : ℝ) ^ 4) ^ 2 := by ring
        exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h6'
      · push_neg at hjn
        have hj5 : 5 ≤ j := by
          by_contra h
          push_neg at h
          have : j ^ 3 ≤ 4 ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have : 8 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
          omega
        have hjn' : (n : ℝ) ^ 2 < (j : ℝ) ^ 3 := by exact_mod_cast hjn
        have hJ : (5 : ℝ) ≤ j := by exact_mod_cast hj5
        have ha : ((j : ℝ) - 1) * (D * j * (j - 1)) ≤
            ((j : ℝ) - 1) * (((n : ℝ) - 1) * (2 * ν)) :=
          mul_le_mul_of_nonneg_left hν (by linarith)
        have hb : ((j : ℝ) - 1) ^ 2 * T ^ 2 ≤ ((j : ℝ) - 1) ^ 2 * (j * (n * D)) :=
          mul_le_mul_of_nonneg_left hT2 (sq_nonneg _)
        have hY : 2 * ((j : ℝ) - 1) * X ≤ n * (n - 1) := by
          have key : (n : ℝ) * (n - 1) * (2 * ((j : ℝ) - 1) * X) ≤
              (n : ℝ) * (n - 1) * (n * (n - 1)) := by
            nlinarith [mul_le_mul_of_nonneg_left ha hn0.le,
              sq_nonneg ((n : ℝ) * (n - 1) - ((j : ℝ) - 1) * T)]
          exact le_of_mul_le_mul_left key (by nlinarith)
        have hY2 : 2 * ((j : ℝ) - 1) * X ≤ (n : ℝ) ^ 2 := by nlinarith
        have hY3 : (2 * ((j : ℝ) - 1) * X) ^ 3 ≤ ((n : ℝ) ^ 2) ^ 3 :=
          pow_le_pow_left₀ (by nlinarith) hY2 3
        have hJ3 : (j : ℝ) ^ 3 ≤ (2 * ((j : ℝ) - 1)) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 3
        have hX30 : (0 : ℝ) ≤ X ^ 3 := by positivity
        have key : (n : ℝ) ^ 2 * X ^ 3 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 4 := by
          calc (n : ℝ) ^ 2 * X ^ 3 ≤ (2 * ((j : ℝ) - 1)) ^ 3 * X ^ 3 :=
                mul_le_mul_of_nonneg_right (by linarith) hX30
            _ = (2 * ((j : ℝ) - 1) * X) ^ 3 := by ring
            _ ≤ ((n : ℝ) ^ 2) ^ 3 := hY3
            _ = (n : ℝ) ^ 2 * (n : ℝ) ^ 4 := by ring
        exact le_of_mul_le_mul_left key (by positivity)
    have hy0 : (0 : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 3) := by positivity
    have hXn : X ≤ (n : ℝ) ^ ((4 : ℝ) / 3) :=
      le_of_pow_le_pow_left₀ (by norm_num) hy0 (hX3.trans_eq (rpow43_cube hn0.le).symm)
    have hmono : (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (4 * k : ℝ) ^ ((4 : ℝ) / 3) :=
      Real.rpow_le_rpow hn0.le hc (by norm_num)
    have hk0 : (0 : ℝ) ≤ 4 * k := by positivity
    linarith

end Regular

/-! ### Paley: exact top sum and multiplicities -/

section PaleyMult

variable (q : ℕ) [Fact q.Prime]

lemma paley_ev_cases (hq : q % 4 = 1) (m : ZMod q) :
    ((paley q hq).isHermitian_adjMatrix ℝ).eigenvalues m = ((q : ℝ) - 1) / 2 ∨
      ((paley q hq).isHermitian_adjMatrix ℝ).eigenvalues m = (-1 + Real.sqrt q) / 2 ∨
      ((paley q hq).isHermitian_adjMatrix ℝ).eigenvalues m = (-1 - Real.sqrt q) / 2 := by
  obtain ⟨v, hv0, hv⟩ := exists_eigvec ((paley q hq).isHermitian_adjMatrix ℝ) m
  exact paley_eigenvalue q hq hv0 hv

/-- The `(q+1)/2` largest adjacency eigenvalues of `P(q)` sum to exactly `(q-1)(√q+1)/4`. -/
theorem paley_topSum_eq (hq : q % 4 = 1) (hj : (q + 1) / 2 ≤ Fintype.card (ZMod q)) :
    ∑ i : Fin ((q + 1) / 2), ((paley q hq).isHermitian_adjMatrix ℝ).eigenvalues₀
        (Fin.castLE hj i) = ((q : ℝ) - 1) * (Real.sqrt q + 1) / 4 := by
  refine le_antisymm ?_ (paley_topSum_ge q hq hj)
  set hA := (paley q hq).isHermitian_adjMatrix ℝ
  have hr0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hge : ∀ i, (-1 - Real.sqrt q) / 2 ≤ hA.eigenvalues₀ i := by
    intro i
    rw [← Simplicial.eigenvalues_equiv hA i]
    rcases paley_ev_cases q hq ((Fintype.equivOfCardEq (Fintype.card_fin _)) i) with h | h | h <;>
      rw [h] <;> linarith
  have hsum : ∑ i, hA.eigenvalues₀ i = 0 := by rw [sum_ev0, SimpleGraph.trace_adjMatrix]
  have hsplit := sum_fin_split hj hA.eigenvalues₀
  have hrest : ((Fintype.card (ZMod q) : ℝ) - ((q + 1) / 2 : ℕ)) * ((-1 - Real.sqrt q) / 2) ≤
      ∑ i : Fin (Fintype.card (ZMod q)),
        (if (i : ℕ) < (q + 1) / 2 then 0 else hA.eigenvalues₀ i) := by
    rw [← sum_tail_const hj]
    exact sum_le_sum fun i _ => by split_ifs; exacts [le_rfl, hge i]
  have hj2 : (((q + 1) / 2 : ℕ) : ℝ) = ((q : ℝ) + 1) / 2 := by
    rw [eq_div_iff two_ne_zero]
    have : (q + 1) / 2 * 2 = q + 1 := by omega
    exact_mod_cast this
  have hcardq : (Fintype.card (ZMod q) : ℝ) = q := by rw [ZMod.card]
  rw [hcardq, hj2] at hrest
  have e : -(((q : ℝ) - ((q : ℝ) + 1) / 2) * ((-1 - Real.sqrt q) / 2)) =
      ((q : ℝ) - 1) * (Real.sqrt q + 1) / 4 := by ring
  linarith

open scoped Classical in
/-- **Paley multiplicities.** `(q-1)/2` is a simple eigenvalue of `A_{P(q)}`, and `(-1 ± √q)/2`
each have multiplicity `(q-1)/2`. -/
theorem paley_multiplicity (hq : q % 4 = 1) :
    (univ.filter fun m => ((paley q hq).isHermitian_adjMatrix ℝ).eigenvalues m =
        ((q : ℝ) - 1) / 2).card = 1 ∧
      (univ.filter fun m => ((paley q hq).isHermitian_adjMatrix ℝ).eigenvalues m =
        (-1 + Real.sqrt q) / 2).card = (q - 1) / 2 ∧
      (univ.filter fun m => ((paley q hq).isHermitian_adjMatrix ℝ).eigenvalues m =
        (-1 - Real.sqrt q) / 2).card = (q - 1) / 2 := by
  set hA := (paley q hq).isHermitian_adjMatrix ℝ
  set ev := hA.eigenvalues
  have hp : q.Prime := Fact.out
  have hq5 : 5 ≤ q := by have := hp.two_le; omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hp.pos
  have hQ5 : (5 : ℝ) ≤ q := by exact_mod_cast hq5
  have hr0 : 0 < Real.sqrt q := Real.sqrt_pos.2 hq0
  have hrq : Real.sqrt q < q := by
    rw [Real.sqrt_lt' hq0]; nlinarith
  have hdp : ((q : ℝ) - 1) / 2 ≠ (-1 + Real.sqrt q) / 2 := by intro h; linarith
  have hdm : ((q : ℝ) - 1) / 2 ≠ (-1 - Real.sqrt q) / 2 := by intro h; linarith
  have hpm : (-1 + Real.sqrt q) / 2 ≠ (-1 - Real.sqrt q) / 2 := by intro h; linarith
  set a := (univ.filter fun m => ev m = ((q : ℝ) - 1) / 2).card
  set b := (univ.filter fun m => ev m = (-1 + Real.sqrt q) / 2).card
  set c := (univ.filter fun m => ev m = (-1 - Real.sqrt q) / 2).card
  have hone : ∀ m, (1 : ℝ) = (if ev m = ((q : ℝ) - 1) / 2 then 1 else 0) +
      (if ev m = (-1 + Real.sqrt q) / 2 then 1 else 0) +
      (if ev m = (-1 - Real.sqrt q) / 2 then 1 else 0) := by
    intro m
    rcases paley_ev_cases q hq m with h | h | h <;>
      (have h' : ev m = _ := h; rw [h']; simp [hdp, hdm, hpm, hdp.symm, hdm.symm, hpm.symm])
  have hval : ∀ m, ev m = ((q : ℝ) - 1) / 2 * (if ev m = ((q : ℝ) - 1) / 2 then 1 else 0) +
      (-1 + Real.sqrt q) / 2 * (if ev m = (-1 + Real.sqrt q) / 2 then 1 else 0) +
      (-1 - Real.sqrt q) / 2 * (if ev m = (-1 - Real.sqrt q) / 2 then 1 else 0) := by
    intro m
    rcases paley_ev_cases q hq m with h | h | h <;>
      (have h' : ev m = _ := h; rw [h']; simp [hdp, hdm, hpm, hdp.symm, hdm.symm, hpm.symm])
  have hcnt : (q : ℝ) = a + b + c := by
    have h := sum_congr rfl fun m (_ : m ∈ (univ : Finset (ZMod q))) => hone m
    simp only [sum_add_distrib, sum_boole, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
      mul_one] at h
    exact h
  have htr : ∑ m, ev m = 0 := by
    have h := hA.trace_eq_sum_eigenvalues
    rw [SimpleGraph.trace_adjMatrix] at h
    simpa [ev] using h.symm
  have hsum : ((q : ℝ) - 1) / 2 * a + (-1 + Real.sqrt q) / 2 * b +
      (-1 - Real.sqrt q) / 2 * c = 0 := by
    rw [← htr, sum_congr rfl fun m _ => hval m]
    simp only [sum_add_distrib, ← mul_sum, sum_boole]
    rfl
  have hlin : (a : ℝ) * ((q : ℝ) - 1) + Real.sqrt q * ((b : ℝ) - c) - (b + c) = 0 := by
    linear_combination 2 * hsum
  have hbc : b = c := by
    by_contra hne
    have hz : ((b : ℤ) - c) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
    have hirr := (Nat.Prime.irrational_sqrt hp).mul_intCast hz
    apply hirr.ne_int ((b : ℤ) + c - a * ((q : ℤ) - 1))
    push_cast
    linear_combination hlin
  have hbc' : (b : ℝ) = c := by exact_mod_cast hbc
  have ha1 : (a : ℝ) = 1 := by
    have h : ((a : ℝ) - 1) * q = 0 := by
      linear_combination hlin - hcnt - Real.sqrt q * hbc'
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · linarith
  have ha1' : a = 1 := by exact_mod_cast ha1
  have hcnt' : q = a + b + c := by exact_mod_cast hcnt
  refine ⟨ha1', ?_, ?_⟩ <;> omega

end PaleyMult

end Brouwer.Paley
