import WeightedGMB

/-!
# Weighted Brouwer inequality

For a symmetric weight matrix `W` with zero diagonal and entries in `[0,1]`, weighted Laplacian
`L_W = diag(d) - W` and total weight `m_W = ½ ∑_{u,v} W u v = ∑_e w_e`,

  `λ₁ + ⋯ + λ_k ≤ m_W + k (k+1) / 2`        (`Brouwer.Weighted.weighted_brouwer`).

Proof (paper, Corollary 3): Kothari–Tudose Lemma 5.6 (`sum_posPart_le_of_splitTrace`, which only
uses the split trace inequality for unweighted split graphs, proved in `Unconditional.lean`)
bounds `∑_{i ≠ j} (a_ij - 1)₊ ≤ k (k+1)` for every centered projection `P` of trace `k`, where
`a_ij = ‖P (e_i - e_j)‖²`. Then `tr (P L_W) = ½ ∑ W_ij a_ij` and `w (a - 1) ≤ (a - 1)₊` for
`0 ≤ w ≤ 1`. The projection is onto the eigenvectors of the selected *positive* eigenvalues,
which is automatically orthogonal to `1`.
-/

open Finset Matrix

namespace Brouwer.Weighted

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `tr (P L_W) = ½ ∑_{i,j} W_ij (P_ii + P_jj - 2 P_ij)` for symmetric `P` and `W`. -/
theorem trace_mul_lap {P W : Matrix V V ℝ} (hP : ∀ i j, P j i = P i j)
    (hWs : ∀ i j, W j i = W i j) :
    (P * lap W).trace = (∑ i, ∑ j, W i j * gap P i j) / 2 := by
  have hA : (P * lap W).trace = ∑ i, ∑ j, (W i j * P i i - W i j * P i j) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, lap_apply, mul_sub, mul_ite, mul_zero,
      sum_sub_distrib, sum_ite_eq', mem_univ, if_true, deg, mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hWs j i]; ring
  have hB : ∑ i, ∑ j, W i j * P j j = ∑ i, ∑ j, W i j * P i i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hWs i j]
  have hG : ∑ i, ∑ j, W i j * gap P i j =
      (∑ i, ∑ j, W i j * P i i) + (∑ i, ∑ j, W i j * P j j) - 2 * ∑ i, ∑ j, W i j * P i j := by
    simp only [gap, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hA, hG, hB]
  simp only [sum_sub_distrib]
  ring

/-- **Lemma 5.1 core, weighted**: for every centered projection `P`,
`tr (P L_W) ≤ m_W + tr P (tr P + 1) / 2`. -/
theorem trace_mul_lap_le {W : Matrix V V ℝ} (hW : IsWeight W) {P : Matrix V V ℝ}
    (h : IsCenteredProj P) :
    (P * lap W).trace ≤ (∑ i, ∑ j, W i j) / 2 + P.trace * (P.trace + 1) / 2 := by
  have hf := sum_posPart_le_of_splitTrace splitTrace h
  rw [trace_mul_lap h.apply_comm hW.symm]
  have hpt : ∀ i j, W i j * gap P i j ≤
      W i j + (if i = j then 0 else max (gap P i j - 1) 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [hW.diag]
    · simp only [hij, if_false]
      have h0 := hW.nonneg i j
      have h1 := hW.le_one i j
      rcases le_total 0 (gap P i j - 1) with hg | hg
      · rw [max_eq_left hg]; nlinarith
      · rw [max_eq_right hg]; nlinarith
  have := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => hpt i j
  simp only [sum_add_distrib] at this
  linarith

/-- For every set `S` of eigen-indices of `L_W`, `∑_{j ∈ S} λ_j ≤ m_W + |S| (|S|+1) / 2`. -/
theorem sum_eigenvalues_le {W : Matrix V V ℝ} (hW : IsWeight W) (S : Finset V) :
    ∑ j ∈ S, (lap_isHermitian hW).eigenvalues j ≤
      (∑ i, ∑ j, W i j) / 2 + (#S : ℝ) * (#S + 1) / 2 := by
  set hL := lap_isHermitian hW
  set L := lap W with hLdef
  obtain ⟨hUU, -, hA⟩ := spectral_real hL
  set U : Matrix V V ℝ := (hL.eigenvectorUnitary : Matrix V V ℝ)
  set ev := hL.eigenvalues
  set T := S.filter (fun j => 0 < ev j) with hT
  set d : V → ℝ := fun j => if j ∈ T then (1 : ℝ) else 0 with hd
  obtain ⟨hPs, hPi, hPt⟩ := proj_of_orthogonal hUU T
  set P := U * diagonal d * Uᵀ with hP
  have hUL : Uᵀ * L = diagonal ev * Uᵀ := by
    conv_lhs => rw [hA]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hL1 : L *ᵥ (1 : V → ℝ) = 0 := by
    funext u
    rw [hLdef, lap_mulVec_apply]
    simp
  have hP1 : P *ᵥ 1 = 0 := by
    have hw : ∀ j, ev j * (Uᵀ *ᵥ 1) j = 0 := by
      intro j
      have := congrFun (congrArg (fun X => X *ᵥ (1 : V → ℝ)) hUL) j
      simp only [← mulVec_mulVec, hL1, mulVec_zero, Pi.zero_apply, mulVec_diagonal] at this
      exact this.symm
    have hdw : diagonal d *ᵥ (Uᵀ *ᵥ 1) = 0 := by
      funext j
      rw [mulVec_diagonal, Pi.zero_apply]
      simp only [hd]
      split_ifs with hj
      · have hpos : 0 < ev j := (mem_filter.1 hj).2
        have := hw j
        rw [one_mul]
        exact (mul_eq_zero.1 this).resolve_left hpos.ne'
      · simp
    rw [hP, ← mulVec_mulVec, ← mulVec_mulVec, hdw, mulVec_zero]
  have hcp : IsCenteredProj P := ⟨hPs, hPi, hP1⟩
  have htrPL : (P * L).trace = ∑ j ∈ T, ev j := by
    conv_lhs => rw [hP, hA]
    have : U * diagonal d * Uᵀ * (U * diagonal ev * Uᵀ) = U * (diagonal d * diagonal ev) * Uᵀ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ U, hUU, Matrix.one_mul]
    rw [this, trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, diagonal_mul_diagonal,
      trace_diagonal]
    simp only [hd, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  have hcore := trace_mul_lap_le hW hcp
  rw [htrPL, hPt] at hcore
  have hdrop : ∑ j ∈ S, ev j ≤ ∑ j ∈ T, ev j := by
    rw [← sum_filter_add_sum_filter_not S (fun j => 0 < ev j)]
    have : ∑ j ∈ S.filter (fun j => ¬ 0 < ev j), ev j ≤ 0 :=
      sum_nonpos fun j hj => not_lt.1 (mem_filter.1 hj).2
    linarith
  have hcard : (#T : ℝ) ≤ #S := by exact_mod_cast card_filter_le _ _
  have hT0 : (0 : ℝ) ≤ #T := Nat.cast_nonneg _
  have hmono : (#T : ℝ) * (#T + 1) / 2 ≤ (#S : ℝ) * (#S + 1) / 2 := by nlinarith
  linarith

/-- **Weighted Brouwer inequality** (paper, Corollary 3): for edge weights in `[0,1]` and every
`k ≤ n`, `λ₁ + ⋯ + λ_k ≤ ∑_e w_e + k (k+1) / 2`, where `∑_e w_e = ½ ∑_{u,v} W u v` and
`λ₁ ≥ ⋯ ≥ λ_n` are the eigenvalues of `L_W` (`eigenvalues₀`, antitone). -/
theorem weighted_brouwer {W : Matrix V V ℝ} (hW : IsWeight W) (k : ℕ)
    (hk : k ≤ Fintype.card V) :
    ∑ i : Fin k, (lap_isHermitian hW).eigenvalues₀ (Fin.castLE hk i) ≤
      (∑ u, ∑ v, W u v) / 2 + (k : ℝ) * (k + 1) / 2 := by
  set hL := lap_isHermitian hW
  set e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let f : Fin k ↪ V := ⟨fun i => e (Fin.castLE hk i),
    fun a b hab => Fin.castLE_injective hk (e.injective hab)⟩
  have h := sum_eigenvalues_le hW (univ.map f)
  rw [sum_map, card_map, card_univ, Fintype.card_fin] at h
  have hev : ∀ i : Fin k, hL.eigenvalues (f i) = hL.eigenvalues₀ (Fin.castLE hk i) := by
    intro i
    simp only [Matrix.IsHermitian.eigenvalues]
    show hL.eigenvalues₀ (e.symm (e (Fin.castLE hk i))) = _
    rw [e.symm_apply_apply]
  simpa only [hev] using h

end Brouwer.Weighted
