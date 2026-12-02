import ProjectionBound

/-!
# Brouwer's Laplacian conjecture from the split trace inequality

Kothari–Tudose (arXiv:2606.12197), Lemma 5.1 + Lemma 5.6, formalized.

* `BrouwerIneq V` : for every simple graph `G` on `V` and every `k ≤ |V|`, the sum of the `k`
  largest eigenvalues of the Laplacian `G.lapMatrix ℝ` (Mathlib's antitone
  `eigenvalues₀`) is at most `|E(G)| + k (k+1) / 2`.  This is Brouwer's conjecture.
* `brouwer_of_splitTrace : SplitTrace V → BrouwerIneq V`.

Assumed: only the hypothesis `SplitTrace V` (KT Lemma 3.3), defined in `ProjectionBound`.
The proof uses no `sorry` or extra axioms.  In fact the slightly stronger statement
`sum_eigenvalues_le_of_splitTrace` holds: for *any* set `S` of eigen-indices,
`∑_{j ∈ S} λ_j ≤ |E| + |S| (|S|+1) / 2`.
-/

open Finset Matrix

namespace Brouwer

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Real spectral theorem in matrix form, with `U = eigenvectorUnitary`. -/
lemma spectral_real {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix V V ℝ)ᵀ * hA.eigenvectorUnitary = 1 ∧
    (hA.eigenvectorUnitary : Matrix V V ℝ) * (hA.eigenvectorUnitary : Matrix V V ℝ)ᵀ = 1 ∧
    A = (hA.eigenvectorUnitary : Matrix V V ℝ) * diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix V V ℝ)ᵀ := by
  have hstar : star (hA.eigenvectorUnitary : Matrix V V ℝ) =
      (hA.eigenvectorUnitary : Matrix V V ℝ)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hstar]; exact Unitary.coe_star_mul_self _
  · rw [← hstar]; exact Unitary.coe_mul_star_self _
  · conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, hstar]
    simp [RCLike.ofReal_real_eq_id]

/-- For a real symmetric `A = U Λ Uᵀ` (with `U` orthogonal) and a set `T` of indices, the
matrix `U · diag(1_T) · Uᵀ` is a symmetric idempotent of trace `|T|`. -/
lemma proj_of_orthogonal {U : Matrix V V ℝ} (hUU : Uᵀ * U = 1) (T : Finset V) :
    let P := U * diagonal (fun j => if j ∈ T then (1 : ℝ) else 0) * Uᵀ
    Pᵀ = P ∧ P * P = P ∧ P.trace = #T := by
  intro P
  set d : V → ℝ := fun j => if j ∈ T then (1 : ℝ) else 0 with hd
  have hdd : diagonal d * diagonal d = diagonal d := by
    rw [diagonal_mul_diagonal]
    congr 1; funext j; simp only [hd]; split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp [P, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  · simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hUU, Matrix.one_mul, ← Matrix.mul_assoc (diagonal d) (diagonal d),
      hdd]
  · simp only [P]
    rw [trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, trace_diagonal,
      sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]

/-- **Stronger form of Brouwer under SplitTrace**: for every set `S` of Laplacian eigen-indices,
`∑_{j ∈ S} λ_j ≤ |E(G)| + |S| (|S|+1) / 2`. -/
theorem sum_eigenvalues_le_of_splitTrace (hST : SplitTrace V) (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    ∑ j ∈ S, (G.isHermitian_lapMatrix ℝ).eigenvalues j ≤
      #G.edgeFinset + (#S : ℝ) * (#S + 1) / 2 := by
  set hL := G.isHermitian_lapMatrix ℝ
  set L := G.lapMatrix ℝ with hLdef
  obtain ⟨hUU, -, hA⟩ := spectral_real hL
  set U : Matrix V V ℝ := (hL.eigenvectorUnitary : Matrix V V ℝ)
  set ev := hL.eigenvalues
  set T := S.filter (fun j => 0 < ev j) with hT
  set d : V → ℝ := fun j => if j ∈ T then (1 : ℝ) else 0 with hd
  obtain ⟨hPs, hPi, hPt⟩ := proj_of_orthogonal hUU T
  set P := U * diagonal d * Uᵀ with hP
  -- `Uᵀ L = Λ Uᵀ`
  have hUL : Uᵀ * L = diagonal ev * Uᵀ := by
    conv_lhs => rw [hA]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hP1 : P *ᵥ 1 = 0 := by
    have hw : ∀ j, ev j * (Uᵀ *ᵥ 1) j = 0 := by
      intro j
      have := congrFun (congrArg (fun X => X *ᵥ (1 : V → ℝ)) hUL) j
      have hL1 : L *ᵥ (1 : V → ℝ) = 0 := G.lapMatrix_mulVec_one_eq_zero ℝ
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
  have hcore := trace_mul_lapMatrix_le_of_splitTrace hST hcp G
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

/-- **Brouwer's Laplacian conjecture** on the vertex type `V`: for every simple graph `G` on
`V` and every `k ≤ n = |V|`, `λ₁ + ⋯ + λ_k ≤ m + k (k+1) / 2`, where
`λ₁ ≥ λ₂ ≥ ⋯ ≥ λ_n` are the Laplacian eigenvalues (`eigenvalues₀`, antitone) and `m = |E(G)|`. -/
def BrouwerIneq (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : k ≤ Fintype.card V),
    ∑ i : Fin k, (G.isHermitian_lapMatrix ℝ).eigenvalues₀ (Fin.castLE hk i) ≤
      #G.edgeFinset + (k : ℝ) * (k + 1) / 2

/-- **Main theorem (KT §5)**: the split trace inequality (KT Lemma 3.3) implies Brouwer's
Laplacian conjecture. -/
theorem brouwer_of_splitTrace (hST : SplitTrace V) : BrouwerIneq V := by
  intro G _ k hk
  set hL := G.isHermitian_lapMatrix ℝ
  set e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let f : Fin k ↪ V := ⟨fun i => e (Fin.castLE hk i),
    fun a b hab => Fin.castLE_injective hk (e.injective hab)⟩
  have h := sum_eigenvalues_le_of_splitTrace hST G (univ.map f)
  rw [sum_map, card_map, card_univ, Fintype.card_fin] at h
  have hev : ∀ i : Fin k, hL.eigenvalues (f i) = hL.eigenvalues₀ (Fin.castLE hk i) := by
    intro i
    simp only [Matrix.IsHermitian.eigenvalues]
    show hL.eigenvalues₀ (e.symm (e (Fin.castLE hk i))) = _
    rw [e.symm_apply_apply]
  simpa only [hev] using h

end Brouwer
