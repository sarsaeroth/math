import Riccati
import GMB

/-!
# Theorem A, case `λ_N > N`

Block form of the weighted split Laplacian, the eigenvector lemma
(every eigenvector with eigenvalue `> N` lies on the graph `b = -X a` of the Riccati solution),
and the trace identity `∑ (λ - N)₊ = tr (D₁ - Ā X) ≤ E` when exactly `N` eigenvalues exceed `N`.
-/

open Finset Matrix

namespace Brouwer.Split

open Brouwer.Riccati

variable {κ σ : Type*} [Fintype κ] [Fintype σ] [DecidableEq κ] [DecidableEq σ]

/-- All-ones square matrix. -/
def Jm (ι : Type*) : Matrix ι ι ℝ := Matrix.of fun _ _ => 1

/-- The weighted split Laplacian with clique `κ` and cross weights `A`. -/
noncomputable def splitLap (A : Matrix κ σ ℝ) : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ :=
  fromBlocks (Nr κ • (1 : Matrix κ κ ℝ) - Jm κ + diagonal (dK A)) (-A) (-Aᵀ) (diagonal (dS A))

/-- Total cut weight. -/
def wt (A : Matrix κ σ ℝ) : ℝ := ∑ i, ∑ j, A i j

lemma Jm_mulVec {ι : Type*} [Fintype ι] (v : ι → ℝ) : Jm ι *ᵥ v = fun _ => ∑ i, v i := by
  ext i; simp [Jm, mulVec, dotProduct]

lemma abar_mulVec (A : Matrix κ σ ℝ) (b : σ → ℝ) :
    Abar A *ᵥ b = (fun _ => ∑ j, b j) - A *ᵥ b := by
  ext i; simp [Abar, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

lemma splitLap_transpose (A : Matrix κ σ ℝ) : (splitLap A)ᵀ = splitLap A := by
  ext (i | j) (i' | j')
  · by_cases h : i = i'
    · subst h; rfl
    · simp [splitLap, Jm, one_apply, diagonal_apply, h, Ne.symm h]
  · simp [splitLap]
  · simp [splitLap]
  · by_cases h : j = j'
    · subst h; rfl
    · simp [splitLap, diagonal_apply, h, Ne.symm h]

lemma splitLap_isHermitian (A : Matrix κ σ ℝ) : (splitLap A).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial, splitLap_transpose]

lemma splitLap_mulVec_one (A : Matrix κ σ ℝ) : splitLap A *ᵥ (1 : κ ⊕ σ → ℝ) = 0 := by
  unfold splitLap
  rw [fromBlocks_mulVec]
  ext (i | j)
  · simp [Jm, mulVec, dotProduct, add_mulVec, sub_mulVec, smul_mulVec, diagonal_apply,
      dK, Finset.sum_ite_eq, Nr, one_apply]
  · simp [mulVec, dotProduct, diagonal_apply, dS, Finset.sum_ite_eq]

/-- Trace of the split Laplacian. -/
lemma trace_splitLap (A : Matrix κ σ ℝ) :
    (splitLap A).trace = Nr κ * (Nr κ - 1) + 2 * wt A := by
  unfold splitLap
  rw [trace_fromBlocks]
  have hsc : ∑ j : σ, ∑ i : κ, A i j = ∑ i : κ, ∑ j : σ, A i j := Finset.sum_comm
  rw [trace_add, trace_sub, trace_smul, trace_one, trace_diagonal, trace_diagonal]
  have hJ : (Jm κ).trace = Fintype.card κ := by simp [Jm, Matrix.trace]
  rw [hJ]
  simp only [dK, dS, wt, Nr, smul_eq_mul]
  rw [hsc]
  ring

/-! ### The key algebraic identity -/

/-- If `X` solves `(R)`, then for `a, b` with `D₁ a + Ā b = (μ - N) a` and
`-Aᵀ a + D₂ b = μ b`, the vector `z = -b - X a` satisfies `T z = -(μ - N) z`,
with `T = N I - D₂ - X Ā`. -/
lemma key_T {X : Matrix σ κ ℝ} {D1 : Matrix κ κ ℝ} {D2 : Matrix σ σ ℝ} {Ab : Matrix κ σ ℝ}
    {At : Matrix σ κ ℝ} {N μ : ℝ} {a : κ → ℝ} {b : σ → ℝ}
    (hR : X * D1 + (N • (1 : Matrix σ σ ℝ) - D2) * X - X * Ab * X = At)
    (hK1 : D1 *ᵥ a + Ab *ᵥ b = (μ - N) • a)
    (hE2 : -(At *ᵥ a) + D2 *ᵥ b = μ • b) :
    (N • (1 : Matrix σ σ ℝ) - D2 - X * Ab) *ᵥ (-b - X *ᵥ a) = (-(μ - N)) • (-b - X *ᵥ a) := by
  have h1 := congrArg (· *ᵥ a) hR
  simp only [sub_mulVec, add_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec] at h1
  have h2 := congrArg (X *ᵥ ·) hK1
  simp only [mulVec_add, mulVec_smul] at h2
  simp only [sub_mulVec, smul_mulVec, one_mulVec, mulVec_sub, mulVec_neg, smul_sub,
    smul_neg, ← mulVec_mulVec]
  linear_combination (norm := module) hE2 + h2 - h1

variable {A : Matrix κ σ ℝ}

/-- Riccati equation in matrix form for `sol A`. -/
lemma sol_riccati_matrix [Nonempty κ] (hA : Weights A) :
    sol A * diagonal (dK A) + (Nr κ • (1 : Matrix σ σ ℝ) - diagonal (dS A)) * sol A -
      sol A * Abar A * sol A = Aᵀ := by
  ext j i
  have h := sol_riccati hA j i
  simp only [quad] at h
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.smul_apply,
    Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, smul_eq_mul]
  linarith

/-- Block eigen-equations for an eigenvector of the split Laplacian. -/
lemma eigen_blocks {u : κ ⊕ σ → ℝ} {μ : ℝ} (hu : splitLap A *ᵥ u = μ • u) :
    (diagonal (dK A) *ᵥ (u ∘ Sum.inl) + Abar A *ᵥ (u ∘ Sum.inr) =
        (μ - Nr κ) • (u ∘ Sum.inl) + fun _ => (∑ i, u (Sum.inl i) + ∑ j, u (Sum.inr j))) ∧
      (-(Aᵀ *ᵥ (u ∘ Sum.inl)) + diagonal (dS A) *ᵥ (u ∘ Sum.inr) = μ • (u ∘ Sum.inr)) := by
  unfold splitLap at hu
  rw [fromBlocks_mulVec] at hu
  have h1 : ∀ i, (((Nr κ • (1 : Matrix κ κ ℝ) - Jm κ + diagonal (dK A)) *ᵥ (u ∘ Sum.inl) +
      (-A) *ᵥ (u ∘ Sum.inr)) i) = μ * u (Sum.inl i) := by
    intro i; have := congrFun hu (Sum.inl i); simpa using this
  have h2 : ∀ j, (((-Aᵀ) *ᵥ (u ∘ Sum.inl) + diagonal (dS A) *ᵥ (u ∘ Sum.inr)) j) =
      μ * u (Sum.inr j) := by
    intro j; have := congrFun hu (Sum.inr j); simpa using this
  constructor
  · ext i
    have := h1 i
    simp only [add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, Jm_mulVec, neg_mulVec,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
      Function.comp_apply] at this
    rw [abar_mulVec]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    linarith
  · ext j
    have := h2 j
    simp only [neg_mulVec, Pi.add_apply, Pi.neg_apply] at this
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    linarith

/-- Eigenvectors with nonzero eigenvalue have coordinate sum zero. -/
lemma sum_eq_zero_of_eigen {u : κ ⊕ σ → ℝ} {μ : ℝ} (hμ : μ ≠ 0)
    (hu : splitLap A *ᵥ u = μ • u) : ∑ i, u (Sum.inl i) + ∑ j, u (Sum.inr j) = 0 := by
  have h : (1 : κ ⊕ σ → ℝ) ⬝ᵥ (splitLap A *ᵥ u) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, splitLap_transpose, splitLap_mulVec_one,
      zero_dotProduct]
  rw [hu, dotProduct_smul, smul_eq_mul] at h
  have h' : (1 : κ ⊕ σ → ℝ) ⬝ᵥ u = 0 := (mul_eq_zero.mp h).resolve_left hμ
  simpa [dotProduct, Fintype.sum_sum_type] using h'

/-- `T = N I - D₂ - X Ā` for the Riccati solution. -/
noncomputable def Tm (A : Matrix κ σ ℝ) : Matrix σ σ ℝ :=
  Nr κ • (1 : Matrix σ σ ℝ) - diagonal (dS A) - sol A * Abar A

lemma Tm_off [Nonempty κ] (hA : Weights A) (j k : σ) (hjk : j ≠ k) : Tm A j k ≤ 0 := by
  have : Tm A j k = -(∑ i, sol A j i * Abar A i k) := by
    simp [Tm, Matrix.mul_apply, one_apply_ne hjk, diagonal_apply_ne _ hjk]
  rw [this, neg_nonpos]
  exact sum_nonneg fun i _ => mul_nonneg (sol_nonneg hA j i) (hA.abar_nonneg i k)

lemma Tm_col [Nonempty κ] (hA : Weights A) (k : σ) : 0 ≤ ∑ j, Tm A j k := by
  have hT : ∀ j, Tm A j k = (if j = k then Nr κ - dS A k else 0) -
      ∑ i, sol A j i * Abar A i k := by
    intro j
    by_cases h : j = k
    · subst h; simp [Tm, Matrix.mul_apply]
    · simp [Tm, Matrix.mul_apply, one_apply_ne h, diagonal_apply_ne _ h, h]
  simp_rw [hT]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [mem_univ, if_true]
  rw [Finset.sum_comm]
  have : ∑ i, ∑ j, sol A j i * Abar A i k ≤ ∑ i, Abar A i k := by
    refine sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    calc (∑ j, sol A j i) * Abar A i k ≤ 1 * Abar A i k :=
          mul_le_mul_of_nonneg_right (sol_colsum hA i) (hA.abar_nonneg i k)
      _ = Abar A i k := one_mul _
  rw [sum_abar] at this
  linarith

/-- **Eigenvector lemma.** An eigenvector with eigenvalue `μ > N` lies on the graph
`u_σ = - X u_κ` of the Riccati solution. -/
theorem eigen_on_graph [Nonempty κ] (hA : Weights A) {u : κ ⊕ σ → ℝ} {μ : ℝ} (hμ : Nr κ < μ)
    (hu : splitLap A *ᵥ u = μ • u) : u ∘ Sum.inr = -(sol A *ᵥ (u ∘ Sum.inl)) := by
  have hN : (0 : ℝ) < Nr κ := by exact_mod_cast Fintype.card_pos
  obtain ⟨hE1, hE2⟩ := eigen_blocks hu
  have hs := sum_eq_zero_of_eigen (by linarith : μ ≠ 0) hu
  rw [hs] at hE1
  have hK1 : diagonal (dK A) *ᵥ (u ∘ Sum.inl) + Abar A *ᵥ (u ∘ Sum.inr) =
      (μ - Nr κ) • (u ∘ Sum.inl) := by
    rw [hE1]; ext; simp
  have hT := key_T (sol_riccati_matrix hA) hK1 hE2
  have hz := Riccati.eq_zero_of_mulVec_eq_neg (Tm A) (fun j k h => Tm_off hA j k h)
    (Tm_col hA) _ (-(μ - Nr κ)) (by linarith) hT
  have : -(u ∘ Sum.inr) - sol A *ᵥ (u ∘ Sum.inl) = 0 := hz
  rw [← sub_eq_zero]
  rw [← neg_eq_zero]
  rw [← this]
  abel

/-- `R = D₁ - Ā X`. -/
noncomputable def Rm (A : Matrix κ σ ℝ) : Matrix κ κ ℝ := diagonal (dK A) - Abar A * sol A

lemma Rm_eigen [Nonempty κ] (hA : Weights A) {u : κ ⊕ σ → ℝ} {μ : ℝ} (hμ : Nr κ < μ)
    (hu : splitLap A *ᵥ u = μ • u) : Rm A *ᵥ (u ∘ Sum.inl) = (μ - Nr κ) • (u ∘ Sum.inl) := by
  have hN : (0 : ℝ) < Nr κ := by exact_mod_cast Fintype.card_pos
  obtain ⟨hE1, -⟩ := eigen_blocks hu
  have hs := sum_eq_zero_of_eigen (by linarith : μ ≠ 0) hu
  rw [hs] at hE1
  have hg := eigen_on_graph hA hμ hu
  rw [hg, mulVec_neg] at hE1
  unfold Rm
  rw [sub_mulVec, ← mulVec_mulVec]
  have : diagonal (dK A) *ᵥ (u ∘ Sum.inl) - Abar A *ᵥ sol A *ᵥ (u ∘ Sum.inl) =
      diagonal (dK A) *ᵥ (u ∘ Sum.inl) + -(Abar A *ᵥ sol A *ᵥ (u ∘ Sum.inl)) := sub_eq_add_neg _ _
  rw [this, hE1]; ext; simp

lemma trace_Rm_le [Nonempty κ] (hA : Weights A) : (Rm A).trace ≤ wt A := by
  unfold Rm
  rw [trace_sub, trace_diagonal]
  have : 0 ≤ (Abar A * sol A).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (hA.abar_nonneg i j) (sol_nonneg hA j i)
  simp only [dK, wt]
  linarith

/-! ### Case 1: at least `N` eigenvalues exceed `N` -/

/-- The `k`-th column of `U`. -/
def col {ι : Type*} (U : Matrix ι ι ℝ) (k : ι) : ι → ℝ := fun v => U v k

lemma col_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] {L U : Matrix ι ι ℝ} (hUU : Uᵀ * U = 1)
    {lam : ι → ℝ} (hL : L = U * diagonal lam * Uᵀ) (k : ι) : L *ᵥ col U k = lam k • col U k := by
  have hLU : L * U = U * diagonal lam := by
    rw [hL, Matrix.mul_assoc, hUU, Matrix.mul_one]
  ext v
  have := congrFun (congrFun hLU v) k
  rw [mul_diagonal, Matrix.mul_apply] at this
  simp only [col, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [this]; ring

lemma transpose_mulVec_col {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℝ}
    (hUU : Uᵀ * U = 1) (k k' : ι) : (Uᵀ *ᵥ col U k) k' = if k' = k then 1 else 0 := by
  have := congrFun (congrFun hUU k') k
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa [col, mulVec, dotProduct] using this

/-- **Case 1 of Theorem A.** If at least `N = |κ|` eigenvalues of the split Laplacian exceed
`N`, then `tr (P (L - N)) ≤ E` for every orthogonal projection `P`. -/
theorem case1 [Nonempty κ] (hA : Weights A) {U : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ}
    (hUU : Uᵀ * U = 1) (hUU' : U * Uᵀ = 1) {lam : κ ⊕ σ → ℝ}
    (hL : splitLap A = U * diagonal lam * Uᵀ)
    (hcnt : Fintype.card κ ≤ #(univ.filter fun k => Nr κ < lam k))
    {P : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ} (hPs : Pᵀ = P) (hPi : P * P = P) :
    (P * (splitLap A - Nr κ • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ))).trace ≤ wt A := by
  set S := univ.filter fun k => Nr κ < lam k with hS
  -- spectral form of `L - N`
  have hB : splitLap A - Nr κ • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ) =
      U * diagonal (fun j => lam j - Nr κ) * Uᵀ := by
    have hd : diagonal (fun j => lam j - Nr κ) = diagonal lam - Nr κ • (1 : Matrix _ _ ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [diagonal_apply, one_apply, hij]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hUU', ← hL]
  have h1 := Brouwer.trace_proj_mul_le hPs hPi hUU hUU' (fun j => lam j - Nr κ)
  rw [← hB] at h1
  refine h1.trans ?_
  have hpos : ∑ j, max (lam j - Nr κ) 0 = ∑ k ∈ S, (lam k - Nr κ) := by
    rw [hS, Finset.sum_filter]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith [not_lt.mp h])
  rw [hpos]
  -- the family of clique parts of the top eigenvectors
  let a : S → κ → ℝ := fun k => col U k ∘ Sum.inl
  have heig : ∀ k : S, splitLap A *ᵥ col U k = lam k • col U k := fun k => col_eigen hUU hL k
  have hgt : ∀ k : S, Nr κ < lam k := fun k => (Finset.mem_filter.mp k.2).2
  have hR : ∀ k : S, Rm A *ᵥ a k = (lam k - Nr κ) • a k := fun k => Rm_eigen hA (hgt k) (heig k)
  have hli : LinearIndependent ℝ a := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgu : ∑ k : S, g k • col U k = 0 := by
      ext (i | j)
      · have := congrFun hg i
        simpa [a] using this
      · have hb : ∀ k : S, col U k ∘ Sum.inr = -(sol A *ᵥ a k) := fun k =>
          eigen_on_graph hA (hgt k) (heig k)
        have : ∑ k : S, g k • (col U k ∘ Sum.inr) = 0 := by
          simp_rw [hb, smul_neg, ← mulVec_smul, Finset.sum_neg_distrib, ← mulVec_sum, hg,
            mulVec_zero, neg_zero]
        have := congrFun this j
        simpa using this
    intro k
    have := congrArg (fun w => (Uᵀ *ᵥ w) k) hgu
    simp only [mulVec_sum, mulVec_smul, Finset.sum_apply, Pi.smul_apply, transpose_mulVec_col hUU,
      smul_eq_mul, mul_ite, mul_one, mul_zero, mulVec_zero, Pi.zero_apply] at this
    simpa [Subtype.coe_inj] using this
  have hcard_le : Fintype.card S ≤ Fintype.card κ := by
    have := hli.fintype_card_le_finrank
    simpa using this
  have hcard : Fintype.card S = Module.finrank ℝ (κ → ℝ) := by
    simp only [Module.finrank_fintype_fun_eq_card]
    refine le_antisymm hcard_le ?_
    simpa using hcnt
  haveI : Nonempty S := by
    rw [← Fintype.card_pos_iff, hcard, Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_pos
  let bS := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hbS : ∀ k, bS k = a k := fun k => by simp [bS]
  -- trace of `R` in the eigenbasis
  have htr : (Rm A).trace = ∑ k : S, (lam k - Nr κ) := by
    have e1 := LinearMap.trace_eq_matrix_trace ℝ bS (Matrix.toLin' (Rm A))
    have e2 := LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ κ) (Matrix.toLin' (Rm A))
    rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] at e2
    rw [← e2, e1, Matrix.trace]
    refine sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hbS, Matrix.toLin'_apply, hR, ← hbS,
      LinearEquiv.map_smul, Module.Basis.repr_self]
    simp
  rw [← Finset.sum_coe_sort S, ← htr]
  exact trace_Rm_le hA

end Brouwer.Split
