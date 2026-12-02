import SplitCase1

/-!
# Theorem A, generic case

If `det (L - N) ≠ 0`, either at least `N` eigenvalues exceed `N` (case 1), or the complement
`L̄ = nI - J - L`, which is the split Laplacian of the swapped blocks with weights `Āᵀ`,
has at least `M` eigenvalues exceeding `M`. Then case 1 for `L̄` and the KT complement identity
give the bound. Eigenvalue counting is done with an injectivity (Courant–Fischer-type) lemma.
-/

open Finset Matrix

namespace Brouwer.Split

open Brouwer.Riccati

variable {κ σ : Type*} [Fintype κ] [Fintype σ] [DecidableEq κ] [DecidableEq σ]

/-! ### Counting eigenvalues -/

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma dot_spectral {U : Matrix ι ι ℝ} {lam : ι → ℝ} (x : ι → ℝ) :
    x ⬝ᵥ ((U * diagonal lam * Uᵀ) *ᵥ x) = ∑ k, lam k * (Uᵀ *ᵥ x) k ^ 2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp [dotProduct, mulVec_diagonal, sq, mul_comm, mul_left_comm]

lemma dot_self_eq {U : Matrix ι ι ℝ} (hUU' : U * Uᵀ = 1) (x : ι → ℝ) :
    x ⬝ᵥ x = ∑ k, (Uᵀ *ᵥ x) k ^ 2 := by
  have : (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) = x ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec, hUU',
      one_mulVec]
  rw [← this]; simp [dotProduct, sq]

lemma eq_zero_of_transpose_mulVec {U : Matrix ι ι ℝ} (hUU' : U * Uᵀ = 1) {x : ι → ℝ}
    (h : Uᵀ *ᵥ x = 0) : x = 0 := by
  have := congrArg (U *ᵥ ·) h
  simpa [mulVec_mulVec, hUU'] using this

/-- If `q_Y(x) > c ‖x‖²` on `W \ 0`, then at least `dim W` eigenvalues of `Y` exceed `c`. -/
theorem finrank_le_card_gt {U : Matrix ι ι ℝ} (hUU' : U * Uᵀ = 1) {lam : ι → ℝ} (c : ℝ)
    (W : Submodule ℝ (ι → ℝ))
    (hW : ∀ x ∈ W, x ≠ 0 → c * (x ⬝ᵥ x) < x ⬝ᵥ ((U * diagonal lam * Uᵀ) *ᵥ x)) :
    Module.finrank ℝ W ≤ #(univ.filter fun k => c < lam k) := by
  set S := univ.filter fun k => c < lam k
  let F : W →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun x k => (Uᵀ *ᵥ (x : ι → ℝ)) k
      map_add' := by intro x y; ext k; simp [mulVec_add]
      map_smul' := by intro r x; ext k; simp [mulVec_smul] }
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have hx0 : (x : ι → ℝ) ≠ 0 := fun h => hne (Subtype.ext h)
    have hzero : ∀ k ∈ S, (Uᵀ *ᵥ (x : ι → ℝ)) k = 0 := fun k hk =>
      congrFun hx ⟨k, hk⟩
    have hlt := hW x x.2 hx0
    rw [dot_spectral, dot_self_eq hUU', Finset.mul_sum] at hlt
    have hle : ∑ k, lam k * (Uᵀ *ᵥ (x : ι → ℝ)) k ^ 2 ≤ ∑ k, c * (Uᵀ *ᵥ (x : ι → ℝ)) k ^ 2 := by
      refine sum_le_sum fun k _ => ?_
      by_cases hk : k ∈ S
      · rw [hzero k hk]; simp
      · have : lam k ≤ c := by simpa [S] using hk
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    linarith
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

end Count

/-! ### The complement -/

/-- Weights of the complement (clique and independent set swapped). -/
def compW (A : Matrix κ σ ℝ) : Matrix σ κ ℝ := (Abar A)ᵀ

lemma Weights.comp {A : Matrix κ σ ℝ} (hA : Weights A) : Weights (compW A) :=
  ⟨fun j i => by simp [compW, Abar, hA.le_one i j], fun j i => by simp [compW, Abar, hA.nonneg i j]⟩

lemma wt_compW (A : Matrix κ σ ℝ) : wt (compW A) = Nr κ * Nr σ - wt A := by
  simp only [wt, compW, Abar, transpose_apply, of_apply, Finset.sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul, mul_one, Nr]
  rw [Finset.sum_comm (f := fun j i => A i j)]
  ring

lemma Jm_sum (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] :
    Jm (ι₁ ⊕ ι₂) = fromBlocks (Jm ι₁) (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1) (Jm ι₂) := by
  ext (i | i) (j | j) <;> simp [Jm]

/-- `L̄ = nI - J - L`, read in swapped coordinates, is the split Laplacian of `compW A`. -/
lemma splitLap_compW (A : Matrix κ σ ℝ) :
    splitLap (compW A) = ((Nr κ + Nr σ) • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ) - Jm (κ ⊕ σ) -
      splitLap A).submatrix Sum.swap Sum.swap := by
  ext (j | i) (j' | i')
  · by_cases h : j = j'
    · subst h
      simp [splitLap, Jm, dK, dS, compW, Abar, Finset.sum_sub_distrib, Nr]; ring
    · simp [splitLap, Jm, h, one_apply, diagonal_apply_ne _ h]
  · simp [splitLap, Jm, compW, Abar, one_apply]; ring
  · simp [splitLap, Jm, compW, Abar, one_apply]; ring
  · by_cases h : i = i'
    · subst h
      simp [splitLap, Jm, dK, dS, compW, Abar, Finset.sum_sub_distrib, Nr]; ring
    · simp [splitLap, Jm, h, one_apply, diagonal_apply_ne _ h]

lemma trace_submatrix_swap (M : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ) :
    (M.submatrix Sum.swap Sum.swap).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, submatrix_apply]
  exact (Equiv.sumComm σ κ).sum_comp (fun v => M v v)

/-! ### Centered projections and the complement identity -/

section Centered

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma _root_.Brouwer.IsCenteredProj.mul_Jm {Q : Matrix ι ι ℝ} (hQ : IsCenteredProj Q) : Q * Jm ι = 0 := by
  ext i j
  have := congrFun hQ.one i
  simpa [Matrix.mul_apply, Jm, mulVec, dotProduct] using this

lemma _root_.Brouwer.IsCenteredProj.Jm_mul {Q : Matrix ι ι ℝ} (hQ : IsCenteredProj Q) : Jm ι * Q = 0 := by
  have h := congrArg transpose hQ.mul_Jm
  rw [transpose_mul, hQ.symm] at h
  have hJ : (Jm ι)ᵀ = Jm ι := by ext; simp [Jm]
  simpa [hJ] using h

lemma Jm_mul_Jm : Jm ι * Jm ι = (Fintype.card ι : ℝ) • Jm ι := by
  ext; simp [Jm, Matrix.mul_apply]

/-- `C = I - J/n`. -/
noncomputable def Cm (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ :=
  1 - (Fintype.card ι : ℝ)⁻¹ • Jm ι

lemma compProj [Nonempty ι] {Q : Matrix ι ι ℝ} (hQ : IsCenteredProj Q) :
    (Cm ι - Q)ᵀ = Cm ι - Q ∧ (Cm ι - Q) * (Cm ι - Q) = Cm ι - Q := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hJ : (Jm ι)ᵀ = Jm ι := by ext; simp [Jm]
  constructor
  · simp [Cm, transpose_sub, hJ, hQ.symm]
  · simp only [Cm, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Jm_mul_Jm, hQ.mul_Jm, hQ.Jm_mul, hQ.idem, smul_smul,
      smul_zero, sub_zero, inv_mul_cancel₀ hn, one_smul]
    first
      | abel1
      | (abel_nf; simp)
      | (simp; abel1)
      | (abel_nf; simp only [smul_zero, add_zero, zero_add])

end Centered

lemma Jm_mul_splitLap (A : Matrix κ σ ℝ) : Jm (κ ⊕ σ) * splitLap A = 0 := by
  have h := splitLap_mulVec_one A
  ext u v
  have := congrFun h v
  have hs := splitLap_transpose A
  simp only [Matrix.mul_apply, Jm, of_apply, one_mul, Matrix.zero_apply]
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at this
  rw [← this]
  refine sum_congr rfl fun w _ => ?_
  rw [show splitLap A w v = (splitLap A)ᵀ v w from rfl, hs]

/-- KT complement identity. -/
lemma trace_complement [Nonempty κ] (A : Matrix κ σ ℝ) {Q : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ}
    (hQ : IsCenteredProj Q) :
    ((Cm (κ ⊕ σ) - Q) * ((Nr κ + Nr σ) • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ) - Jm (κ ⊕ σ) -
      splitLap A - Nr σ • 1)).trace =
      (Q * (splitLap A - Nr κ • 1)).trace + Nr κ * Nr σ - 2 * wt A := by
  have hn : (Fintype.card (κ ⊕ σ) : ℝ) = Nr κ + Nr σ := by simp [Nr]
  have hn0 : (Fintype.card (κ ⊕ σ) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hJJ := Jm_mul_Jm (ι := κ ⊕ σ)
  have hJL := Jm_mul_splitLap A
  have e : (Nr κ + Nr σ) • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ) - Jm (κ ⊕ σ) - splitLap A -
      Nr σ • 1 = Nr κ • 1 - Jm (κ ⊕ σ) - splitLap A := by
    rw [add_smul]; abel
  rw [e]
  simp only [Cm, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, hJJ, hJL, hQ.mul_Jm, smul_smul, smul_zero, sub_zero,
    trace_sub, trace_smul, trace_one, smul_eq_mul, trace_splitLap]
  have htJ : (Jm (κ ⊕ σ)).trace = Fintype.card (κ ⊕ σ) := by simp [Jm, trace]
  rw [htJ, hn] at *
  have hnn : Nr κ + Nr σ ≠ 0 := by rw [← hn]; exact hn0
  field_simp
  ring

/-! ### The generic case -/

lemma no_eig_eq [Nonempty κ] {A : Matrix κ σ ℝ} {U : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ}
    (hUU : Uᵀ * U = 1) {lam : κ ⊕ σ → ℝ} (hL : splitLap A = U * diagonal lam * Uᵀ)
    (hdet : (splitLap A - Nr κ • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ)).det ≠ 0) (k : κ ⊕ σ) :
    lam k ≠ Nr κ := by
  intro hk
  apply hdet
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨col U k, ?_, ?_⟩
  · intro h0
    have := transpose_mulVec_col hUU k k
    rw [h0, mulVec_zero] at this
    simp at this
  · rw [sub_mulVec, col_eigen hUU hL k, smul_mulVec, one_mulVec, hk, sub_self]

/-- **Theorem A for generic weights.** -/
theorem generic [Nonempty κ] [Nonempty σ] {A : Matrix κ σ ℝ} (hA : Weights A)
    (hdet : (splitLap A - Nr κ • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ)).det ≠ 0)
    {Q : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ} (hQ : IsCenteredProj Q) :
    (Q * (splitLap A - Nr κ • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ))).trace ≤ wt A := by
  obtain ⟨hUU, hUU', hL⟩ := Brouwer.spectral_real (splitLap_isHermitian A)
  set U : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ :=
    ((splitLap_isHermitian A).eigenvectorUnitary : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ)
  set lam := (splitLap_isHermitian A).eigenvalues
  by_cases hc : Fintype.card κ ≤ #(univ.filter fun k => Nr κ < lam k)
  · exact case1 hA hUU hUU' hL hc hQ.symm hQ.idem
  -- complement
  push_neg at hc
  have hne := no_eig_eq hUU hL hdet
  obtain ⟨hVV, hVV', hL'⟩ := Brouwer.spectral_real (splitLap_isHermitian (compW A))
  set V' : Matrix (σ ⊕ κ) (σ ⊕ κ) ℝ :=
    ((splitLap_isHermitian (compW A)).eigenvectorUnitary : Matrix (σ ⊕ κ) (σ ⊕ κ) ℝ)
  set lam' := (splitLap_isHermitian (compW A)).eigenvalues
  -- the test subspace for the complement
  set T := univ.filter fun k => Nr κ < lam k with hT
  let G : (σ ⊕ κ → ℝ) →ₗ[ℝ] ℝ × (T → ℝ) :=
    { toFun := fun y => (∑ v, y v, fun k => (Uᵀ *ᵥ (y ∘ Sum.swap)) k)
      map_add' := by
        intro x y; ext
        · simp [Finset.sum_add_distrib]
        · show (Uᵀ *ᵥ (x ∘ Sum.swap + y ∘ Sum.swap)) _ = _
          simp [mulVec_add]
      map_smul' := by
        intro r x; ext
        · simp [Finset.mul_sum, mul_add]
        · show (Uᵀ *ᵥ (r • (x ∘ Sum.swap))) _ = _
          simp [mulVec_smul] }
  have hdimW : Fintype.card σ ≤ Module.finrank ℝ (LinearMap.ker G) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker G
    have h2 : Module.finrank ℝ (LinearMap.range G) ≤ 1 + #T := by
      have := Submodule.finrank_le (LinearMap.range G)
      simpa [Module.finrank_prod] using this
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at h1
    have : #T + 1 ≤ Fintype.card κ := hc
    omega
  have hpos : ∀ y ∈ LinearMap.ker G, y ≠ 0 →
      Nr σ * (y ⬝ᵥ y) < y ⬝ᵥ ((V' * diagonal lam' * V'ᵀ) *ᵥ y) := by
    intro y hy hy0
    rw [LinearMap.mem_ker] at hy
    have hsum : ∑ v, y v = 0 := congrArg Prod.fst hy
    have hcoord : ∀ k ∈ T, (Uᵀ *ᵥ (y ∘ Sum.swap)) k = 0 := fun k hk =>
      congrFun (congrArg Prod.snd hy) ⟨k, hk⟩
    set x : κ ⊕ σ → ℝ := y ∘ Sum.swap
    have hx0 : x ≠ 0 := by
      intro h; apply hy0; ext v
      have := congrFun h v.swap
      simpa [x] using this
    -- rewrite the quadratic form through the complement identity
    have hyx : y ⬝ᵥ ((V' * diagonal lam' * V'ᵀ) *ᵥ y) =
        x ⬝ᵥ (((Nr κ + Nr σ) • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ) - Jm (κ ⊕ σ) - splitLap A) *ᵥ x) := by
      rw [← hL', splitLap_compW]
      simp only [dotProduct, mulVec, submatrix_apply]
      rw [← (Equiv.sumComm κ σ).sum_comp]
      refine sum_congr rfl fun v _ => ?_
      congr 1
      rw [← (Equiv.sumComm κ σ).sum_comp]
      refine sum_congr rfl fun w _ => ?_
      simp [x, Equiv.sumComm_apply, Sum.swap_swap]
    have hxx : y ⬝ᵥ y = x ⬝ᵥ x := by
      simp only [dotProduct, x, Function.comp_apply]
      exact ((Equiv.sumComm κ σ).sum_comp (fun v => y v * y v)).symm
    have hsx : ∑ v, x v = 0 := by
      rw [← hsum]; exact (Equiv.sumComm κ σ).sum_comp y
    have hJx : Jm (κ ⊕ σ) *ᵥ x = 0 := by rw [Jm_mulVec, hsx]; rfl
    rw [hyx, hxx, sub_mulVec, sub_mulVec, hJx, sub_zero, smul_mulVec, one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hL, dot_spectral, dot_self_eq hUU']
    -- `∑ lam c² < N ∑ c²` since `c` is supported where `lam < N`
    have hc0 : Uᵀ *ᵥ x ≠ 0 := fun h => hx0 (eq_zero_of_transpose_mulVec hUU' h)
    obtain ⟨k0, hk0⟩ : ∃ k, (Uᵀ *ᵥ x) k ≠ 0 := by
      by_contra h; push_neg at h; exact hc0 (funext h)
    have hlt : ∑ k, lam k * (Uᵀ *ᵥ x) k ^ 2 < ∑ k, Nr κ * (Uᵀ *ᵥ x) k ^ 2 := by
      refine Finset.sum_lt_sum (fun k _ => ?_) ⟨k0, mem_univ _, ?_⟩
      · by_cases hk : k ∈ T
        · rw [hcoord k hk]; simp
        · have : lam k < Nr κ := by
            have h1 : ¬ Nr κ < lam k := by simpa [hT] using hk
            exact lt_of_le_of_ne (not_lt.mp h1) (hne k)
          exact mul_le_mul_of_nonneg_right this.le (sq_nonneg _)
      · have hk : k0 ∉ T := fun hk => hk0 (hcoord k0 hk)
        have : lam k0 < Nr κ := by
          have h1 : ¬ Nr κ < lam k0 := by simpa [hT] using hk
          exact lt_of_le_of_ne (not_lt.mp h1) (hne k0)
        exact mul_lt_mul_of_pos_right this (by positivity)
    rw [← Finset.mul_sum] at hlt
    nlinarith
  have hcnt' := finrank_le_card_gt hVV' (Nr σ) (LinearMap.ker G) hpos
  have hcnt : Fintype.card σ ≤ #(univ.filter fun k => Nr σ < lam' k) := hdimW.trans hcnt'
  -- case 1 for the complement, with the projection `(C - Q)` read in swapped coordinates
  obtain ⟨hPs, hPi⟩ := compProj hQ
  have hP's : ((Cm (κ ⊕ σ) - Q).submatrix Sum.swap Sum.swap)ᵀ =
      (Cm (κ ⊕ σ) - Q).submatrix Sum.swap Sum.swap := by
    rw [transpose_submatrix, hPs]
  have hP'i : (Cm (κ ⊕ σ) - Q).submatrix Sum.swap Sum.swap *
      (Cm (κ ⊕ σ) - Q).submatrix Sum.swap Sum.swap =
      (Cm (κ ⊕ σ) - Q).submatrix Sum.swap Sum.swap := by
    rw [show (Sum.swap : σ ⊕ κ → κ ⊕ σ) = ⇑(Equiv.sumComm σ κ) from rfl,
      submatrix_mul_equiv, hPi]
  have h1 := case1 (Weights.comp hA) hVV hVV' hL' hcnt hP's hP'i
  rw [splitLap_compW, wt_compW] at h1
  have hsub : ((Nr κ + Nr σ) • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ) - Jm (κ ⊕ σ) -
      splitLap A).submatrix Sum.swap Sum.swap - Nr σ • (1 : Matrix (σ ⊕ κ) (σ ⊕ κ) ℝ) =
      ((Nr κ + Nr σ) • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ) - Jm (κ ⊕ σ) - splitLap A -
        Nr σ • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ)).submatrix Sum.swap Sum.swap := by
    ext u v; rcases u with u | u <;> rcases v with v | v <;> simp [Matrix.one_apply]
  rw [hsub, show (Sum.swap : σ ⊕ κ → κ ⊕ σ) = ⇑(Equiv.sumComm σ κ) from rfl,
    submatrix_mul_equiv,
    show (⇑(Equiv.sumComm σ κ) : σ ⊕ κ → κ ⊕ σ) = Sum.swap from rfl,
    trace_submatrix_swap, trace_complement A hQ] at h1
  linarith

end Brouwer.Split
