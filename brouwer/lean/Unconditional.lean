import SplitCase2

/-!
# Brouwer's Laplacian conjecture, unconditionally

* `Brouwer.Split.theoremA`: for weights `A ∈ [0,1]^{κ×σ}` and every centered orthogonal
  projection `Q`, `tr (Q (L_A - N)) ≤ ∑ A`. Proof: the generic case (`det (L_A - N) ≠ 0`) is
  `generic`; in general perturb along `A_t = (1-t) A + t c J`. The determinant is a nonzero
  polynomial in `t` (it is nonzero at `t = 1` for `c = N/(n+1)`), so generic `t` accumulate at
  `0`, and the inequality is affine in `t`.
* `Brouwer.splitTrace`: the split trace inequality for simple graphs.
* `Brouwer.brouwer`: Brouwer's conjecture, with no hypotheses.
-/

open Finset Matrix Polynomial

namespace Brouwer.Split

open Brouwer.Riccati

variable {κ σ : Type*} [Fintype κ] [Fintype σ] [DecidableEq κ] [DecidableEq σ]

/-- Convex combination of weights. -/
def mix (t : ℝ) (A B : Matrix κ σ ℝ) : Matrix κ σ ℝ := (1 - t) • A + t • B

lemma Weights.mix {A B : Matrix κ σ ℝ} (hA : Weights A) (hB : Weights B) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : Weights (mix t A B) := by
  constructor
  · intro i j
    simp only [Split.mix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (hA.nonneg i j), mul_nonneg h0 (hB.nonneg i j)]
  · intro i j
    simp only [Split.mix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hA.le_one i j) (sub_nonneg.2 h1),
      mul_le_mul_of_nonneg_left (hB.le_one i j) h0]

lemma splitLap_mix (t : ℝ) (A B : Matrix κ σ ℝ) :
    splitLap (mix t A B) = (1 - t) • splitLap A + t • splitLap B := by
  unfold splitLap
  rw [fromBlocks_smul, fromBlocks_smul, fromBlocks_add]
  congr 1
  · ext i i'
    by_cases h : i = i'
    · subst h; simp [Split.mix, dK, Jm, Finset.sum_add_distrib, Finset.mul_sum]; ring
    · simp [Split.mix, Jm, h, diagonal_apply_ne _ h]; ring
  · ext; simp [Split.mix]; ring
  · ext; simp [Split.mix]; ring
  · ext j j'
    by_cases h : j = j'
    · subst h; simp [Split.mix, dS, Finset.sum_add_distrib, Finset.mul_sum]
    · simp [h, diagonal_apply_ne _ h]

lemma wt_mix (t : ℝ) (A B : Matrix κ σ ℝ) : wt (mix t A B) = (1 - t) * wt A + t * wt B := by
  simp [wt, Split.mix, Finset.sum_add_distrib, Finset.mul_sum]

/-- The constant witness weight `c = N / (n + 1)`. -/
noncomputable def cst (κ σ : Type*) [Fintype κ] [Fintype σ] : ℝ := Nr κ / (Nr κ + Nr σ + 1)

lemma cst_weights : Weights (Matrix.of fun (_ : κ) (_ : σ) => cst κ σ) := by
  have h1 : (0 : ℝ) ≤ Nr κ := by positivity
  have h2 : (0 : ℝ) ≤ Nr σ := by positivity
  constructor
  · intro i j; simp only [of_apply, cst]; positivity
  · intro i j; simp only [of_apply, cst]
    rw [div_le_one (by positivity)]; linarith

/-- The witness: `det (L_{cJ} - N) ≠ 0`. -/
lemma det_witness [Nonempty κ] [Nonempty σ] :
    (splitLap (Matrix.of fun (_ : κ) (_ : σ) => cst κ σ) -
      Nr κ • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ)).det ≠ 0 := by
  set c := cst κ σ with hc
  have hN : (0 : ℝ) < Nr κ := by exact_mod_cast Fintype.card_pos
  have hM : (0 : ℝ) < Nr σ := by exact_mod_cast Fintype.card_pos
  have hc0 : 0 < c := by rw [hc, cst]; positivity
  have hc1 : c < 1 := by rw [hc, cst, div_lt_one (by positivity)]; linarith
  have hcn : c * (Nr κ + Nr σ + 1) = Nr κ := by
    rw [hc, cst]; field_simp
  intro hdet
  rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet
  obtain ⟨x, hx0, hx⟩ := hdet
  set α := ∑ i, x (Sum.inl i)
  set β := ∑ j, x (Sum.inr j)
  have hi : ∀ i : κ, -α + c * Nr σ * x (Sum.inl i) - c * β = 0 := by
    intro i
    have := congrFun hx (Sum.inl i)
    simp only [splitLap, sub_mulVec, fromBlocks_mulVec, smul_mulVec, one_mulVec] at this
    simp [add_mulVec, sub_mulVec, smul_mulVec, Jm_mulVec, mulVec, dotProduct, dK,
      diagonal_apply, Finset.mul_sum, α, β, Nr] at this
    have hβ' : ∑ j : σ, c * x (Sum.inr j) = c * β := by simp only [β, Finset.mul_sum]
    simp only [Nr]
    linear_combination this + hβ'
  have hj : ∀ j : σ, -c * α + (c * Nr κ - Nr κ) * x (Sum.inr j) = 0 := by
    intro j
    have := congrFun hx (Sum.inr j)
    simp only [splitLap, sub_mulVec, fromBlocks_mulVec, smul_mulVec, one_mulVec] at this
    simp [mulVec, dotProduct, dS, diagonal_apply, Finset.mul_sum, α, Nr] at this
    have hα' : ∑ i : κ, Function.swap (fun (_ : κ) (_ : σ) => c) j i * x (Sum.inl i) = c * α := by
      simp only [Function.swap, α, Finset.mul_sum]
    simp only [Nr]
    linear_combination this + hα'
  have hsi : -α * Nr κ + c * Nr σ * α - c * β * Nr κ = 0 := by
    have := Finset.sum_eq_zero (s := univ) (fun i _ => hi i)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_const, card_univ,
      nsmul_eq_mul, ← Finset.mul_sum] at this
    simp only [Nr] at *
    linear_combination this
  have hsj : -c * α * Nr σ + (c * Nr κ - Nr κ) * β = 0 := by
    have := Finset.sum_eq_zero (s := univ) (fun j _ => hj j)
    simp only [Finset.sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at this
    simp only [Nr] at *
    linear_combination this
  -- solve the 2×2 system
  have hα : α = 0 := by
    have key : α * c = 0 := by
      linear_combination (c - 1) * hsi + c * hsj + α * hcn
    rcases mul_eq_zero.mp key with h | h
    · exact h
    · exact absurd h hc0.ne'
  have hβ : β = 0 := by
    rw [hα] at hsj
    have : (c * Nr κ - Nr κ) ≠ 0 := by nlinarith
    have := mul_eq_zero.mp (by linarith : (c * Nr κ - Nr κ) * β = 0)
    tauto
  apply hx0
  ext (i | j)
  · have := hi i; rw [hα, hβ] at this
    have hcs : c * Nr σ ≠ 0 := by positivity
    have : c * Nr σ * x (Sum.inl i) = 0 := by linarith
    simpa [hcs] using this
  · have := hj j; rw [hα] at this
    have hcs : c * Nr κ - Nr κ ≠ 0 := by nlinarith
    have : (c * Nr κ - Nr κ) * x (Sum.inr j) = 0 := by linarith
    simpa [hcs] using this

/-- The determinant along the segment is a polynomial in `t`. -/
lemma det_poly (M0 M1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ) :
    ∃ p : ℝ[X], ∀ t : ℝ, p.eval t = (M0 + t • (M1 - M0)).det := by
  refine ⟨(M0.map C + (X : ℝ[X]) • (M1 - M0).map C).det, fun t => ?_⟩
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext u v
  simp

/-- **Theorem A** (weighted split-graph trace inequality). -/
theorem theoremA {A : Matrix κ σ ℝ} (hA : Weights A) {Q : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ}
    (hQ : IsCenteredProj Q) :
    (Q * (splitLap A - Nr κ • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ))).trace ≤ wt A := by
  -- trivial cases
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have hL : splitLap A - Nr κ • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ) = 0 := by
      ext (i | j) (i' | j')
      · exact hκ.elim i
      · exact hκ.elim i
      · exact hκ.elim i'
      · by_cases h : j = j' <;> simp [splitLap, dS, h, Nr, one_apply]
    rw [hL]; simp [wt]
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have hL : splitLap A - Nr κ • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ) = -Jm (κ ⊕ σ) := by
      ext (i | j) (i' | j')
      · by_cases h : i = i' <;> simp [splitLap, dK, h, Nr, one_apply, Jm]
      · exact hσ.elim j'
      · exact hσ.elim j
      · exact hσ.elim j
    rw [hL, Matrix.mul_neg, hQ.mul_Jm]; simp [wt]
  -- perturbation
  set B : Matrix κ σ ℝ := Matrix.of fun _ _ => cst κ σ
  set M0 := splitLap A - Nr κ • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ)
  set M1 := splitLap B - Nr κ • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ)
  have hseg : ∀ t, splitLap (mix t A B) - Nr κ • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ) =
      M0 + t • (M1 - M0) := by
    intro t; rw [splitLap_mix]; simp only [M0, M1, smul_sub, sub_smul, one_smul]; abel
  obtain ⟨p, hp⟩ := det_poly M0 M1
  have hp0 : p ≠ 0 := by
    intro h
    have := hp 1
    rw [h, eval_zero, one_smul, add_sub_cancel] at this
    exact det_witness this.symm
  have hfin : {t : ℝ | p.IsRoot t}.Finite := by
    by_contra h
    exact hp0 (Polynomial.eq_zero_of_infinite_isRoot p h)
  -- the affine function `g`
  set g : ℝ → ℝ := fun t => (Q * (M0 + t • (M1 - M0))).trace - wt (mix t A B) with hg
  have hgaff : ∀ t, g t = g 0 + t * (g 1 - g 0) := by
    intro t
    simp only [hg, wt_mix, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, trace_add,
      trace_smul, trace_sub, smul_eq_mul, zero_smul, add_zero, one_smul]
    ring
  have hgen : ∀ t, 0 < t → t < 1 → ¬ p.IsRoot t → g t ≤ 0 := by
    intro t ht0 ht1 hroot
    have hdet : (splitLap (mix t A B) - Nr κ • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ)).det ≠ 0 := by
      rw [hseg, ← hp]; exact hroot
    have := generic (Weights.mix hA cst_weights ht0.le ht1.le) hdet hQ
    rw [hseg] at this
    simp only [hg]; linarith
  -- conclude at `t = 0`
  have hg0 : g 0 ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    set ε := min (1 / 2) (g 0 / (|g 1 - g 0| + 1)) with hε
    have hεpos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hinf : (Set.Ioo 0 ε).Infinite := Set.Ioo_infinite hεpos
    obtain ⟨t, ⟨ht0, htε⟩, hroot⟩ : ∃ t ∈ Set.Ioo 0 ε, t ∉ {t : ℝ | p.IsRoot t} := by
      by_contra h; push_neg at h
      exact hinf (hfin.subset h)
    have ht1 : t < 1 := by linarith [min_le_left (1 / 2 : ℝ) (g 0 / (|g 1 - g 0| + 1))]
    have hle := hgen t ht0 ht1 hroot
    rw [hgaff] at hle
    have htb : t < g 0 / (|g 1 - g 0| + 1) := lt_of_lt_of_le htε (min_le_right _ _)
    have hden : 0 < |g 1 - g 0| + 1 := by positivity
    rw [lt_div_iff₀ hden] at htb
    have : -(t * |g 1 - g 0|) ≤ t * (g 1 - g 0) := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) ht0.le
    nlinarith
  have := hg0
  simp only [hg, zero_smul, add_zero, Split.mix, sub_zero, one_smul, zero_smul, add_zero] at this
  simp only [M0] at this
  linarith

end Brouwer.Split

/-! ### Transfer to simple graphs -/

namespace Brouwer

open Brouwer.Split Brouwer.Riccati

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The split trace inequality** (Kothari–Tudose Lemma 3.3), proved. -/
theorem splitTrace : SplitTrace V := by
  intro H _ K hK hS P hP
  classical
  let κ := {v // v ∈ K}
  let σ := {v // v ∉ K}
  let e : κ ⊕ σ ≃ V := Equiv.sumCompl (· ∈ K)
  let A : Matrix κ σ ℝ := Matrix.of fun i j => if H.Adj i.1 j.1 then 1 else 0
  have hA : Weights A := ⟨fun i j => by simp only [A, of_apply]; split_ifs <;> norm_num,
    fun i j => by simp only [A, of_apply]; split_ifs <;> norm_num⟩
  have hNK : Nr κ = (#K : ℝ) := by simp [Nr, κ]
  have he1 : ∀ i : κ, e (Sum.inl i) = i.1 := fun _ => rfl
  have he2 : ∀ j : σ, e (Sum.inr j) = j.1 := fun _ => rfl
  -- degree decomposition
  have hdeg : ∀ v : V, (H.degree v : ℝ) =
      ∑ i : κ, (if H.Adj v i.1 then 1 else 0) + ∑ j : σ, (if H.Adj v j.1 then 1 else 0) := by
    intro v
    have h1 : (H.degree v : ℝ) = ∑ w : V, (if H.Adj v w then (1 : ℝ) else 0) := by
      rw [Finset.sum_boole, ← H.card_neighborFinset_eq_degree]
      first
        | (congr 2; ext w; simp)
        | simp [SimpleGraph.neighborFinset_eq_filter]
        | simp
    rw [h1, ← e.sum_comp, Fintype.sum_sum_type]
    rfl
  have hlapE : ∀ u v : V, H.lapMatrix ℝ u v =
      (if u = v then (H.degree u : ℝ) else 0) - (if H.Adj u v then 1 else 0) := by
    intro u v
    first
      | rfl
      | simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply,
          SimpleGraph.adjMatrix_apply]
      | (by_cases h : u = v <;> simp [h, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
          SimpleGraph.adjMatrix_apply])
  have hAdjK : ∀ i i' : κ, (if H.Adj i.1 i'.1 then (1 : ℝ) else 0) = if i = i' then 0 else 1 := by
    intro i i'
    by_cases h : i = i'
    · subst h; simp
    · have hne : i.1 ≠ i'.1 := fun h' => h (Subtype.ext h')
      simp [hK i.1 i.2 i'.1 i'.2 hne, h]
  have hAdjS : ∀ j j' : σ, (if H.Adj j.1 j'.1 then (1 : ℝ) else 0) = 0 := by
    intro j j'; simp [hS j.1 j.2 j'.1 j'.2]
  have hneKS : ∀ (i : κ) (j : σ), i.1 ≠ j.1 := fun i j h => j.2 (h ▸ i.2)
  have hsumK : ∀ i : κ, ∑ i' : κ, (if H.Adj i.1 i'.1 then (1 : ℝ) else 0) = Nr κ - 1 := by
    intro i
    have h1 : ∀ i' : κ, (if i = i' then (0 : ℝ) else 1) = 1 - if i = i' then 1 else 0 :=
      fun i' => by split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun i' _ => (hAdjK i i').trans (h1 i')]
    simp [Finset.sum_sub_distrib, Nr]
  have hlap : (H.lapMatrix ℝ).submatrix e e = splitLap A := by
    ext (i | j) (i' | j')
    · rw [submatrix_apply, hlapE, he1, he1]
      by_cases h : i = i'
      · subst h
        have hdK : dK A i = ∑ j : σ, (if H.Adj i.1 j.1 then (1 : ℝ) else 0) := by simp [dK, A]
        rw [hdeg, hsumK]
        simp [splitLap, Jm, hdK, H.irrefl, Matrix.one_apply, Matrix.diagonal_apply]
        try ring
      · have hne : i.1 ≠ i'.1 := fun h' => h (Subtype.ext h')
        simp [splitLap, Jm, hne, h, hK i.1 i.2 i'.1 i'.2 hne, Matrix.one_apply,
          Matrix.diagonal_apply]
    · rw [submatrix_apply, hlapE, he1, he2]
      simp [splitLap, A, hneKS i j']
    · rw [submatrix_apply, hlapE, he2, he1]
      simp [splitLap, A, (hneKS i' j).symm, Function.swap]
      simp only [H.adj_comm]
    · rw [submatrix_apply, hlapE, he2, he2]
      by_cases h : j = j'
      · subst h
        rw [hdeg]
        simp [splitLap, dS, A, hAdjS, H.adj_comm, Matrix.diagonal_apply]
      · have hne : j.1 ≠ j'.1 := fun h' => h (Subtype.ext h')
        simp [splitLap, hne, h, hS j.1 j.2 j'.1 j'.2, Matrix.diagonal_apply]
  -- the projection in block coordinates
  have hP' : IsCenteredProj (P.submatrix e e) := by
    refine ⟨by rw [transpose_submatrix, hP.symm], by rw [submatrix_mul_equiv, hP.idem], ?_⟩
    ext x
    have := congrFun hP.one (e x)
    simp only [mulVec, dotProduct, submatrix_apply, Pi.one_apply, mul_one, Pi.zero_apply] at this ⊢
    rw [← this]
    exact e.sum_comp (fun w => P (e x) w)
  have hT := theoremA hA hP'
  have htr : (P.submatrix e e * (splitLap A - Nr κ • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ))).trace =
      (P * (H.lapMatrix ℝ - (#K : ℝ) • (1 : Matrix V V ℝ))).trace := by
    have hone : ((#K : ℝ) • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ)) =
        ((#K : ℝ) • (1 : Matrix V V ℝ)).submatrix e e := by
      ext u v; simp only [submatrix_apply, Matrix.smul_apply, Matrix.one_apply, e.injective.eq_iff]
    have hsub : (H.lapMatrix ℝ).submatrix e e - ((#K : ℝ) • (1 : Matrix V V ℝ)).submatrix e e =
        (H.lapMatrix ℝ - (#K : ℝ) • (1 : Matrix V V ℝ)).submatrix e e := by
      ext u v; simp only [submatrix_apply, Matrix.sub_apply]
    rw [← hlap, hNK, hone, hsub, submatrix_mul_equiv]
    simp only [Matrix.trace, Matrix.diag, submatrix_apply]
    exact e.sum_comp (fun w => (P * (H.lapMatrix ℝ - (#K : ℝ) • 1)) w w)
  have hwt : wt A = (#((K ×ˢ Kᶜ).filter (fun p => H.Adj p.1 p.2)) : ℝ) := by
    rw [Finset.card_filter, Finset.sum_product]
    simp only [wt, A, of_apply]
    push_cast
    rw [Finset.sum_coe_sort K (fun i => ∑ j : σ, if H.Adj i j.1 then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    first
      | (rw [Finset.sum_subtype Kᶜ (p := fun v => v ∉ K) (fun v => by simp)]; rfl)
      | exact (Finset.sum_subtype Kᶜ (p := fun v => v ∉ K) (fun v => by simp)
          (fun x => if H.Adj i x then (1 : ℝ) else 0)).symm
  rw [← htr, ← hwt]
  exact hT

/-- **Brouwer's Laplacian conjecture**, with no hypotheses: for every simple graph `G` on `V` and
every `k ≤ |V|`, the sum of the `k` largest Laplacian eigenvalues is at most
`|E(G)| + k(k+1)/2`. -/
theorem brouwer : BrouwerIneq V := brouwer_of_splitTrace splitTrace

end Brouwer
