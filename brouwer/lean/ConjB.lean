import Duality
import Cascade
import Mathlib.Algebra.Order.Chebyshev

/-!
# Conjecture B and the cases of Theorem B that rest on `g_k`

Formalization of `paper_simplicial/simplicial_brouwer.tex`, Conjecture `conj:B` and
Theorem `thm:B` (b), (c) and (e) (the paper's (e) is the case `e ≤ kf/2`), from
`brower/directions/06_conjecture_B_general.md` and `10_simplicial_continued.md` §1–2.

Conventions as in `Abebe.lean`: `V` a finite linearly ordered vertex set (here `V : Type`),
`𝓕` a family of `k`-sets, `f = #𝓕`, `laplacian 𝓕 = ∑_{F ∈ 𝓕} b_F b_Fᵀ` indexed by all of
`Finset V`, and `S_t = St 𝓕 t ht = λ₁ + ⋯ + λ_t` (Mathlib's antitone `eigenvalues₀`) for
`t ≤ #(Finset V) = 2^N`.

* `BAt 𝓕 k t` : `S_t ≤ (k-1) f + g_k(t)`; `ConjectureB k` : `BAt 𝓕 k t` for every family of
  `k`-sets on every finite linearly ordered `V` and every `t ≥ 1`.
* `adjPairs 𝓕 = ∑_G C(d_G, 2)` is the paper's `e` (pairs of facets sharing a `(k-1)`-face; two
  distinct `k`-sets share at most one `(k-1)`-face).

Results.
* `St_le_trace` : `S_t ≤ k f`; `B_of_card_le` (Theorem B(c), `f ≤ g_k(t)`).
* `approxB_g` (Theorem `thm:approxB`): `S_t - (k-1) f ≤ g_k(k t) - k t`.
* `cone_bound` : if all facets contain a vertex `v`, `S_t ≤ t + (k-1) f`; `B_cone` (Theorem B(c)).
* `B_union` (Theorem B, last sentence): if `X`, `X'` share no `(k-1)`-face and Conjecture B holds
  for both at all `a ≤ t`, it holds for `X ∪ X'` at `t` (fractional Ky Fan + superadditivity
  of `g_k`).
* `B_of_rank_le` (Theorem B(c), `t ≥ rk L`): **conditional** on `RankTheorem k`
  (Theorem `thm:rank`, `|Y| ≤ g_k(rk ∂_Y)`), which is not proved here.
* `gram_bound` (the second-moment bound of note 06, Lemma 3.1): for `t ≤ f`,
  `S_t ≤ k t + √(t (f - t)/f · 2e)`.
* `B_lt_k`, `B_eq_k`, `B_le_k` (Theorem B(b)): `t ≤ k - 1` (`k ≥ 2`) and `t = k` (`k ≥ 3`).
* `B_sparse` (the paper's Theorem B(e), note 10 Cor 2.3): if `2e ≤ k f` then `BAt 𝓕 k t` for all
  `t`; `B_pseudomanifold`: every ridge in at most two facets.
-/

open Finset Matrix
open scoped FinsetFamily

namespace Simplicial

/-! ### Generic spectral tools -/

section Tools

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exchange lemma with a fractional part: `[0,1]`-weights of total `u + s` against an antitone
sequence give at most `β₀ + ⋯ + β_{u-1} + s β_u`. -/
lemma exchange_frac {n : ℕ} (β W : Fin n → ℝ) (hβ : Antitone β) (hW0 : ∀ j, 0 ≤ W j)
    (hW1 : ∀ j, W j ≤ 1) (u : ℕ) (hu : u < n) (s : ℝ) (hWs : ∑ j, W j = u + s) :
    ∑ j, W j * β j ≤ ∑ i : Fin u, β (Fin.castLE hu.le i) + s * β ⟨u, hu⟩ := by
  set c := β ⟨u, hu⟩ with hc
  have hpt : ∀ j, W j * β j ≤ (if (j : ℕ) < u then β j else 0) +
      c * (W j - if (j : ℕ) < u then 1 else 0) := by
    intro j
    split_ifs with hj
    · have : c ≤ β j := hβ (Fin.le_iff_val_le_val.2 (show (j : ℕ) ≤ u by omega))
      nlinarith [mul_nonneg (sub_nonneg.2 (hW1 j)) (sub_nonneg.2 this)]
    · have : β j ≤ c := hβ (Fin.le_iff_val_le_val.2 (show u ≤ (j : ℕ) by omega))
      nlinarith [mul_nonneg (hW0 j) (sub_nonneg.2 this)]
  have h1 := sum_le_sum fun j (_ : j ∈ univ) => hpt j
  have hS := sum_castLE_eq hu.le β
  have hS1 := sum_castLE_eq hu.le (fun _ => (1 : ℝ))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hS1
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hWs, ← hS, ← hS1] at h1
  linarith

/-- **Fractional Ky Fan bound.** If `0 ≤ xᵀ K x ≤ ‖x‖²` and `tr K = u + s`, then
`tr (K B) ≤ λ₁ + ⋯ + λ_u + s λ_{u+1}`. -/
lemma trace_mul_le_frac {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (K : Matrix ι ι ℝ)
    (hK0 : ∀ x, 0 ≤ qf K x) (hK1 : ∀ x, qf K x ≤ ∑ i, x i ^ 2)
    (u : ℕ) (hu : u < Fintype.card ι) (s : ℝ) (hKt : K.trace = u + s) :
    (K * B).trace ≤ ∑ i : Fin u, hB.eigenvalues₀ (Fin.castLE hu.le i) +
      s * hB.eigenvalues₀ ⟨u, hu⟩ := by
  obtain ⟨hUU, hUU', hBU⟩ := Brouwer.spectral_real hB
  set U : Matrix ι ι ℝ := (hB.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  set W : ι → ℝ := fun m => qf K (fun G => U G m) with hW
  have hWdiag : ∀ m, (Uᵀ * K * U) m m = W m := by
    intro m
    simp only [hW, qf_eq_sum, Matrix.mul_apply, transpose_apply, sum_mul]
    exact sum_comm
  have hW0 : ∀ m, 0 ≤ W m := fun m => hK0 _
  have hW1 : ∀ m, W m ≤ 1 := by
    intro m
    have h := congrFun (congrFun hUU m) m
    rw [Matrix.mul_apply, one_apply_eq] at h
    simp only [transpose_apply] at h
    refine (hK1 _).trans (le_of_eq ?_)
    simp only [sq]; exact h
  have hWsum : ∑ m, W m = u + s := by
    rw [← hKt]
    simp only [← hWdiag]
    change (Uᵀ * K * U).trace = K.trace
    rw [trace_mul_cycle, hUU', Matrix.one_mul]
  have htr : (K * B).trace = ∑ m, W m * hB.eigenvalues m := by
    conv_lhs => rw [hBU]
    rw [show K * (U * diagonal hB.eigenvalues * Uᵀ) = (K * (U * diagonal hB.eigenvalues)) * Uᵀ by
        simp only [Matrix.mul_assoc], trace_mul_comm,
      show Uᵀ * (K * (U * diagonal hB.eigenvalues)) = Uᵀ * K * U * diagonal hB.eigenvalues by
        simp only [Matrix.mul_assoc]]
    simp only [Matrix.trace, Matrix.diag, mul_diagonal, hWdiag]
  set e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _) with he
  have hre : ∑ m, W m * hB.eigenvalues m = ∑ j, W (e j) * hB.eigenvalues₀ j := by
    rw [← Equiv.sum_comp e (fun m => W m * hB.eigenvalues m)]
    exact sum_congr rfl fun j _ => by simp only [he, eigenvalues_equiv]
  have hWs' : ∑ j, W (e j) = u + s := by rw [Equiv.sum_comp e W, hWsum]
  rw [htr, hre]
  exact exchange_frac hB.eigenvalues₀ (fun j => W (e j)) hB.eigenvalues₀_antitone
    (fun j => hW0 _) (fun j => hW1 _) u hu s hWs'

/-- Ky Fan for contractions of integer trace: `tr (K B) ≤ λ₁ + ⋯ + λ_u`. -/
lemma trace_mul_le_topSum0 {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (K : Matrix ι ι ℝ)
    (hK0 : ∀ x, 0 ≤ qf K x) (hK1 : ∀ x, qf K x ≤ ∑ i, x i ^ 2) (u : ℕ)
    (hu : u ≤ Fintype.card ι) (hKt : K.trace = u) :
    (K * B).trace ≤ ∑ i : Fin u, hB.eigenvalues₀ (Fin.castLE hu i) := by
  have := trace_mul_le_topSum hB K hK0 hK1 u hu 0 le_rfl (by rw [hKt, add_zero])
    (∑ j, |hB.eigenvalues₀ j|)
    (fun j => (le_abs_self _).trans (single_le_sum (f := fun j => |hB.eigenvalues₀ j|)
      (fun i _ => abs_nonneg _) (mem_univ j)))
  simpa using this

/-- `S_{u+1} = S_u + λ_{u+1}`. -/
lemma topSum_succ {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (u : ℕ) (hu : u < Fintype.card ι) :
    ∑ i : Fin (u + 1), hA.eigenvalues₀ (Fin.castLE hu i) =
      ∑ i : Fin u, hA.eigenvalues₀ (Fin.castLE hu.le i) + hA.eigenvalues₀ ⟨u, hu⟩ := by
  rw [Fin.sum_univ_castSucc]; rfl

lemma diag01_props (p : ι → Prop) [DecidablePred p] :
    (diagonal fun i => if p i then (1 : ℝ) else 0)ᵀ = diagonal (fun i => if p i then 1 else 0) ∧
    diagonal (fun i => if p i then (1 : ℝ) else 0) * diagonal (fun i => if p i then 1 else 0) =
      diagonal (fun i => if p i then 1 else 0) := by
  refine ⟨diagonal_transpose _, ?_⟩
  rw [diagonal_mul_diagonal]
  congr 1; funext i; split_ifs <;> simp

lemma diag01_conj (p : ι → Prop) [DecidablePred p] (L : Matrix ι ι ℝ)
    (hL : ∀ i j, L i j ≠ 0 → p i ∧ p j) :
    diagonal (fun i => if p i then (1 : ℝ) else 0) * L *
      diagonal (fun i => if p i then 1 else 0) = L := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  by_cases h : L i j = 0
  · simp [h]
  · obtain ⟨hi, hj⟩ := hL i j h
    simp [hi, hj]

/-- For an orthogonal projection `E` and an orthogonal projection `R`, `E R E` is a
contraction with `0 ≤ xᵀ (E R E) x ≤ ‖x‖²`. -/
lemma conj_proj_contraction {E R : Matrix ι ι ℝ} (hEs : Eᵀ = E) (hEi : E * E = E)
    (hRs : Rᵀ = R) (hRi : R * R = R) :
    (∀ x, 0 ≤ qf (E * R * E) x) ∧ (∀ x, qf (E * R * E) x ≤ ∑ i, x i ^ 2) ∧
      0 ≤ (E * R * E).trace := by
  have hc : E * R * E = Eᵀ * R * E := by rw [hEs]
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · rw [hc, qf_conj]; exact qf_proj_nonneg hRs hRi _
  · rw [hc, qf_conj]
    calc qf R (E *ᵥ x) ≤ ∑ i, (E *ᵥ x) i ^ 2 := qf_proj_le hRs hRi _
      _ = qf E x := (qf_proj hEs hEi x).symm
      _ ≤ _ := qf_proj_le hEs hEi x
  · rw [hc, trace_conj]; exact sum_nonneg fun i _ => qf_proj_nonneg hRs hRi _

lemma sqrt_le_of_le_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := by
  rw [← Real.sqrt_sq hy]; exact Real.sqrt_le_sqrt h

/-- **Second-moment bound on the facet side.** Let `M` be positive semidefinite, supported on
`J × J`, with diagonal `k` on `J`. For an orthogonal projection `R` of trace `t ≤ #J`,
`tr (R M) ≤ k t + √(t (#J - t)/#J · ∑_{i ≠ j ∈ J} M_{ij}²)`. -/
theorem trace_mul_le_offdiag (J : Finset ι) (M : Matrix ι ι ℝ) (k : ℝ)
    (hMs : ∀ i j, M i j = M j i) (hM0 : ∀ i j, i ∉ J → M i j = 0) (hdiag : ∀ i ∈ J, M i i = k)
    (hpsd : ∀ x, 0 ≤ qf M x) {R : Matrix ι ι ℝ} (hRs : Rᵀ = R) (hRi : R * R = R) {t : ℕ}
    (hRt : R.trace = t) (htJ : t ≤ #J) :
    (R * M).trace ≤ k * t + √((t : ℝ) * (#J - t) / #J * ∑ i ∈ J, ∑ j ∈ J.erase i, M i j ^ 2) := by
  set E2 := ∑ i ∈ J, ∑ j ∈ J.erase i, M i j ^ 2 with hE2
  have hE2nn : 0 ≤ E2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hRsym : ∀ i j, R i j = R j i := fun i j => by
    have := congrFun (congrFun hRs j) i; rw [transpose_apply] at this; exact this
  have hRii : ∀ i, R i i = ∑ j, R i j ^ 2 := fun i => by
    have := congrFun (congrFun hRi i) i
    rw [Matrix.mul_apply] at this
    rw [← this]; exact sum_congr rfl fun j _ => by rw [sq, hRsym j i]
  have hRii0 : ∀ i, 0 ≤ R i i := fun i => by rw [hRii]; exact sum_nonneg fun _ _ => sq_nonneg _
  have hM0' : ∀ i j, j ∉ J → M i j = 0 := fun i j hj => by rw [hMs]; exact hM0 j i hj
  -- trace formulas
  have htr : (R * M).trace = ∑ i ∈ J, ∑ j ∈ J, R i j * M i j := by
    have hrow : ∀ i, (R * M) i i = if i ∈ J then ∑ j ∈ J, R i j * M i j else 0 := by
      intro i
      rw [Matrix.mul_apply]
      split_ifs with hi
      · refine (sum_subset (subset_univ J) (f := fun j => R i j * M j i)
          (fun j _ hj => by simp only [hM0 j i hj, mul_zero])).symm.trans ?_
        exact sum_congr rfl fun j _ => by rw [hMs j i]
      · exact sum_eq_zero fun j _ => by rw [hM0' j i hi, mul_zero]
    rw [Matrix.trace]; simp only [Matrix.diag, hrow]; rw [sum_ite_mem, univ_inter]
  have htrM : M.trace = k * #J := by
    have : M.trace = ∑ i ∈ J, M i i :=
      (sum_subset (subset_univ J) (f := fun i => M i i) (fun i _ hi => hM0 i i hi)).symm
    rw [this, sum_congr rfl hdiag, sum_const, nsmul_eq_mul, mul_comm]
  have hle_tr : (R * M).trace ≤ k * #J := by
    obtain ⟨hQs, hQi⟩ := one_sub_proj hRs hRi
    have h0 : 0 ≤ ((1 - R) * M).trace := by
      have e : ((1 - R) * M).trace = ((1 - R)ᵀ * M * (1 - R)).trace :=
        calc ((1 - R) * M).trace = (((1 - R) * (1 - R)) * M).trace := by rw [hQi]
          _ = ((1 - R) * ((1 - R) * M)).trace := by rw [Matrix.mul_assoc]
          _ = (((1 - R) * M) * (1 - R)).trace := trace_mul_comm _ _
          _ = ((1 - R)ᵀ * M * (1 - R)).trace := by rw [hQs]
      rw [e, trace_conj]; exact sum_nonneg fun i _ => hpsd _
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, htrM] at h0
    linarith
  -- the diagonal mass `τ`
  set τ := ∑ i ∈ J, R i i with hτ
  have hτ0 : 0 ≤ τ := sum_nonneg fun i _ => hRii0 i
  have hτt : τ ≤ t := by
    rw [← hRt]; exact sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun i _ _ => hRii0 i)
  set off := ∑ i ∈ J, ∑ j ∈ J.erase i, R i j * M i j with hoff
  have htr' : (R * M).trace = k * τ + off := by
    rw [htr, hoff, hτ, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← add_sum_erase J _ hi, hdiag i hi]; ring
  have hRJ : ∀ i, ∑ j ∈ J, R i j ^ 2 ≤ R i i := fun i => by
    rw [hRii i]; exact sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun j _ _ => sq_nonneg _)
  set offR := ∑ i ∈ J, ∑ j ∈ J.erase i, R i j ^ 2 with hoffR
  have hoffR_le : offR ≤ τ - ∑ i ∈ J, R i i ^ 2 := by
    have : ∀ i ∈ J, ∑ j ∈ J.erase i, R i j ^ 2 = ∑ j ∈ J, R i j ^ 2 - R i i ^ 2 :=
      fun i hi => by rw [← add_sum_erase J _ hi]; ring
    rw [hoffR, sum_congr rfl this, sum_sub_distrib, hτ]
    linarith [sum_le_sum fun i (_ : i ∈ J) => hRJ i]
  have hCS1 : τ ^ 2 ≤ #J * ∑ i ∈ J, R i i ^ 2 := sq_sum_le_card_mul_sum_sq
  have hCS2 : off ≤ √offR * √E2 := by
    have := Real.sum_mul_le_sqrt_mul_sqrt (J.sigma fun i => J.erase i) (fun p => R p.1 p.2)
      (fun p => M p.1 p.2)
    simpa only [sum_sigma] using this
  have hsq0 : 0 ≤ √((t : ℝ) * (#J - t) / #J * E2) := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le htJ with heq | hlt
  · have : (t : ℝ) = #J := by exact_mod_cast heq
    rw [this]
    have := Real.sqrt_nonneg ((#J : ℝ) * (#J - #J) / #J * E2)
    linarith
  · set f : ℝ := (#J : ℝ) with hf
    have hft : (t : ℝ) < f := by rw [hf]; exact_mod_cast hlt
    have hτf : τ < f := lt_of_le_of_lt hτt hft
    have hf0 : 0 < f := lt_of_le_of_lt hτ0 hτf
    set a := ((t : ℝ) - τ) / (f - τ) with ha
    have hfτ : 0 < f - τ := by linarith
    have ha0 : 0 ≤ a := div_nonneg (by linarith) hfτ.le
    have ha1 : a ≤ 1 := (div_le_one hfτ).2 (by linarith)
    have hka : a * (f - τ) = t - τ := div_mul_cancel₀ _ hfτ.ne'
    -- step 1: `tr (R M) ≤ k t + (1 - a) off`
    have hstep1 : (R * M).trace ≤ k * t + (1 - a) * off := by
      have hm := mul_le_mul_of_nonneg_left hle_tr ha0
      calc (R * M).trace = (1 - a) * (k * τ + off) + a * (R * M).trace := by rw [← htr']; ring
        _ ≤ (1 - a) * (k * τ + off) + a * (k * f) := by linarith
        _ = k * t + (1 - a) * off := by linear_combination k * hka
    -- step 2: `(1 - a) off ≤ √(t (f - t)/f) √E2`
    have hτsq : τ ^ 2 / f ≤ ∑ i ∈ J, R i i ^ 2 := by rw [div_le_iff₀ hf0]; linarith
    have hfmt : f - t = (1 - a) * (f - τ) := by linear_combination hka
    have hta : (1 - a) * τ ≤ t := by nlinarith
    have hsq : (1 - a) ^ 2 * offR ≤ t * (f - t) / f := by
      have h1 : (1 - a) ^ 2 * offR ≤ (1 - a) ^ 2 * (τ - τ ^ 2 / f) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      have h2 : (1 - a) ^ 2 * (τ - τ ^ 2 / f) = (1 - a) * τ * (f - t) / f := by
        rw [hfmt]; field_simp
      have h3 : (1 - a) * τ * (f - t) / f ≤ t * (f - t) / f :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hta (by linarith)) hf0.le
      linarith
    have hsqrt : (1 - a) * √offR ≤ √(t * (f - t) / f) := by
      have e : (1 - a) * √offR = √((1 - a) ^ 2 * offR) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
      rw [e]; exact Real.sqrt_le_sqrt hsq
    have hstep2 : (1 - a) * off ≤ √(t * (f - t) / f * E2) := by
      rw [Real.sqrt_mul (by positivity)]
      calc (1 - a) * off ≤ (1 - a) * (√offR * √E2) :=
            mul_le_mul_of_nonneg_left hCS2 (by linarith)
        _ = ((1 - a) * √offR) * √E2 := by ring
        _ ≤ √(t * (f - t) / f) * √E2 := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
    linarith

end Tools

/-! ### Conjecture B -/

section Main

variable {V : Type} [Fintype V] [LinearOrder V]

/-- `S_t = λ₁ + ⋯ + λ_t` for the Laplacian of `𝓕` (for `t ≤ #(Finset V)`). -/
noncomputable def St (𝓕 : Finset (Finset V)) (t : ℕ) (ht : t ≤ Fintype.card (Finset V)) : ℝ :=
  ∑ i : Fin t, (laplacian_isHermitian 𝓕).eigenvalues₀ (Fin.castLE ht i)

/-- Conjecture B for the family `𝓕` at `t`: `S_t ≤ (k-1) f + g_k(t)`. -/
def BAt (𝓕 : Finset (Finset V)) (k t : ℕ) : Prop :=
  ∀ ht : t ≤ Fintype.card (Finset V), St 𝓕 t ht ≤ ((k : ℝ) - 1) * #𝓕 + Cascade.g k t

/-- **Conjecture B** (`conj:B`): for every pure `(k-1)`-dimensional complex and every `t ≥ 1`,
`S_t ≤ (k-1) f + g_k(t)`. -/
def ConjectureB (k : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = k) → ∀ t, 1 ≤ t → BAt 𝓕 k t

/-- The paper's `e`: the number of (unordered) pairs of facets sharing a `(k-1)`-face,
`e = ∑_G C(d_G, 2)`. -/
noncomputable def adjPairs (𝓕 : Finset (Finset V)) : ℕ := ∑ G : Finset V, (ridgeDeg 𝓕 G).choose 2

variable {𝓕 : Finset (Finset V)} {k : ℕ}

lemma St_zero (ht : 0 ≤ Fintype.card (Finset V)) : St 𝓕 0 ht = 0 := by simp [St]

lemma BAt_zero (hk : 1 ≤ k) : BAt 𝓕 k 0 := by
  intro ht
  rw [St_zero]
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have : (0 : ℝ) ≤ ((k : ℝ) - 1) * #𝓕 := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have : (0 : ℝ) ≤ Cascade.g k 0 := Nat.cast_nonneg _
  linarith

lemma sum_ridgeDeg (h𝓕 : ∀ F ∈ 𝓕, #F = k) : ∑ G, (ridgeDeg 𝓕 G : ℝ) = k * #𝓕 := by
  simp only [ridgeDeg_eq_sum]
  rw [sum_comm]
  simp only [sum_ind]
  rw [sum_congr rfl fun F hF => by rw [h𝓕 F hF], sum_const, nsmul_eq_mul, mul_comm]

lemma sum_ridgeDeg_nat (h𝓕 : ∀ F ∈ 𝓕, #F = k) : ∑ G, ridgeDeg 𝓕 G = k * #𝓕 := by
  have := sum_ridgeDeg h𝓕
  exact_mod_cast this

/-- `S_t ≤ tr L = k f`. -/
theorem St_le_trace (h𝓕 : ∀ F ∈ 𝓕, #F = k) (hk : 1 ≤ k) (t : ℕ)
    (ht : t ≤ Fintype.card (Finset V)) : St 𝓕 t ht ≤ k * #𝓕 := by
  have h := weighted_gershgorin k h𝓕 hk (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one) 0
    le_rfl (fun F _ => by simp) t ht
  simp only [zero_mul, sum_const_zero, mul_zero, sub_zero, one_mul, zero_add] at h
  rw [sum_ridgeDeg h𝓕] at h
  exact h

/-- **Theorem B(c), `f ≤ g_k(t)`.** -/
theorem B_of_card_le (h𝓕 : ∀ F ∈ 𝓕, #F = k) (hk : 1 ≤ k) (t : ℕ)
    (hf : #𝓕 ≤ Cascade.g k t) : BAt 𝓕 k t := by
  intro ht
  have h1 := St_le_trace h𝓕 hk t ht
  have h2 : (#𝓕 : ℝ) ≤ Cascade.g k t := by exact_mod_cast hf
  have e : ((k : ℝ) - 1) * #𝓕 = k * #𝓕 - #𝓕 := by ring
  linarith

/-- **Theorem `thm:approxB` in `g_k` form**: `S_t - (k-1) f ≤ KK_k(k t) = g_k(k t) - k t`
(`approxB_shadow` and Kruskal–Katona in the form `Cascade.card_le_g_sub`). -/
theorem approxB_g (h𝓕 : ∀ F ∈ 𝓕, #F = k) (hk : 2 ≤ k) (t : ℕ)
    (ht : t ≤ Fintype.card (Finset V)) :
    St 𝓕 t ht - ((k : ℝ) - 1) * #𝓕 ≤ ((Cascade.g k (k * t) - k * t : ℕ) : ℝ) := by
  obtain ⟨D, hD, hsh, hle⟩ := approxB_shadow k h𝓕 (by omega) t ht
  have h1 := Cascade.card_le_g_sub hk (k * t) D (fun s hs => h𝓕 s (hD hs)) hsh
  have h2 : ((#D : ℕ) : ℝ) ≤ ((Cascade.g k (k * t) - k * t : ℕ) : ℝ) := by exact_mod_cast h1
  unfold St
  linarith

/-! #### Cones -/

lemma cone_filter (v : V) {F : Finset V} (hv : v ∈ F) (hF : #F = k) :
    (F.powersetCard (k - 1)).filter (fun G => ¬ v ∈ G) = {F.erase v} := by
  ext G
  simp only [mem_filter, mem_powersetCard, mem_singleton]
  constructor
  · rintro ⟨⟨hGF, hGc⟩, hvG⟩
    have : G ⊆ F.erase v := fun x hx => mem_erase.2 ⟨fun h => hvG (h ▸ hx), hGF hx⟩
    exact eq_of_subset_of_card_le this (by rw [card_erase_of_mem hv, hGc, hF])
  · rintro rfl
    exact ⟨⟨erase_subset _ _, by rw [card_erase_of_mem hv, hF]⟩, notMem_erase v F⟩

lemma ridgeDeg_erase_le (v : V) (hcone : ∀ F ∈ 𝓕, v ∈ F) {F : Finset V} (hv : v ∈ F) :
    ridgeDeg 𝓕 (F.erase v) ≤ 1 := by
  have key : ∀ A ∈ 𝓕, IsCofacet (F.erase v) A → A = F := by
    intro A hA hc
    have hsub : F ⊆ A := by
      intro x hx
      by_cases hxv : x = v
      · subst hxv; exact hcone A hA
      · exact hc.1 (mem_erase.2 ⟨hxv, hx⟩)
    have hcA := hc.2
    rw [card_erase_of_mem hv] at hcA
    have : 0 < #F := card_pos.2 ⟨v, hv⟩
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  unfold ridgeDeg
  rw [card_le_one]
  intro A hA B hB
  rw [mem_filter] at hA hB
  rw [key A hA.1 hA.2, key B hB.1 hB.2]

/-- **Cones.** If every facet contains the vertex `v`, then `S_t ≤ t + (k-1) f`. -/
theorem cone_bound (h𝓕 : ∀ F ∈ 𝓕, #F = k) (hk : 1 ≤ k) (v : V) (hcone : ∀ F ∈ 𝓕, v ∈ F)
    (t : ℕ) (ht : t ≤ Fintype.card (Finset V)) : St 𝓕 t ht ≤ t + ((k : ℝ) - 1) * #𝓕 := by
  set w : Finset V → ℝ := fun G => if v ∈ G then 0 else 1 with hw
  have hw01 : ∀ G, 0 ≤ w G ∧ w G ≤ 1 := fun G => by simp only [hw]; split_ifs <;> norm_num
  have hpc : ∀ F ∈ 𝓕, ∑ G ∈ F.powersetCard (k - 1), w G * (ridgeDeg 𝓕 G : ℝ) =
      ridgeDeg 𝓕 (F.erase v) := by
    intro F hF
    simp only [hw, ite_mul, zero_mul, one_mul]
    rw [sum_ite, sum_const_zero, zero_add, cone_filter v (hcone F hF) (h𝓕 F hF), sum_singleton]
  have h := weighted_gershgorin k h𝓕 hk w (fun G => (hw01 G).1) (fun G => (hw01 G).2) 1
    zero_le_one (fun F hF => by
      rw [hpc F hF]; exact_mod_cast ridgeDeg_erase_le v hcone (hcone F hF)) t ht
  -- `∑_G (1 - w_G) d_G = (k-1) f`
  have hrest : ∑ G, (1 - w G) * (ridgeDeg 𝓕 G : ℝ) = ((k : ℝ) - 1) * #𝓕 := by
    have hwsum : ∑ G, w G * (ridgeDeg 𝓕 G : ℝ) = #𝓕 := by
      simp only [ridgeDeg_eq_sum, mul_sum]
      rw [sum_comm]
      rw [sum_congr rfl fun F hF => ?_, sum_const, nsmul_eq_mul, mul_one]
      calc ∑ G, w G * ind G F = ∑ G, ind G F * w G := sum_congr rfl fun G _ => mul_comm _ _
        _ = ∑ G ∈ F.powersetCard (k - 1), w G := sum_ind_mul (h𝓕 F hF) hk w
        _ = 1 := by
          simp only [hw]
          rw [sum_ite, sum_const_zero, zero_add, cone_filter v (hcone F hF) (h𝓕 F hF),
            sum_const, card_singleton, one_smul]
    simp only [sub_mul, one_mul, sum_sub_distrib, hwsum, sum_ridgeDeg h𝓕]
  rw [hrest] at h
  unfold St
  linarith

/-- **Theorem B(c), cones.** -/
theorem B_cone (h𝓕 : ∀ F ∈ 𝓕, #F = k) (hk : 2 ≤ k) (v : V) (hcone : ∀ F ∈ 𝓕, v ∈ F)
    (t : ℕ) : BAt 𝓕 k t := by
  intro ht
  have h1 := cone_bound h𝓕 (by omega) v hcone t ht
  have h2 : (t : ℝ) ≤ Cascade.g k t := by exact_mod_cast Cascade.self_le_g hk t
  linarith

/-! #### `t ≥ rk L`, conditional on Theorem `thm:rank` -/

/-- **Theorem `thm:rank`** (stated, not proved here): every family `Y` of `k`-subsets of `Fin n`
satisfies `|Y| ≤ g_k(rk {b_S : S ∈ Y})`, the rank being that of the boundary matrix `bdryMat Y`
(whose nonzero columns are the `b_S`). This is literally the same proposition as `RankBound k`
in `RankForm.lean`. -/
def RankTheorem (k : ℕ) : Prop :=
  ∀ (n : ℕ) (Y : Finset (Finset (Fin n))), (∀ S ∈ Y, #S = k) → #Y ≤ Cascade.g k (bdryMat Y).rank

lemma rank_laplacian (𝓕 : Finset (Finset V)) : (laplacian 𝓕).rank = (bdryMat 𝓕).rank := by
  rw [laplacian_eq_bdryMat, Matrix.rank_self_mul_transpose]

/-- Boundary coefficients are invariant under an order-preserving relabelling. -/
lemma bdry_map {W : Type*} [Fintype W] [LinearOrder W] (f : V ↪ W)
    (hf : ∀ a b, f a < f b ↔ a < b) (F G : Finset V) :
    bdry (F.map f) (G.map f) = bdry F G := by
  have hc : IsCofacet (G.map f) (F.map f) ↔ IsCofacet G F := by
    simp only [IsCofacet, map_subset_map, card_map]
  unfold bdry
  by_cases h : IsCofacet G F
  · rw [if_pos (hc.2 h), if_pos h, ← map_sdiff, sum_map]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [filter_map, card_map]
    congr 1
    exact filter_congr fun a _ => by simp [hf]
  · rw [if_neg (mt hc.1 h), if_neg h]

/-- The rank of the boundary matrix is invariant under an order isomorphism of vertex sets. -/
lemma rank_bdryMat_map {W : Type*} [Fintype W] [LinearOrder W] (e : V ≃o W)
    (Y : Finset (Finset V)) :
    (bdryMat (Y.map e.toEquiv.finsetCongr.toEmbedding)).rank = (bdryMat Y).rank := by
  set φ : Finset V ≃ Finset W := e.toEquiv.finsetCongr with hφ
  have hφF : ∀ F, φ F = F.map e.toEquiv.toEmbedding := fun F => Equiv.finsetCongr_apply _ _
  have hmon : ∀ a b, e.toEquiv.toEmbedding a < e.toEquiv.toEmbedding b ↔ a < b :=
    fun a b => e.lt_iff_lt
  have hM : bdryMat (Y.map φ.toEmbedding) = (bdryMat Y).submatrix φ.symm φ.symm := by
    ext H K
    obtain ⟨G, rfl⟩ := φ.surjective H
    obtain ⟨F, rfl⟩ := φ.surjective K
    simp only [submatrix_apply, Equiv.symm_apply_apply, bdryMat, of_apply]
    have hmem : φ F ∈ Y.map φ.toEmbedding ↔ F ∈ Y := by
      rw [mem_map]
      exact ⟨fun ⟨F', hF', h⟩ => φ.injective h ▸ hF', fun h => ⟨F, h, rfl⟩⟩
    by_cases hF : F ∈ Y
    · rw [if_pos (hmem.2 hF), if_pos hF, hφF, hφF, bdry_map _ hmon]
    · rw [if_neg (mt hmem.1 hF), if_neg hF]
  rw [hM, Matrix.rank_submatrix]

/-- **Theorem B(c), `t ≥ rk L`**, conditional on `RankTheorem k` (Theorem `thm:rank`). -/
theorem B_of_rank_le (hk : 2 ≤ k) (hrank : RankTheorem k) (h𝓕 : ∀ F ∈ 𝓕, #F = k) (t : ℕ)
    (ht : (laplacian 𝓕).rank ≤ t) : BAt 𝓕 k t := by
  refine B_of_card_le h𝓕 (by omega) t ?_
  set e : V ≃o Fin (Fintype.card V) := (Fintype.orderIsoFinOfCardEq V rfl).symm
  set Y := 𝓕.map e.toEquiv.finsetCongr.toEmbedding
  have hY : ∀ S ∈ Y, #S = k := by
    intro S hS
    obtain ⟨F, hF, rfl⟩ := mem_map.1 hS
    simp only [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, card_map, h𝓕 F hF]
  have h1 := hrank _ Y hY
  rw [rank_bdryMat_map, card_map, ← rank_laplacian] at h1
  exact h1.trans (Cascade.g_mono hk ht)

/-! #### Unions of complexes without common `(k-1)`-faces -/

lemma laplacian_support (X : Finset (Finset V)) {G G' : Finset V} (h : laplacian X G G' ≠ 0) :
    G ∈ ∂ X ∧ G' ∈ ∂ X := by
  rw [laplacian_apply] at h
  obtain ⟨F, hF, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  have h1 := cofacet_of_b_ne_zero bdry_isBoundaryLike (left_ne_zero_of_mul hne)
  have h2 := cofacet_of_b_ne_zero bdry_isBoundaryLike (right_ne_zero_of_mul hne)
  exact ⟨mem_shadow_iff_exists_mem_card_add_one.2 ⟨F, hF, h1.1, h1.2.symm⟩,
    mem_shadow_iff_exists_mem_card_add_one.2 ⟨F, hF, h2.1, h2.2.symm⟩⟩

/-- **Unions (Theorem B, last sentence).** If `X` and `X'` share no `(k-1)`-face and
Conjecture B holds for `X` and for `X'` at every `a ≤ t`, then it holds for `X ∪ X'` at `t`. -/
theorem B_union (hk : 2 ≤ k) {X X' : Finset (Finset V)} (hX : ∀ F ∈ X, #F = k)
    (hdisj : ∀ G ∈ ∂ X, G ∉ ∂ X') (t : ℕ)
    (hBX : ∀ a ≤ t, BAt X k a) (hBX' : ∀ a ≤ t, BAt X' k a) : BAt (X ∪ X') k t := by
  intro ht
  have hXX : Disjoint X X' := by
    rw [disjoint_left]
    intro F hF hF'
    obtain ⟨x, hx⟩ : F.Nonempty := by rw [← card_pos, hX F hF]; omega
    exact hdisj _ (erase_mem_shadow hF hx) (erase_mem_shadow hF' hx)
  have hL : laplacian (X ∪ X') = laplacian X + laplacian X' := by
    rw [laplacian_eq_sum, laplacian_eq_sum, laplacian_eq_sum, sum_union hXX]
  set E : Matrix (Finset V) (Finset V) ℝ := diagonal fun G => if G ∈ ∂ X then 1 else 0 with hE
  set E' : Matrix (Finset V) (Finset V) ℝ :=
    diagonal fun G => if G ∉ ∂ X then 1 else 0 with hE'
  obtain ⟨hEs, hEi⟩ := diag01_props (ι := Finset V) (· ∈ ∂ X)
  obtain ⟨hE's, hE'i⟩ := diag01_props (ι := Finset V) (· ∉ ∂ X)
  have hEE' : E + E' = 1 := by
    ext G G'
    rw [hE, hE', Matrix.add_apply, diagonal_apply, diagonal_apply]
    by_cases h1 : G = G'
    · subst h1; rw [one_apply_eq]; by_cases h2 : G ∈ ∂ X <;> simp [h2]
    · rw [one_apply_ne h1]; simp [h1]
  have hLX : E * laplacian X * E = laplacian X :=
    diag01_conj (· ∈ ∂ X) _ fun G G' h => laplacian_support X h
  have hLX' : E' * laplacian X' * E' = laplacian X' :=
    diag01_conj (· ∉ ∂ X) _ fun G G' h => by
      obtain ⟨h1, h2⟩ := laplacian_support X' h
      exact ⟨fun h => hdisj G h h1, fun h => hdisj G' h h2⟩
  have hcard : ((#(X ∪ X') : ℕ) : ℝ) = #X + #X' := by
    rw [card_union_of_disjoint hXX]; push_cast; rfl
  unfold St
  refine sum_eigenvalues₀_le (laplacian_isHermitian (X ∪ X')) t ht _ fun R hRs hRi hRt => ?_
  rw [hL, Matrix.mul_add, trace_add, hcard]
  have hK1 : (R * laplacian X).trace = (E * R * E * laplacian X).trace := by
    conv_lhs => rw [← hLX]
    rw [show R * (E * laplacian X * E) = (R * E * laplacian X) * E by
        simp only [Matrix.mul_assoc], trace_mul_comm,
      show E * (R * E * laplacian X) = E * R * E * laplacian X by simp only [Matrix.mul_assoc]]
  have hK2 : (R * laplacian X').trace = (E' * R * E' * laplacian X').trace := by
    conv_lhs => rw [← hLX']
    rw [show R * (E' * laplacian X' * E') = (R * E' * laplacian X') * E' by
        simp only [Matrix.mul_assoc], trace_mul_comm,
      show E' * (R * E' * laplacian X') = E' * R * E' * laplacian X' by
        simp only [Matrix.mul_assoc]]
  rw [hK1, hK2]
  obtain ⟨hK10, hK11, hα0⟩ := conj_proj_contraction hEs hEi hRs hRi
  obtain ⟨hK20, hK21, hβ0⟩ := conj_proj_contraction hE's hE'i hRs hRi
  have hsumtr : (E * R * E).trace + (E' * R * E').trace = t := by
    have h1 : (E * R * E).trace = (E * R).trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hEi]
    have h2 : (E' * R * E').trace = (E' * R).trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hE'i]
    rw [h1, h2, ← trace_add, ← Matrix.add_mul, hEE', Matrix.one_mul, hRt]
  set α := (E * R * E).trace with hα
  set u := ⌊α⌋₊ with hu
  have hu1 : (u : ℝ) ≤ α := Nat.floor_le hα0
  have hu2 : α < u + 1 := Nat.lt_floor_add_one α
  have hαt : α ≤ t := by linarith
  have hut : u ≤ t := by exact_mod_cast hu1.trans hαt
  have hgsup : ∀ a b, a + b = t → (Cascade.g k a : ℝ) + Cascade.g k b ≤ Cascade.g k t := by
    intro a b hab
    have := Cascade.g_superadd hk a b
    rw [hab] at this
    exact_mod_cast this
  set f : ℝ := (#X : ℝ)
  set f' : ℝ := (#X' : ℝ)
  rcases eq_or_lt_of_le hu1 with hs | hs
  · -- `α = u` is an integer
    have hK2t : (E' * R * E').trace = ((t - u : ℕ) : ℝ) := by
      rw [Nat.cast_sub hut]; linarith
    have hK1t : (E * R * E).trace = u := hs.symm
    have h1 := trace_mul_le_topSum0 (laplacian_isHermitian X) _ hK10 hK11 u (hut.trans ht) hK1t
    have h2 := trace_mul_le_topSum0 (laplacian_isHermitian X') _ hK20 hK21 (t - u)
      ((Nat.sub_le t u).trans ht) hK2t
    have b1 := hBX u hut (hut.trans ht)
    have b2 := hBX' (t - u) (Nat.sub_le t u) ((Nat.sub_le t u).trans ht)
    have hg := hgsup u (t - u) (by omega)
    unfold St at b1 b2
    linarith
  · -- fractional case `u < α < u + 1`
    set s := α - u with hsdef
    have hs0 : 0 < s := by linarith
    have hs1 : s < 1 := by linarith
    have hut' : u < t := by
      have : (u : ℝ) < t := lt_of_lt_of_le hs hαt
      exact_mod_cast this
    have hu_lt : u < Fintype.card (Finset V) := lt_of_lt_of_le hut' ht
    set u' := t - u - 1 with hu'
    have hu'_lt : u' < Fintype.card (Finset V) := by omega
    have hK1t : (E * R * E).trace = u + s := by rw [hsdef]; ring
    have hK2t : (E' * R * E').trace = u' + (1 - s) := by
      have : ((t - u - 1 : ℕ) : ℝ) = t - u - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hut]; ring
      rw [hu', this]; linarith
    have h1 := trace_mul_le_frac (laplacian_isHermitian X) _ hK10 hK11 u hu_lt s hK1t
    have h2 := trace_mul_le_frac (laplacian_isHermitian X') _ hK20 hK21 u' hu'_lt (1 - s) hK2t
    have b1 := hBX u hut hu_lt.le
    have b1' := hBX (u + 1) (by omega) hu_lt
    have b2 := hBX' u' (by omega) hu'_lt.le
    have b2' := hBX' (u' + 1) (by omega) hu'_lt
    unfold St at b1 b1' b2 b2'
    rw [topSum_succ] at b1' b2'
    have hg1 := hgsup u (u' + 1) (by omega)
    have hg2 := hgsup (u + 1) u' (by omega)
    set S1 := ∑ i : Fin u, (laplacian_isHermitian X).eigenvalues₀ (Fin.castLE hu_lt.le i)
    set l1 := (laplacian_isHermitian X).eigenvalues₀ ⟨u, hu_lt⟩
    set S2 := ∑ i : Fin u', (laplacian_isHermitian X').eigenvalues₀ (Fin.castLE hu'_lt.le i)
    set l2 := (laplacian_isHermitian X').eigenvalues₀ ⟨u', hu'_lt⟩
    have p1 := mul_le_mul_of_nonneg_left b1 (by linarith : (0 : ℝ) ≤ 1 - s)
    have p2 := mul_le_mul_of_nonneg_left b1' hs0.le
    have p3 := mul_le_mul_of_nonneg_left b2 hs0.le
    have p4 := mul_le_mul_of_nonneg_left b2' (by linarith : (0 : ℝ) ≤ 1 - s)
    have p5 := mul_le_mul_of_nonneg_left hg1 (by linarith : (0 : ℝ) ≤ 1 - s)
    have p6 := mul_le_mul_of_nonneg_left hg2 hs0.le
    nlinarith

/-! #### The second-moment (Gram) bound -/

lemma gram_apply' (F F' : Finset V) :
    ((bdryMat 𝓕)ᵀ * bdryMat 𝓕) F F' = ∑ G, bdryMat 𝓕 G F * bdryMat 𝓕 G F' := by
  simp only [Matrix.mul_apply, transpose_apply]

lemma bdryMat_of_notMem {F : Finset V} (hF : F ∉ 𝓕) (G : Finset V) : bdryMat 𝓕 G F = 0 := by
  simp [bdryMat, hF]

lemma bdryMat_of_mem {F : Finset V} (hF : F ∈ 𝓕) (G : Finset V) : bdryMat 𝓕 G F = bdry F G := by
  simp [bdryMat, hF]

lemma gram_of_mem {F F' : Finset V} (hF : F ∈ 𝓕) (hF' : F' ∈ 𝓕) :
    ((bdryMat 𝓕)ᵀ * bdryMat 𝓕) F F' = ∑ G, bdry F G * bdry F' G := by
  rw [gram_apply']
  exact sum_congr rfl fun G _ => by rw [bdryMat_of_mem hF, bdryMat_of_mem hF']

lemma atMostOne_gram {F F' : Finset V} (hne : F ≠ F') :
    ∀ G ∈ (univ : Finset (Finset V)), ∀ G' ∈ (univ : Finset (Finset V)),
      bdry F G * bdry F' G ≠ 0 → bdry F G' * bdry F' G' ≠ 0 → G = G' := by
  have hb := (bdry_isBoundaryLike : IsBoundaryLike (bdry : Finset V → Finset V → ℝ))
  intro G _ G' _ h1 h2
  by_contra hGG
  exact hne ((cofacet_union (cofacet_of_b_ne_zero hb (left_ne_zero_of_mul h1))
    (cofacet_of_b_ne_zero hb (left_ne_zero_of_mul h2)) hGG).trans
    (cofacet_union (cofacet_of_b_ne_zero hb (right_ne_zero_of_mul h1))
    (cofacet_of_b_ne_zero hb (right_ne_zero_of_mul h2)) hGG).symm)

lemma gram_sq {F F' : Finset V} (hF : F ∈ 𝓕) (hF' : F' ∈ 𝓕) (hne : F ≠ F') :
    (((bdryMat 𝓕)ᵀ * bdryMat 𝓕) F F') ^ 2 = ∑ G, ind G F * ind G F' := by
  rw [gram_of_mem hF hF', sq_sum_of_atMostOne (atMostOne_gram hne)]
  exact sum_congr rfl fun G _ => by
    rw [mul_pow, bdry_isBoundaryLike F G, bdry_isBoundaryLike F' G]

/-- `∑_{F ≠ F'} ⟨b_F, b_{F'}⟩² = 2e`. -/
lemma offdiag_gram_sq (𝓕 : Finset (Finset V)) :
    ∑ F ∈ 𝓕, ∑ F' ∈ 𝓕.erase F, (((bdryMat 𝓕)ᵀ * bdryMat 𝓕) F F') ^ 2 =
      2 * (adjPairs 𝓕 : ℝ) := by
  have h1 : ∀ F ∈ 𝓕, ∑ F' ∈ 𝓕.erase F, (((bdryMat 𝓕)ᵀ * bdryMat 𝓕) F F') ^ 2 =
      ∑ G, ind G F * ((ridgeDeg 𝓕 G : ℝ) - ind G F) := by
    intro F hF
    rw [sum_congr rfl fun F' hF' => gram_sq hF (mem_of_mem_erase hF') (ne_of_mem_erase hF').symm,
      sum_comm]
    refine sum_congr rfl fun G _ => ?_
    rw [← mul_sum, sum_erase_eq_sub hF, ridgeDeg_eq_sum]
  rw [sum_congr rfl h1, sum_comm]
  unfold adjPairs
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun G _ => ?_
  rw [Nat.cast_choose_two]
  have : ∑ F ∈ 𝓕, ind G F * ((ridgeDeg 𝓕 G : ℝ) - ind G F) =
      (ridgeDeg 𝓕 G : ℝ) * ridgeDeg 𝓕 G - ridgeDeg 𝓕 G := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ind_mul_self, ← ridgeDeg_eq_sum]
  rw [this]; ring

/-- `2e ≤ f (f - 1)`. -/
lemma two_adjPairs_le (𝓕 : Finset (Finset V)) :
    2 * (adjPairs 𝓕 : ℝ) ≤ #𝓕 * ((#𝓕 : ℝ) - 1) := by
  rw [← offdiag_gram_sq]
  calc ∑ F ∈ 𝓕, ∑ F' ∈ 𝓕.erase F, (((bdryMat 𝓕)ᵀ * bdryMat 𝓕) F F') ^ 2
      ≤ ∑ F ∈ 𝓕, ∑ F' ∈ 𝓕.erase F, (1 : ℝ) := by
        refine sum_le_sum fun F hF => sum_le_sum fun F' hF' => ?_
        rw [gram_of_mem hF (mem_of_mem_erase hF'), sq_le_one_iff_abs_le_one]
        exact abs_gram_le_one bdry_isBoundaryLike (ne_of_mem_erase hF').symm
    _ = #𝓕 * ((#𝓕 : ℝ) - 1) := by
        rw [sum_congr rfl fun F hF => by rw [sum_const, card_erase_of_mem hF, nsmul_eq_mul,
          mul_one, Nat.cast_sub (card_pos.2 ⟨F, hF⟩), Nat.cast_one], sum_const, nsmul_eq_mul]

/-- **The Gram bound** (note 06 Lemma 3.1 / note 10 (1.1)): for `t ≤ f`,
`S_t ≤ k t + √(t (f - t)/f · 2e)`. -/
theorem gram_bound (h𝓕 : ∀ F ∈ 𝓕, #F = k) (t : ℕ) (ht : t ≤ Fintype.card (Finset V))
    (htf : t ≤ #𝓕) :
    St 𝓕 t ht ≤ k * t + √((t : ℝ) * (#𝓕 - t) / #𝓕 * (2 * adjPairs 𝓕)) := by
  unfold St
  rw [topSum_laplacian_eq_gram]
  refine sum_eigenvalues₀_le _ t ht _ fun R hRs hRi hRt => ?_
  have hMs : ∀ F F', ((bdryMat 𝓕)ᵀ * bdryMat 𝓕) F F' = ((bdryMat 𝓕)ᵀ * bdryMat 𝓕) F' F :=
    fun F F' => by simp only [gram_apply', mul_comm]
  have hM0 : ∀ F F', F ∉ 𝓕 → ((bdryMat 𝓕)ᵀ * bdryMat 𝓕) F F' = 0 := fun F F' hF => by
    rw [gram_apply']; exact sum_eq_zero fun G _ => by rw [bdryMat_of_notMem hF, zero_mul]
  have hdiag : ∀ F ∈ 𝓕, ((bdryMat 𝓕)ᵀ * bdryMat 𝓕) F F = k := fun F hF => by
    rw [gram_of_mem hF hF]
    simp only [b_mul_self bdry_isBoundaryLike, sum_ind, h𝓕 F hF]
  have hpsd : ∀ x, 0 ≤ qf ((bdryMat 𝓕)ᵀ * bdryMat 𝓕) x := fun x => by
    rw [show (bdryMat 𝓕)ᵀ * bdryMat 𝓕 = (bdryMat 𝓕)ᵀ * 1 * bdryMat 𝓕 by rw [Matrix.mul_one],
      qf_conj, qf_one]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have := trace_mul_le_offdiag 𝓕 _ (k : ℝ) hMs hM0 hdiag hpsd hRs hRi hRt htf
  rwa [offdiag_gram_sq] at this

/-! #### Theorem B(b): `t ≤ k` -/

/-- **Theorem B(b), `t ≤ k - 1`** (any `k ≥ 2`). -/
theorem B_lt_k (h𝓕 : ∀ F ∈ 𝓕, #F = k) (hk : 2 ≤ k) {t : ℕ} (htk : t ≤ k - 1) : BAt 𝓕 k t := by
  by_cases hf : #𝓕 ≤ Cascade.g k t
  · exact B_of_card_le h𝓕 (by omega) t hf
  intro ht
  rw [Cascade.g_eq_self hk htk] at hf ⊢
  push_neg at hf
  have h1 := gram_bound h𝓕 t ht hf.le
  have h2 := two_adjPairs_le 𝓕
  set f : ℝ := (#𝓕 : ℝ) with hfdef
  have hft : (t : ℝ) + 1 ≤ f := by rw [hfdef]; exact_mod_cast hf
  have hf0 : 0 < f := by have : (0 : ℝ) ≤ t := Nat.cast_nonneg _; linarith
  have hK : (t : ℝ) ≤ k - 1 := by
    have : t ≤ k - 1 := htk
    have h' : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [← h']; exact_mod_cast this
  have hK1 : (1 : ℝ) ≤ k - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  -- the argument of the square root is at most `t (f - t)(f - 1)`
  have harg : (t : ℝ) * (f - t) / f * (2 * adjPairs 𝓕) ≤ t * (f - t) * (f - 1) := by
    have hx : 0 ≤ (t : ℝ) * (f - t) / f := div_nonneg (mul_nonneg ht0 (by linarith)) hf0.le
    calc (t : ℝ) * (f - t) / f * (2 * adjPairs 𝓕) ≤ t * (f - t) / f * (f * (f - 1)) :=
          mul_le_mul_of_nonneg_left h2 hx
      _ = t * (f - t) * (f - 1) := by field_simp
  have hsq : √((t : ℝ) * (f - t) / f * (2 * adjPairs 𝓕)) ≤ ((k : ℝ) - 1) * (f - t) := by
    refine (Real.sqrt_le_sqrt harg).trans (sqrt_le_of_le_sq (by nlinarith) ?_)
    -- `t (f-t)(f-1) ≤ (k-1)² (f-t)²`
    set x := f - (t : ℝ) with hx
    set K := (k : ℝ) - 1 with hKdef
    have hx1 : 1 ≤ x := by linarith
    have e1 : (t : ℝ) * (x + t - 1) ≤ K * (x + K - 1) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hK) (by linarith : (0 : ℝ) ≤ x + K + t - 1)]
    have e2 : K * (x + K - 1) ≤ K * K * x := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ K - 1) (by linarith : (0 : ℝ) ≤ x - 1)]
    have e3 : (t : ℝ) * x * (x + t - 1) ≤ K * K * x * x := by nlinarith
    have : f - 1 = x + t - 1 := by rw [hx]; ring
    rw [this]
    nlinarith
  have e : ((k : ℝ) - 1) * f + t = k * t + (k - 1) * (f - t) := by ring
  linarith

/-- **Theorem B(b), `t = k`** (`k ≥ 3`). -/
theorem B_eq_k (h𝓕 : ∀ F ∈ 𝓕, #F = k) (hk : 3 ≤ k) : BAt 𝓕 k k := by
  by_cases hf : #𝓕 ≤ Cascade.g k k
  · exact B_of_card_le h𝓕 (by omega) k hf
  intro ht
  rw [Cascade.g_self (by omega)] at hf ⊢
  push_neg at hf
  have h1 := gram_bound h𝓕 k ht (by omega)
  have h2 := two_adjPairs_le 𝓕
  set f : ℝ := (#𝓕 : ℝ) with hfdef
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hfk : (k : ℝ) + 2 ≤ f := by rw [hfdef]; exact_mod_cast hf
  have hf0 : 0 < f := by linarith
  have harg : (k : ℝ) * (f - k) / f * (2 * adjPairs 𝓕) ≤ k * (f - k) * (f - 1) := by
    have hx : 0 ≤ (k : ℝ) * (f - k) / f := div_nonneg (mul_nonneg (by linarith) (by linarith)) hf0.le
    calc (k : ℝ) * (f - k) / f * (2 * adjPairs 𝓕) ≤ k * (f - k) / f * (f * (f - 1)) :=
          mul_le_mul_of_nonneg_left h2 hx
      _ = k * (f - k) * (f - 1) := by field_simp
  have hsq : √((k : ℝ) * (f - k) / f * (2 * adjPairs 𝓕)) ≤ ((k : ℝ) - 1) * (f - k) + 1 := by
    refine (Real.sqrt_le_sqrt harg).trans (sqrt_le_of_le_sq (by nlinarith) ?_)
    set y := f - k - 2 with hy
    set m := (k : ℝ) - 3 with hm
    have hy0 : 0 ≤ y := by linarith
    have hm0 : 0 ≤ m := by linarith
    have key : (((k : ℝ) - 1) * (f - k) + 1) ^ 2 - k * (f - k) * (f - 1) =
        (2 * m ^ 2 + 6 * m + 1) + y * (3 * m ^ 2 + 9 * m + 2) + y ^ 2 * (m ^ 2 + 3 * m + 1) := by
      rw [hy, hm]; ring
    have : 0 ≤ (2 * m ^ 2 + 6 * m + 1) + y * (3 * m ^ 2 + 9 * m + 2) +
        y ^ 2 * (m ^ 2 + 3 * m + 1) := by positivity
    linarith
  have e : ((k : ℝ) - 1) * f + (k + 1) = k * k + ((k - 1) * (f - k) + 1) := by ring
  push_cast
  linarith

/-- **Theorem B(b)**: Conjecture B holds for `t ≤ k` when `k ≥ 3`. -/
theorem B_le_k (h𝓕 : ∀ F ∈ 𝓕, #F = k) (hk : 3 ≤ k) {t : ℕ} (htk : t ≤ k) : BAt 𝓕 k t := by
  rcases eq_or_lt_of_le htk with rfl | hlt
  · exact B_eq_k h𝓕 hk
  · exact B_lt_k h𝓕 (by omega) (by omega)

/-! #### Theorem B(e): `e ≤ k f / 2`, pseudomanifolds -/

/-- **Theorem B(e)** (note 10 Theorem 2.2 + Corollary 2.3): if `2e ≤ k f` then Conjecture B holds
for `𝓕` at every `t` (`k ≥ 2`). -/
theorem B_sparse (h𝓕 : ∀ F ∈ 𝓕, #F = k) (hk : 2 ≤ k) (he : 2 * adjPairs 𝓕 ≤ k * #𝓕) (t : ℕ) :
    BAt 𝓕 k t := by
  rcases Nat.lt_or_ge t k with htk | htk
  · exact B_lt_k h𝓕 hk (by omega)
  by_cases hf : #𝓕 ≤ Cascade.g k t
  · exact B_of_card_le h𝓕 (by omega) t hf
  intro ht
  push_neg at hf
  have hlow := Cascade.KK_low hk htk
  have hgadd := Cascade.g_eq_add hk t
  set K := Cascade.kkv (k - 1) t with hKdef
  rw [hgadd, Nat.add_sub_cancel_left] at hlow
  rw [hgadd] at hf ⊢
  have h1 := gram_bound h𝓕 t ht (by omega)
  set f : ℝ := (#𝓕 : ℝ) with hfdef
  have he' : 2 * (adjPairs 𝓕 : ℝ) ≤ k * f := by rw [hfdef]; exact_mod_cast he
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hfK : (t : ℝ) + K + 1 ≤ f := by rw [hfdef]; exact_mod_cast hf
  have hlow' : (t : ℝ) + 2 ≤ k * K + k := by exact_mod_cast hlow
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hf0 : 0 < f := by linarith
  set y : ℝ := K + 1 with hy
  set x : ℝ := f - t with hx
  have hxy : y ≤ x := by linarith
  have harg : (t : ℝ) * (f - t) / f * (2 * adjPairs 𝓕) ≤ k * t * x := by
    have hx0 : 0 ≤ (t : ℝ) * (f - t) / f := div_nonneg (mul_nonneg ht0 (by linarith)) hf0.le
    calc (t : ℝ) * (f - t) / f * (2 * adjPairs 𝓕) ≤ t * (f - t) / f * (k * f) :=
          mul_le_mul_of_nonneg_left he' hx0
      _ = k * t * x := by rw [hx]; field_simp
  have hsq : √((t : ℝ) * (f - t) / f * (2 * adjPairs 𝓕)) ≤ ((k : ℝ) - 1) * x + y - 1 := by
    refine (Real.sqrt_le_sqrt harg).trans (sqrt_le_of_le_sq (by nlinarith) ?_)
    set z := x - y with hz
    have hz0 : 0 ≤ z := by linarith
    have hty : (t : ℝ) ≤ k * y - 2 := by rw [hy]; linarith
    have e1 : (k : ℝ) * t * x ≤ k * (k * y - 2) * x := by
      have : 0 ≤ (k : ℝ) * x := by nlinarith
      nlinarith
    have key : (((k : ℝ) - 1) * x + y - 1) ^ 2 - k * (k * y - 2) * x =
        1 + z * (y * (k ^ 2 - 2 * k) + 2) + ((k : ℝ) - 1) ^ 2 * z ^ 2 := by
      rw [hz]; ring
    have hy1 : (1 : ℝ) ≤ y := by rw [hy]; linarith
    have : 0 ≤ 1 + z * (y * ((k : ℝ) ^ 2 - 2 * k) + 2) + ((k : ℝ) - 1) ^ 2 * z ^ 2 := by
      have : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 2 * k := by nlinarith
      positivity
    linarith
  push_cast
  have e : ((k : ℝ) - 1) * f + (t + K) = k * t + (((k : ℝ) - 1) * x + y - 1) := by
    rw [hx, hy]; ring
  linarith

lemma two_adjPairs_le_of_pm (h𝓕 : ∀ F ∈ 𝓕, #F = k) (hpm : ∀ G, ridgeDeg 𝓕 G ≤ 2) :
    2 * adjPairs 𝓕 ≤ k * #𝓕 := by
  rw [← sum_ridgeDeg_nat h𝓕, adjPairs, mul_sum]
  refine sum_le_sum fun G _ => ?_
  have := hpm G
  interval_cases (ridgeDeg 𝓕 G) <;> simp

/-- **Pseudomanifolds** (Theorem B(e)): if every `(k-1)`-face lies in at most two facets, then
Conjecture B holds for `𝓕` at every `t`. -/
theorem B_pseudomanifold (h𝓕 : ∀ F ∈ 𝓕, #F = k) (hk : 2 ≤ k) (hpm : ∀ G, ridgeDeg 𝓕 G ≤ 2)
    (t : ℕ) : BAt 𝓕 k t :=
  B_sparse h𝓕 hk (two_adjPairs_le_of_pm h𝓕 hpm) t

end Main

end Simplicial
