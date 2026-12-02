import Mathlib

/-!
# Lemma `lem:opt` (the optimisation lemma)

Formalisation of Lemma `lem:opt` of `round58/global/note.tex` (section
"An optimisation lemma").

The two versions of `μ'` in the paper (`μ' = μ` and `μ' = max(μ, 9/50)`) are both
instances of `μ' = max(μ, c)` with `0 ≤ c ≤ 9/50` (take `c = 0`, resp. `c = 9/50`,
and note `μ ≥ 0`). We prove the lemma for every such `c`.
-/

namespace Sylvester

/-- `Ξ` of Lemma `lem:opt`, as a function of `ε₀`, `μ'`, `a`, `b`. -/
noncomputable def Xi (ε₀ m a b : ℝ) : ℝ :=
  min (m / 2 + min a b / 2)
    (max m (max (2 / 3 * m + max a b / 3) ((1 / 2 + ε₀) * m + (1 / 4 - ε₀ / 2) * (a + b))))

/-- The claimed bound `θ* = 29/100 - (341/2500) ε₀`. -/
noncomputable def thetaStar (ε₀ : ℝ) : ℝ := 29 / 100 - 341 / 2500 * ε₀

/-- `θ* ≥ 0.2831` for `ε₀ ≤ 1/20` (stated in the proof of `lem:opt`). -/
theorem thetaStar_ge (ε₀ : ℝ) (hε' : ε₀ ≤ 1 / 20) : 2831 / 10000 ≤ thetaStar ε₀ := by
  unfold thetaStar; linarith

/-- The lemma on the line `b = (2 - 2a)/3`, in the form
`Φ ≤ θ*` or `Ψ₁, Ψ₂, Ψ₄ ≤ θ*`. -/
theorem opt_on_line (ε₀ a c : ℝ) (hε : 0 < ε₀) (hε' : ε₀ ≤ 1 / 20)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 9 / 50) :
    let b := (2 - 2 * a) / 3
    let m := max (9 / 8 * a * b) c
    m / 2 + min a b / 2 ≤ thetaStar ε₀ ∨
      (m ≤ thetaStar ε₀ ∧ 2 / 3 * m + max a b / 3 ≤ thetaStar ε₀ ∧
        (1 / 2 + ε₀) * m + (1 / 4 - ε₀ / 2) * (a + b) ≤ thetaStar ε₀) := by
  intro b m
  have hb : b = (2 - 2 * a) / 3 := rfl
  have hθ : thetaStar ε₀ = 29 / 100 - 341 / 2500 * ε₀ := rfl
  have hμ : 9 / 8 * a * b = 3 / 4 * a * (1 - a) := by rw [hb]; ring
  have hμle : 9 / 8 * a * b ≤ 3 / 16 := by rw [hμ]; nlinarith [sq_nonneg (a - 1 / 2)]
  have hm_le : m ≤ 3 / 16 := max_le hμle (by linarith)
  have hm_ge : 9 / 8 * a * b ≤ m := le_max_left _ _
  have hm_c : c ≤ m := le_max_right _ _
  have hc0 : 0 ≤ m := le_trans hc hm_c
  have hm316 : m ≤ thetaStar ε₀ := by rw [hθ]; linarith
  rcases le_total a (2 / 5) with h4 | h4
  · -- Case `a ≤ 0.4`: here `μ ≤ 9/50`, so `μ' ≤ 9/50`.
    have hmin : min a b = a := min_eq_left (by rw [hb]; linarith)
    have hmax : max a b = b := max_eq_right (by rw [hb]; linarith)
    have hμ' : 9 / 8 * a * b ≤ 9 / 50 := by
      rw [hμ]; nlinarith [mul_nonneg (sub_nonneg.2 h4) (by linarith : (0:ℝ) ≤ 3 / 5 - a)]
    have hm : m ≤ 9 / 50 := max_le hμ' hc'
    rw [hmin, hmax]
    by_cases hΦ : 9 / 100 + a / 2 ≤ thetaStar ε₀
    · left; linarith
    · right
      rw [not_le] at hΦ
      rw [hθ] at hΦ
      refine ⟨hm316, ?_, ?_⟩
      · rw [hθ, hb]; linarith
      · have h1 : (1 / 2 + ε₀) * m ≤ (1 / 2 + ε₀) * (9 / 50) :=
          mul_le_mul_of_nonneg_left hm (by linarith)
        have h2 : (1 / 4 - ε₀ / 2) * (a + b) ≤ (1 / 4 - ε₀ / 2) * (4 / 5) :=
          mul_le_mul_of_nonneg_left (by rw [hb]; linarith) (by linarith)
        rw [hθ]; linarith
  · -- Case `a ≥ 0.4`.
    have hmin : min a b = b := min_eq_right (by rw [hb]; linarith)
    have hmax : max a b = a := max_eq_left (by rw [hb]; linarith)
    rw [hmin, hmax]
    rcases le_total a (3 / 5) with h6 | h6
    · -- `0.4 ≤ a ≤ 0.6`: `μ ≥ 9/50 ≥ c`, so `μ' = μ`.
      have hμ' : 9 / 50 ≤ 9 / 8 * a * b := by
        rw [hμ]; nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h6)]
      have hm : m = 9 / 8 * a * b := max_eq_left (le_trans hc' hμ')
      rw [hm, hμ]
      by_cases hx : 66 / 125 * ε₀ ≤ a - 2 / 5
      · left
        rw [hθ, hb]; nlinarith [sq_nonneg (a - 2 / 5)]
      · right
        rw [not_le] at hx
        refine ⟨by rw [← hμ, ← hm]; exact hm316, ?_, ?_⟩
        · rw [hθ]; nlinarith [sq_nonneg (a - 1 / 2)]
        · have hx0 : 0 ≤ a - 2 / 5 := by linarith
          have e1 : 0 ≤ ε₀ * (a - 2 / 5) := mul_nonneg hε.le hx0
          have e2 : 0 ≤ ε₀ * (a - 2 / 5) ^ 2 := mul_nonneg hε.le (sq_nonneg _)
          rw [hθ, hb]; nlinarith [sq_nonneg (a - 2 / 5)]
    · -- `a ≥ 0.6`: `Φ < 0.23`.
      left
      rw [hθ, hb]; linarith

/-- **Lemma `lem:opt`**, general form: for any floor `0 ≤ c ≤ 9/50` and
`μ' = max(μ, c)`, `Ξ ≤ 29/100 - (341/2500) ε₀`. -/
theorem lem_opt_general (ε₀ a b c : ℝ) (hε : 0 < ε₀) (hε' : ε₀ ≤ 1 / 20)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 2 * a + 3 * b ≤ 2) (hc : 0 ≤ c) (hc' : c ≤ 9 / 50) :
    Xi ε₀ (max (9 / 8 * a * b) c) a b ≤ thetaStar ε₀ := by
  -- Monotonicity: replace `b` by `b' = (2 - 2a)/3 ≥ b`.
  set b' := (2 - 2 * a) / 3 with hb'
  have hbb : b ≤ b' := by rw [hb']; linarith
  have ha1 : a ≤ 1 := by linarith
  have hk : 0 ≤ 1 / 4 - ε₀ / 2 := by linarith
  have hmono : Xi ε₀ (max (9 / 8 * a * b) c) a b ≤ Xi ε₀ (max (9 / 8 * a * b') c) a b' := by
    unfold Xi
    have hmu : max (9 / 8 * a * b) c ≤ max (9 / 8 * a * b') c := by gcongr
    have h4 : (1 / 4 - ε₀ / 2) * (a + b) ≤ (1 / 4 - ε₀ / 2) * (a + b') :=
      mul_le_mul_of_nonneg_left (by linarith) hk
    have h4' : (1 / 2 + ε₀) * max (9 / 8 * a * b) c ≤ (1 / 2 + ε₀) * max (9 / 8 * a * b') c :=
      mul_le_mul_of_nonneg_left hmu (by linarith)
    have hmn : min a b ≤ min a b' := min_le_min le_rfl hbb
    have hmx : max a b ≤ max a b' := max_le_max le_rfl hbb
    apply min_le_min
    · linarith
    · apply max_le_max hmu
      apply max_le_max
      · linarith
      · linarith
  refine le_trans hmono ?_
  rcases opt_on_line ε₀ a c hε hε' ha ha1 hc hc' with h | ⟨h1, h2, h4⟩
  · exact min_le_of_left_le h
  · exact min_le_of_right_le (max_le h1 (max_le h2 h4))

/-- **Lemma `lem:opt`, version `μ' = μ`** (used in the proof of Theorem f). -/
theorem lem_opt (ε₀ a b : ℝ) (hε : 0 < ε₀) (hε' : ε₀ ≤ 1 / 20)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 2 * a + 3 * b ≤ 2) :
    Xi ε₀ (9 / 8 * a * b) a b ≤ 29 / 100 - 341 / 2500 * ε₀ := by
  have h := lem_opt_general ε₀ a b 0 hε hε' ha hb hab le_rfl (by norm_num)
  rwa [max_eq_left (by positivity)] at h

/-- **Lemma `lem:opt`, floor version `μ' = max(μ, 9/50)`** (used in the proof of Theorem Q). -/
theorem lem_opt_floor (ε₀ a b : ℝ) (hε : 0 < ε₀) (hε' : ε₀ ≤ 1 / 20)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 2 * a + 3 * b ≤ 2) :
    Xi ε₀ (max (9 / 8 * a * b) (9 / 50)) a b ≤ 29 / 100 - 341 / 2500 * ε₀ :=
  lem_opt_general ε₀ a b (9 / 50) hε hε' ha hb hab (by norm_num) le_rfl

/-- `Ξ` is sub-homogeneous under enlarging `μ'`: if `0 ≤ m' ≤ s·m` with `s ≥ 1` and
`a, b ≥ 0`, then `Ξ(m') ≤ s·Ξ(m)`. This is how the factors `(1+δ)` (Theorem Q:
`μ' = max((9/8)(1+δ)ab, 9/50)`) and `(1+δ)^2` (Theorem f) are pulled out of `Ξ`. -/
theorem Xi_scale (ε₀ m m' a b s : ℝ) (hε : 0 < ε₀) (hε' : ε₀ ≤ 1 / 20)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm' : m' ≤ s * m) (hs : 1 ≤ s) :
    Xi ε₀ m' a b ≤ s * Xi ε₀ m a b := by
  unfold Xi
  have hs0 : 0 ≤ s := by linarith
  have hmin0 : 0 ≤ min a b := le_min ha hb
  have hmax0 : 0 ≤ max a b := le_trans ha (le_max_left _ _)
  have hmin : min a b ≤ s * min a b := le_mul_of_one_le_left hmin0 hs
  have hmax : max a b ≤ s * max a b := le_mul_of_one_le_left hmax0 hs
  have hab : a + b ≤ s * (a + b) := le_mul_of_one_le_left (by linarith) hs
  have hk : 0 ≤ 1 / 4 - ε₀ / 2 := by linarith
  have h4a : (1 / 2 + ε₀) * m' ≤ (1 / 2 + ε₀) * (s * m) :=
    mul_le_mul_of_nonneg_left hm' (by linarith)
  have h4b : (1 / 4 - ε₀ / 2) * (a + b) ≤ (1 / 4 - ε₀ / 2) * (s * (a + b)) :=
    mul_le_mul_of_nonneg_left hab hk
  rw [mul_min_of_nonneg _ _ hs0, mul_max_of_nonneg _ _ hs0, mul_max_of_nonneg _ _ hs0]
  apply min_le_min
  · linarith
  · apply max_le_max hm'
    apply max_le_max
    · linarith
    · nlinarith

/-- Theorem Q form: with `μ' = max((9/8)(1+δ)ab, 9/50)`, `Ξ ≤ (1+δ)·θ*`. -/
theorem lem_opt_floor_delta (ε₀ δ a b : ℝ) (hε : 0 < ε₀) (hε' : ε₀ ≤ 1 / 20) (hδ : 0 ≤ δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 2 * a + 3 * b ≤ 2) :
    Xi ε₀ (max (9 / 8 * (1 + δ) * a * b) (9 / 50)) a b ≤ (1 + δ) * thetaStar ε₀ := by
  have hμ0 : 0 ≤ 9 / 8 * a * b := by positivity
  have hm : max (9 / 8 * (1 + δ) * a * b) (9 / 50) ≤ (1 + δ) * max (9 / 8 * a * b) (9 / 50) := by
    rw [mul_max_of_nonneg _ _ (by linarith)]
    apply max_le_max
    · exact le_of_eq (by ring)
    · linarith
  refine le_trans (Xi_scale ε₀ _ _ a b (1 + δ) hε hε' ha hb hm (by linarith)) ?_
  exact mul_le_mul_of_nonneg_left (lem_opt_general ε₀ a b (9 / 50) hε hε' ha hb hab (by norm_num) le_rfl) (by linarith)

end Sylvester
