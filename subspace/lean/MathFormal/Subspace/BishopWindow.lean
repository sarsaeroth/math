import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.GCD
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# [CGMU] Lemma 4.2 with the sign statement

For a convergent `a/q` of `α` with next denominator `Q` (so `|qα - a| < 1/Q`, `gcd(a, q) = 1`),
`ε ∈ (0, 1/4)` and `ε⁻² q² log q ≤ n ≤ ε² Q / q`, put

  `Lₙ(t) = ∑_{j<n} (1 + log {t + jα})`,  `L(x) = ∑_{ℓ<q} (1 + log ((x + ℓ)/q))`.

If `2ε < {qt} < 1 - 2ε` and `|L({qt})| > 8ε log q`, then `Lₙ(t)` and `Lₙ(t - nα)` both have the sign
of `L({qt})` and modulus `> ε (n/q) log q`.
-/

open Finset Real

namespace MathFormal.Subspace.Bishop

/-- `∑_{i<n} (1 + log {t + (j₀ + i) α})`; `Lₙ(t) = Lsum α t 0 n`, `Lₙ(t - nα) = Lsum α t (-n) n`. -/
noncomputable def Lsum (α t : ℝ) (j₀ : ℤ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (1 + log (Int.fract (t + ((j₀ + i : ℤ) : ℝ) * α)))

/-- The periodized function `L(x) = ∑_{ℓ<q} (1 + log ((x + ℓ)/q))`. -/
noncomputable def Lq (q : ℕ) (x : ℝ) : ℝ := ∑ ℓ ∈ range q, (1 + log ((x + ℓ) / q))

/-- `|log x - log y| ≤ |x - y| / min x y`. -/
theorem abs_log_sub_log_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |log x - log y| ≤ |x - y| / min x y := by
  have hm : 0 < min x y := lt_min hx hy
  rw [abs_le]
  constructor
  · have h := log_le_sub_one_of_pos (div_pos hy hx)
    rw [log_div hy.ne' hx.ne'] at h
    have : (y / x - 1) = (y - x) / x := by field_simp
    rw [this] at h
    have h2 : (y - x) / x ≤ |x - y| / min x y := by
      rw [abs_sub_comm]
      exact (div_le_div_of_nonneg_left (abs_nonneg _) hm (min_le_left _ _)).trans'
        (div_le_div_of_nonneg_right (le_abs_self _) hx.le)
    linarith
  · have h := log_le_sub_one_of_pos (div_pos hx hy)
    rw [log_div hx.ne' hy.ne'] at h
    have : (x / y - 1) = (x - y) / y := by field_simp
    rw [this] at h
    have h2 : (x - y) / y ≤ |x - y| / min x y :=
      (div_le_div_of_nonneg_left (abs_nonneg _) hm (min_le_right _ _)).trans'
        (div_le_div_of_nonneg_right (le_abs_self _) hy.le)
    linarith

/-- The fractional part of `t + j a / q`. -/
theorem fract_add_mul_div (q : ℕ) (hq : 0 < q) (a j : ℤ) (t : ℝ) :
    Int.fract (t + (j : ℝ) * a / q) =
      ((((⌊(q : ℝ) * t⌋ + j * a) % (q : ℤ) : ℤ) : ℝ) + Int.fract ((q : ℝ) * t)) / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set N : ℤ := ⌊(q : ℝ) * t⌋ + j * a
  set φ := Int.fract ((q : ℝ) * t)
  have hφ0 : 0 ≤ φ := Int.fract_nonneg _
  have hφ1 : φ < 1 := Int.fract_lt_one _
  have hr0 : 0 ≤ N % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq.ne')
  have hr1 : N % (q : ℤ) < q := Int.emod_lt_of_pos _ (by exact_mod_cast hq)
  have hr1' : ((N % (q : ℤ) : ℤ) : ℝ) + 1 ≤ q := by exact_mod_cast hr1
  rw [Int.fract_eq_iff]
  refine ⟨by positivity, ?_, N / (q : ℤ), ?_⟩
  · rw [div_lt_one hq']; linarith
  · have hdiv : (N : ℝ) = ((N % (q : ℤ) : ℤ) : ℝ) + q * ((N / (q : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (Int.emod_add_mul_ediv N q).symm
    have hqt : (q : ℝ) * t = (⌊(q : ℝ) * t⌋ : ℝ) + φ := (Int.floor_add_fract _).symm
    have hN : (N : ℝ) = (⌊(q : ℝ) * t⌋ : ℝ) + j * a := by push_cast [N]; ring
    field_simp
    linarith

section Pert

variable (α : ℝ) (a : ℤ) (q Q : ℕ) (hq : 2 ≤ q) (hQ : 0 < Q) (happ : |(q : ℝ) * α - a| < 1 / Q)
  (ε : ℝ) (hε : 0 < ε) (hε4 : ε < 1 / 4) (n : ℕ) (hnQ : (n : ℝ) ≤ ε ^ 2 * Q / q)
  (t : ℝ) (ht1 : 2 * ε < Int.fract ((q : ℝ) * t)) (ht2 : Int.fract ((q : ℝ) * t) < 1 - 2 * ε)

include hq ht1 ht2 in
theorem fract_rat_bounds (j : ℤ) :
    2 * ε / q < Int.fract (t + (j : ℝ) * a / q) ∧
      Int.fract (t + (j : ℝ) * a / q) < 1 - 2 * ε / q := by
  have hq0 : 0 < q := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  rw [fract_add_mul_div q hq0 a j t]
  set r := (⌊(q : ℝ) * t⌋ + j * a) % (q : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hq0.ne')
  have hr1 : r < q := Int.emod_lt_of_pos _ (by exact_mod_cast hq0)
  have hr0' : (0 : ℝ) ≤ r := by exact_mod_cast hr0
  have hr1' : (r : ℝ) + 1 ≤ q := by exact_mod_cast hr1
  constructor
  · rw [div_lt_div_iff_of_pos_right hq']; linarith
  · rw [div_lt_iff₀ hq', sub_mul, div_mul_cancel₀ _ hq'.ne']; linarith

include hq hQ happ hε hnQ ht1 ht2 in
/-- **Step (b).** For `|j| ≤ n`, `{t + jα}` is at least `ε/q` and its logarithm is within `ε/q` of
`log {t + ja/q}`. -/
theorem pert (j : ℤ) (hj : |(j : ℝ)| ≤ n) :
    ε / q ≤ Int.fract (t + j * α) ∧
      |log (Int.fract (t + j * α)) - log (Int.fract (t + (j : ℝ) * a / q))| ≤ ε / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  obtain ⟨hu1, hu2⟩ := fract_rat_bounds a q hq ε t ht1 ht2 j
  set u := Int.fract (t + (j : ℝ) * a / q)
  set d := (j : ℝ) * (α - a / q)
  -- size of the perturbation
  have hd : |d| ≤ ε ^ 2 / q ^ 2 := by
    have h1 : |α - a / q| ≤ 1 / (q * Q) := by
      have : α - a / q = ((q : ℝ) * α - a) / q := by field_simp
      rw [this, abs_div, abs_of_pos hq', div_le_iff₀ hq']
      have : 1 / ((q : ℝ) * Q) * q = 1 / Q := by field_simp
      rw [this]; exact happ.le
    calc |d| = |(j : ℝ)| * |α - a / q| := abs_mul _ _
      _ ≤ n * (1 / (q * Q)) := mul_le_mul hj h1 (abs_nonneg _) (by positivity)
      _ ≤ ε ^ 2 * Q / q * (1 / (q * Q)) := by gcongr
      _ = ε ^ 2 / q ^ 2 := by field_simp
  have hsmall : ε ^ 2 / q ^ 2 ≤ ε / q - 0 := by
    rw [sub_zero, div_le_div_iff₀ (by positivity) hq']
    have h1 : ε ≤ q := by linarith
    have h2 : ε * ε ≤ ε * q := mul_le_mul_of_nonneg_left h1 hε.le
    nlinarith
  have hεq : ε / q < 2 * ε / q := by
    rw [div_lt_div_iff_of_pos_right hq']; linarith
  have hd' := abs_le.mp hd
  -- `{t + jα} = u + d`
  have hfr : Int.fract (t + j * α) = u + d := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith, ?_, ⌊t + (j : ℝ) * a / q⌋, ?_⟩
    · have : 2 * ε / q ≤ 1 := by
        rw [div_le_one hq']; linarith
      linarith
    · have := Int.floor_add_fract (t + (j : ℝ) * a / q)
      have e : d = (j : ℝ) * α - (j : ℝ) * a / q := by simp only [d]; ring
      rw [e]
      simp only [u] at this ⊢
      linarith
  rw [hfr]
  have h2e : 2 * ε / q = 2 * (ε / q) := by ring
  have hud : ε / q ≤ u + d := by linarith
  refine ⟨hud, ?_⟩
  have hu0 : 0 < u := by linarith [div_pos hε hq']
  have hud0 : 0 < u + d := by linarith [div_pos hε hq']
  calc |log (u + d) - log u| ≤ |u + d - u| / min (u + d) u := abs_log_sub_log_le hud0 hu0
    _ ≤ (ε ^ 2 / q ^ 2) / (ε / q) := by
        rw [add_sub_cancel_left]
        exact div_le_div₀ (by positivity) hd (by positivity) (le_min hud (by linarith))
    _ = ε / q := by field_simp

end Pert

/-- `j ↦ (N₀ + j a) mod q` permutes a complete residue system when `gcd(a, q) = 1`. -/
theorem sum_perm_mod (q : ℕ) (hq : 0 < q) (a : ℤ) (hcop : Int.gcd a q = 1) (N₀ : ℤ)
    (g : ℤ → ℝ) : ∑ i ∈ range q, g ((N₀ + (i : ℤ) * a) % (q : ℤ)) = ∑ ℓ ∈ range q, g ℓ := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  set f : ∀ i ∈ range q, ℕ := fun i _ => ((N₀ + (i : ℤ) * a) % (q : ℤ)).toNat
  have hnn : ∀ i : ℕ, 0 ≤ (N₀ + (i : ℤ) * a) % (q : ℤ) := fun i => Int.emod_nonneg _ hq'.ne'
  have hlt : ∀ i : ℕ, (N₀ + (i : ℤ) * a) % (q : ℤ) < q := fun i => Int.emod_lt_of_pos _ hq'
  have hf : ∀ i hi, f i hi ∈ range q := by
    intro i _
    rw [mem_range]
    simp only [f]
    have := hlt i
    have h0 := hnn i
    omega
  have hinj : ∀ i₁ i₂ h₁ h₂, f i₁ h₁ = f i₂ h₂ → i₁ = i₂ := by
    intro i₁ i₂ h₁ h₂ he
    have he' : (N₀ + (i₁ : ℤ) * a) % (q : ℤ) = (N₀ + (i₂ : ℤ) * a) % (q : ℤ) := by
      have a1 := hnn i₁; have a2 := hnn i₂
      simp only [f] at he
      omega
    have hd : (q : ℤ) ∣ ((i₁ : ℤ) - i₂) * a := by
      have := Int.ModEq.dvd he'.symm
      have e : N₀ + (i₁ : ℤ) * a - (N₀ + (i₂ : ℤ) * a) = ((i₁ : ℤ) - i₂) * a := by ring
      rwa [e] at this
    have hd' : (q : ℤ) ∣ (i₁ : ℤ) - i₂ := by
      have hc : IsCoprime (q : ℤ) a := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hcop
      exact hc.dvd_of_dvd_mul_right hd
    have b1 := mem_range.mp h₁
    have b2 := mem_range.mp h₂
    obtain ⟨k, hk⟩ := hd'
    have : k = 0 := by
      by_contra hk0
      have : (q : ℤ) ≤ |(q : ℤ) * k| := by
        rw [abs_mul, abs_of_pos hq']
        exact le_mul_of_one_le_right hq'.le (Int.one_le_abs hk0)
      rw [← hk] at this
      have : |(i₁ : ℤ) - i₂| < q := by rw [abs_lt]; constructor <;> omega
      omega
    subst this
    omega
  have hsurj := surj_on_of_inj_on_of_card_le f hf hinj le_rfl
  refine Finset.sum_bij (fun i hi => f i hi) hf (fun i₁ h₁ i₂ h₂ he => hinj i₁ i₂ h₁ h₂ he)
    (fun b hb => ?_) (fun i hi => ?_)
  · obtain ⟨i, hi, e⟩ := hsurj b hb
    exact ⟨i, hi, e.symm⟩
  · simp only [f]
    rw [Int.toNat_of_nonneg (hnn i)]

/-- The rational-rotation summand. -/
noncomputable def Fr (a : ℤ) (q : ℕ) (t : ℝ) (j : ℤ) : ℝ :=
  1 + log (Int.fract (t + (j : ℝ) * a / q))

theorem block_sum (a : ℤ) (q : ℕ) (hq : 0 < q) (hcop : Int.gcd a q = 1) (t : ℝ) (j₀ : ℤ) :
    ∑ i ∈ range q, Fr a q t (j₀ + i) = Lq q (Int.fract ((q : ℝ) * t)) := by
  have e : ∀ i : ℕ, Fr a q t (j₀ + i) =
      (fun ℓ : ℤ => 1 + log (((ℓ : ℝ) + Int.fract ((q : ℝ) * t)) / q))
        ((⌊(q : ℝ) * t⌋ + j₀ * a + (i : ℤ) * a) % (q : ℤ)) := by
    intro i
    simp only [Fr]
    rw [fract_add_mul_div q hq a (j₀ + i) t]
    congr 4
    ring_nf
  simp_rw [e]
  have hp := sum_perm_mod q hq a hcop (⌊(q : ℝ) * t⌋ + j₀ * a)
    (fun ℓ : ℤ => 1 + log (((ℓ : ℝ) + Int.fract ((q : ℝ) * t)) / q))
  rw [hp]
  unfold Lq
  refine sum_congr rfl fun ℓ _ => ?_
  push_cast
  rw [add_comm (ℓ : ℝ)]

theorem multi_block_sum (a : ℤ) (q : ℕ) (hq : 0 < q) (hcop : Int.gcd a q = 1) (t : ℝ)
    (j₀ : ℤ) (m : ℕ) :
    ∑ i ∈ range (q * m), Fr a q t (j₀ + i) = m * Lq q (Int.fract ((q : ℝ) * t)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have := block_sum a q hq hcop t (j₀ + ((q * m : ℕ) : ℤ))
    have e : ∀ i : ℕ, Fr a q t (j₀ + ((q * m + i : ℕ) : ℤ)) =
        Fr a q t (j₀ + ((q * m : ℕ) : ℤ) + i) := by
      intro i; congr 1; push_cast; ring
    simp_rw [e, this]
    push_cast; ring

/-- Numeric inequality for the tail: `q (1 + log (q/(2ε))) ≤ 2εn/q`. -/
theorem tail_numeric (q : ℕ) (hq : 2 ≤ q) (ε : ℝ) (hε : 0 < ε) (hε4 : ε < 1 / 4) (n : ℝ)
    (hn : (q : ℝ) ^ 2 * log q / ε ^ 2 ≤ n) : q * (1 + log (q / (2 * ε))) ≤ 2 * ε * n / q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hL2 := Real.log_two_gt_d9
  have hL : log 2 ≤ log q := log_le_log (by norm_num) hq'
  set L := log (q : ℝ)
  have h1 : log (q / (2 * ε)) = L + log (1 / (2 * ε)) := by
    rw [div_eq_mul_one_div (q : ℝ), log_mul hq0.ne' (by positivity)]
  have h2 : log (1 / (2 * ε)) ≤ 1 / (2 * ε) - 1 := log_le_sub_one_of_pos (by positivity)
  have h3 : 2 * ε * n / q ≥ 2 * q * L / ε := by
    have : 2 * ε * ((q : ℝ) ^ 2 * L / ε ^ 2) / q = 2 * q * L / ε := by field_simp
    rw [← this]
    gcongr
  -- `L + 1/(2ε) ≤ 2L/ε`
  have h4 : L + 1 / (2 * ε) ≤ 2 * L / ε := by
    have hεL : ε * L ≤ L / 4 := by nlinarith
    have key : ε * L + 1 / 2 ≤ 2 * L := by nlinarith
    have e1 : L + 1 / (2 * ε) = (ε * L + 1 / 2) / ε := by field_simp
    rw [e1, div_le_div_iff_of_pos_right hε]
    exact key
  calc q * (1 + log (q / (2 * ε))) ≤ q * (L + 1 / (2 * ε)) := by
        apply mul_le_mul_of_nonneg_left _ hq0.le
        rw [h1]; linarith
    _ ≤ q * (2 * L / ε) := by gcongr
    _ = 2 * q * L / ε := by ring
    _ ≤ 2 * ε * n / q := h3

/-- Numeric inequality for the sign step. -/
theorem sign_numeric (q : ℕ) (hq : 2 ≤ q) (ε : ℝ) (hε : 0 < ε) (hε4 : ε < 1 / 4) (n : ℝ)
    (hn : (q : ℝ) ^ 2 * log q / ε ^ 2 ≤ n) :
    ε * n * log q ≤ (n - q + 1) * (8 * ε * log q) - 3 * ε * n := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL2 := Real.log_two_gt_d9
  have hL : log 2 ≤ log q := log_le_log (by norm_num) hq'
  set L := log (q : ℝ)
  have hn16 : 16 * q ^ 2 * L ≤ n := by
    have : 16 * (q : ℝ) ^ 2 * L ≤ (q : ℝ) ^ 2 * L / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : ε ^ 2 ≤ 1 / 16 := by nlinarith
      have hqL : 0 ≤ (q : ℝ) ^ 2 * L := by positivity
      nlinarith
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hqL : 8 * q * L ≤ n := by
    have := mul_le_mul_of_nonneg_right (show 8 * (q : ℝ) ≤ 16 * q ^ 2 by nlinarith) hL0
    linarith
  have hn0 : 0 ≤ n := le_trans (by positivity) hqL
  have h7 : 7 * L - 3 ≥ 1 := by linarith
  have hn7 : n * (7 * L - 3) ≥ n := by nlinarith
  have key : 0 ≤ 7 * n * L - 3 * n - 8 * (q - 1) * L := by nlinarith
  nlinarith [mul_nonneg hε.le key]

section Approx

variable (α : ℝ) (a : ℤ) (q Q : ℕ) (hcop : Int.gcd a q = 1) (hq : 2 ≤ q) (hQ : 0 < Q)
  (happ : |(q : ℝ) * α - a| < 1 / Q)
  (ε : ℝ) (hε : 0 < ε) (hε4 : ε < 1 / 4) (n : ℕ) (hnQ : (n : ℝ) ≤ ε ^ 2 * Q / q)
  (hn1 : (q : ℝ) ^ 2 * log q / ε ^ 2 ≤ n)
  (t : ℝ) (ht1 : 2 * ε < Int.fract ((q : ℝ) * t)) (ht2 : Int.fract ((q : ℝ) * t) < 1 - 2 * ε)

include hcop hq hQ happ hε hε4 hnQ hn1 ht1 ht2 in
/-- **Steps (c)–(e).** `Lsum` is within `3εn/q` of `⌊n/q⌋ L({qt})`. -/
theorem lsum_approx (j₀ : ℤ) (hj : ∀ i < n, |((j₀ + i : ℤ) : ℝ)| ≤ n) :
    |Lsum α t j₀ n - (n / q : ℕ) * Lq q (Int.fract ((q : ℝ) * t))| ≤ 3 * ε * n / q := by
  have hq0 : 0 < q := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set m := n / q
  set r := n % q
  have hn : q * m + r = n := Nat.div_add_mod n q
  have hrq : r < q := Nat.mod_lt n hq0
  -- E1
  have E1 : |Lsum α t j₀ n - ∑ i ∈ range n, Fr a q t (j₀ + i)| ≤ n * (ε / q) := by
    unfold Lsum Fr
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ range n, |1 + log (Int.fract (t + ((j₀ + i : ℤ) : ℝ) * α)) -
        (1 + log (Int.fract (t + (((j₀ + i : ℤ)) : ℝ) * a / q)))| ≤ ε / q := by
      intro i hi
      have := (pert α a q Q hq hQ happ ε hε n hnQ t ht1 ht2 (j₀ + i) (hj i (mem_range.mp hi))).2
      rw [add_sub_add_left_eq_sub]; exact this
    refine (sum_le_sum this).trans ?_
    simp
  -- E2
  have E2 : ∑ i ∈ range n, Fr a q t (j₀ + i) =
      m * Lq q (Int.fract ((q : ℝ) * t)) + ∑ i ∈ range r, Fr a q t (j₀ + ((q * m + i : ℕ) : ℤ)) := by
    rw [← hn, sum_range_add, multi_block_sum a q hq0 hcop t j₀ m]
  -- E3
  have hterm : ∀ j : ℤ, |Fr a q t j| ≤ 1 + log (q / (2 * ε)) := by
    intro j
    obtain ⟨h1, h2⟩ := fract_rat_bounds a q hq ε t ht1 ht2 j
    set u := Int.fract (t + (j : ℝ) * a / q)
    have hu0 : 0 < u := lt_trans (by positivity) h1
    have hu1 : u ≤ 1 := by linarith [div_pos (by linarith : (0:ℝ) < 2 * ε) hq']
    have hlog0 : log u ≤ 0 := log_nonpos hu0.le hu1
    have hlogl : -log (q / (2 * ε)) ≤ log u := by
      rw [← log_inv, inv_div]
      exact log_le_log (by positivity) h1.le
    have hpos : 0 ≤ log (q / (2 * ε)) :=
      log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith))
    simp only [Fr]
    rw [abs_le]; constructor <;> linarith
  have E3 : |∑ i ∈ range r, Fr a q t (j₀ + ((q * m + i : ℕ) : ℤ))| ≤ 2 * ε * n / q := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun i _ => hterm _).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have hpos : 0 ≤ 1 + log (q / (2 * ε)) := by
      have : 0 ≤ log (q / (2 * ε)) := log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith))
      linarith
    calc (r : ℝ) * (1 + log (q / (2 * ε))) ≤ q * (1 + log (q / (2 * ε))) := by
          gcongr
      _ ≤ 2 * ε * n / q := tail_numeric q hq ε hε hε4 n hn1
  rw [E2] at E1
  have hm : ((n / q : ℕ) : ℝ) = (m : ℝ) := rfl
  rw [hm]
  set T := ∑ i ∈ range r, Fr a q t (j₀ + ((q * m + i : ℕ) : ℤ))
  set X := Lsum α t j₀ n
  set Y := (m : ℝ) * Lq q (Int.fract ((q : ℝ) * t))
  calc |X - Y| = |(X - (Y + T)) + T| := by ring_nf
    _ ≤ |X - (Y + T)| + |T| := abs_add_le _ _
    _ ≤ n * (ε / q) + 2 * ε * n / q := add_le_add E1 E3
    _ = 3 * ε * n / q := by ring

include hcop hq hQ happ hε hε4 hnQ hn1 ht1 ht2 in
/-- **[CGMU] Lemma 4.2, explicit sign**: the sign is that of `L({qt})`, independent of `n`. -/
theorem cgmu_lemma42_sign_explicit (hL : 8 * ε * log q < |Lq q (Int.fract ((q : ℝ) * t))|) :
    ε * n * log q / q < (if 0 ≤ Lq q (Int.fract ((q : ℝ) * t)) then 1 else -1) * Lsum α t 0 n ∧
      ε * n * log q / q <
        (if 0 ≤ Lq q (Int.fract ((q : ℝ) * t)) then 1 else -1) * Lsum α t (-n) n := by
  have hq0 : 0 < q := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL2 := Real.log_two_gt_d9
  have hlog : log 2 ≤ log (q : ℝ) := log_le_log (by norm_num) hq2
  set Lg := log (q : ℝ)
  set Λ := Lq q (Int.fract ((q : ℝ) * t))
  set m := n / q
  set s : ℝ := if 0 ≤ Λ then 1 else -1
  have hs : s = 1 ∨ s = -1 := by simp only [s]; split_ifs <;> simp
  have hsΛ : s * Λ = |Λ| := by
    simp only [s]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hs1 : |s| = 1 := by rcases hs with h | h <;> simp [h]
  -- `n ≥ q`, so `m ≥ 1`
  have hn16 : 16 * (q : ℝ) ^ 2 * Lg ≤ n := by
    have : 16 * (q : ℝ) ^ 2 * Lg ≤ (q : ℝ) ^ 2 * Lg / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : ε ^ 2 ≤ 1 / 16 := by nlinarith
      have hqL : 0 ≤ (q : ℝ) ^ 2 * Lg := by
        have : 0 ≤ Lg := by linarith
        positivity
      nlinarith
    linarith
  have hnq : q ≤ n := by
    have : (q : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hm1 : 1 ≤ m := Nat.div_pos hnq hq0
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hqm : (n : ℝ) - q + 1 ≤ q * m := by
    have h := Nat.div_add_mod n q
    have hr : n % q < q := Nat.mod_lt n hq0
    have : (n : ℝ) = q * m + (n % q : ℕ) := by exact_mod_cast h.symm
    have hr' : ((n % q : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast hr
    linarith
  have hnum := sign_numeric q hq ε hε hε4 n hn1
  have hbig : ε * n * Lg / q + 3 * ε * n / q < m * |Λ| := by
    have h1 : (m : ℝ) * (8 * ε * Lg) < m * |Λ| :=
      mul_lt_mul_of_pos_left hL (by linarith)
    have hLg0 : 0 ≤ 8 * ε * Lg := by
      have : 0 ≤ Lg := by linarith
      positivity
    have h2 : ((n : ℝ) - q + 1) * (8 * ε * Lg) ≤ q * m * (8 * ε * Lg) :=
      mul_le_mul_of_nonneg_right hqm hLg0
    rw [← add_div, div_lt_iff₀ hq']
    nlinarith
  have key : ∀ j₀ : ℤ, (∀ i < n, |((j₀ + i : ℤ) : ℝ)| ≤ n) →
      ε * n * Lg / q < s * Lsum α t j₀ n := by
    intro j₀ hj
    have hA := lsum_approx α a q Q hcop hq hQ happ ε hε hε4 n hnQ hn1 t ht1 ht2 j₀ hj
    have e : s * Lsum α t j₀ n = m * (s * Λ) + s * (Lsum α t j₀ n - m * Λ) := by ring
    have hb : -(3 * ε * n / q) ≤ s * (Lsum α t j₀ n - m * Λ) := by
      have h3 : |s * (Lsum α t j₀ n - m * Λ)| ≤ 3 * ε * n / q := by
        rw [abs_mul, hs1, one_mul]; exact hA
      exact (abs_le.mp h3).1
    rw [e, hsΛ]
    linarith
  refine ⟨key 0 fun i hi => ?_, key (-n) fun i hi => ?_⟩
  · push_cast; rw [zero_add, abs_of_nonneg (by positivity)]; exact_mod_cast hi.le
  · push_cast
    rw [abs_le]; constructor
    · linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    · have : (i : ℝ) < n := by exact_mod_cast hi
      linarith

include hcop hq hQ happ hε hε4 hnQ hn1 ht1 ht2 in
/-- **[CGMU] Lemma 4.2 with the sign statement.** -/
theorem cgmu_lemma42_sign (hL : 8 * ε * log q < |Lq q (Int.fract ((q : ℝ) * t))|) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ε * n * log q / q < s * Lsum α t 0 n ∧
      ε * n * log q / q < s * Lsum α t (-n) n := by
  refine ⟨_, ?_, cgmu_lemma42_sign_explicit α a q Q hcop hq hQ happ ε hε hε4 n hnQ hn1 t ht1 ht2 hL⟩
  split_ifs <;> simp

end Approx

end MathFormal.Subspace.Bishop
