import MathFormal.Subspace.BishopUpper

/-!
# The summation step of Theorem 1.1(ii)

If a nonnegative sequence `b` dominates `(ε n log qₖ / qₖ - K)/(1 + n²)` on every window
`[qₖ² log qₖ / ε², ε² qₖ₊₁ / qₖ]`, then `b` is not summable when `σ(α) = ∑ log qₖ log qₖ₊₁ / qₖ = ∞`.
-/

open Finset Real Filter

namespace MathFormal.Subspace.Bishop

/-- `log ((m + d + 1)/m) ≤ ∑_{i ≤ d} 1/(m + i)`. -/
theorem log_le_sum_inv (m : ℕ) (hm : 1 ≤ m) (d : ℕ) :
    log (((m + d + 1 : ℕ) : ℝ) / m) ≤ ∑ i ∈ range (d + 1), 1 / ((m + i : ℕ) : ℝ) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  induction d with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, add_zero]
    have h := log_le_sub_one_of_pos (show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / m by positivity)
    have e : ((m + 1 : ℕ) : ℝ) / m - 1 = 1 / m := by push_cast; field_simp; ring
    linarith
  | succ d ih =>
    rw [sum_range_succ]
    have hx : (0 : ℝ) < ((m + d + 1 : ℕ) : ℝ) := by positivity
    have e : log (((m + (d + 1) + 1 : ℕ) : ℝ) / m) =
        log (((m + d + 1 : ℕ) : ℝ) / m) + log (((m + d + 2 : ℕ) : ℝ) / ((m + d + 1 : ℕ) : ℝ)) := by
      rw [← log_mul (by positivity) (by positivity)]
      congr 1; push_cast; field_simp; ring
    have h2 := log_le_sub_one_of_pos (show (0 : ℝ) < ((m + d + 2 : ℕ) : ℝ) / ((m + d + 1 : ℕ) : ℝ)
      by positivity)
    have e2 : ((m + d + 2 : ℕ) : ℝ) / ((m + d + 1 : ℕ) : ℝ) - 1 = 1 / ((m + (d + 1) : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    rw [e]; linarith

theorem logsq_div_le {x : ℝ} (hx : 1 ≤ x) : log x * log x / x ≤ 16 / Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have h1 : log x ≤ x ^ (1 / 4 : ℝ) / (1 / 4) := log_le_rpow_div hx0.le (by norm_num)
  have hl0 : 0 ≤ log x := log_nonneg hx
  have h2 : (x ^ (1 / 4 : ℝ)) * (x ^ (1 / 4 : ℝ)) = Real.sqrt x := by
    rw [← rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have h3 : log x * log x ≤ 16 * Real.sqrt x := by
    have := mul_le_mul h1 h1 hl0 (by positivity)
    rw [div_mul_div_comm, mul_comm (x ^ (1 / 4 : ℝ)), h2] at this
    have e : Real.sqrt x / (1 / 4 * (1 / 4)) = 16 * Real.sqrt x := by ring
    linarith
  rw [div_le_div_iff₀ hx0 hs]
  nlinarith

section Core

variable (q : ℕ → ℕ) (hq2 : ∀ k, 2 ≤ q k) (hmono : ∀ k, q k ≤ q (k + 1))
  (hgrow : ∀ k, 2 * q k ≤ q (k + 2))

include hq2 hgrow in
theorem inv_sqrt_summable : Summable fun k => 16 / Real.sqrt (q k) := by
  have hq1 : ∀ k, (1 : ℝ) ≤ (q k : ℝ) := fun k => by exact_mod_cast (show 1 ≤ q k by linarith [hq2 k])
  have hgrow' : ∀ k, 2 * (q k : ℝ) ≤ (q (k + 2) : ℝ) := fun k => by exact_mod_cast hgrow k
  set t := Real.sqrt (Real.sqrt 2) with ht
  have ht1 : 1 < t := by
    rw [ht, show (1:ℝ) = Real.sqrt (Real.sqrt 1) by simp]
    exact Real.sqrt_lt_sqrt (by positivity) (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have ht2 : t ^ 2 = Real.sqrt 2 := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hgeo : Summable (fun k : ℕ => 16 * Real.sqrt 2 * (t⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ht1)).mul_left _
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeo
  have hq := q_ge_geom (q := fun k => (q k : ℝ)) hq1 hgrow' k
  have hqk : t ^ k * t ^ k / 2 ≤ q k := by
    have : t ^ k * t ^ k = Real.sqrt 2 ^ k := by rw [← mul_pow, ← sq, ht2]
    rw [this]; linarith
  have hsq : t ^ k / Real.sqrt 2 ≤ Real.sqrt (q k) := by
    rw [Real.le_sqrt (by positivity) (by linarith [hq1 k]), div_pow, Real.sq_sqrt (by norm_num)]
    calc (t ^ k) ^ 2 / 2 = t ^ k * t ^ k / 2 := by ring
      _ ≤ q k := hqk
  have htk : 0 < t ^ k := by positivity
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith [hq1 k]))]
  calc (16 : ℝ) = 16 * Real.sqrt 2 * (t⁻¹) ^ k * (t ^ k / Real.sqrt 2) := by
        rw [inv_pow]; field_simp
    _ ≤ 16 * Real.sqrt 2 * (t⁻¹) ^ k * Real.sqrt (q k) := by gcongr

include hq2 hmono hgrow in
/-- **Summation step of Theorem 1.1(ii).** -/
theorem divergence_core (hσ : ¬ Summable fun k => log (q k) * log (q (k + 1)) / q k)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (b : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n) (K : ℝ) (hK : 0 ≤ K)
    (hwin : ∀ (k n : ℕ), ((q k : ℝ) ^ 2 * log (q k) / ε ^ 2 ≤ n) →
      ((n : ℝ) ≤ ε ^ 2 * q (k + 1) / q k) →
      (ε * n * log (q k) / q k - K) / (1 + (n : ℝ) ^ 2) ≤ b n) :
    ¬ Summable b := by
  intro hbs
  have hq1 : ∀ k, (1 : ℝ) ≤ (q k : ℝ) := fun k => by exact_mod_cast (show 1 ≤ q k by linarith [hq2 k])
  have hq2' : ∀ k, (2 : ℝ) ≤ (q k : ℝ) := fun k => by exact_mod_cast hq2 k
  have hL2 := Real.log_two_gt_d9
  have hlogq : ∀ k, log 2 ≤ log (q k : ℝ) := fun k => log_le_log (by norm_num) (hq2' k)
  have hmono' : Monotone q := monotone_nat_of_le_succ hmono
  set A : ℕ → ℝ := fun k => (q k : ℝ) ^ 2 * log (q k) / ε ^ 2
  set B : ℕ → ℝ := fun k => ε ^ 2 * q (k + 1) / q k
  set W : ℕ → Finset ℕ := fun k => Ico ⌈A k⌉₊ (⌊B k⌋₊ + 1)
  set t : ℕ → ℝ := fun k => log (q k) * log (q (k + 1)) / q k
  have hε2 : ε ^ 2 < 1 := by nlinarith
  have hε20 : 0 < ε ^ 2 := by positivity
  -- (F1), (F2)
  have hA : ∀ k, (q k : ℝ) ≤ A k := by
    intro k
    simp only [A]
    rw [le_div_iff₀ hε20]
    have h1 : (q k : ℝ) * ε ^ 2 ≤ q k := by nlinarith [hq1 k]
    have h2 : (q k : ℝ) ≤ (q k : ℝ) ^ 2 * log (q k) := by nlinarith [hq2' k, hlogq k]
    linarith
  have hB : ∀ k, B k < q (k + 1) := by
    intro k
    simp only [B]
    rw [div_lt_iff₀ (by linarith [hq1 k])]
    have : (0 : ℝ) < q (k + 1) := by linarith [hq1 (k + 1)]
    nlinarith [hq2' k]
  have hmem : ∀ k, ∀ n ∈ W k, A k ≤ n ∧ (n : ℝ) ≤ B k := by
    intro k n hn
    rw [mem_Ico] at hn
    refine ⟨(Nat.ceil_le.mp hn.1), ?_⟩
    have : n ≤ ⌊B k⌋₊ := by omega
    have hB0 : 0 ≤ B k := by simp only [B]; positivity
    exact (Nat.le_floor_iff hB0).mp this
  -- (F4) disjointness
  have hdisj : ∀ k k', k < k' → Disjoint (W k) (W k') := by
    intro k k' hkk
    rw [Finset.disjoint_left]
    intro n hn hn'
    have h1 := (hmem k n hn).2
    have h2 := (hmem k' n hn').1
    have h3 : (q (k + 1) : ℝ) ≤ q k' := by exact_mod_cast hmono' (by omega : k + 1 ≤ k')
    linarith [hB k, hA k']
  -- (F5)–(F6): window sum
  set C₀ := log (2 / ε ^ 4)
  have hgood_sum : ∀ k, 5 * log (q k) ≤ log (q (k + 1)) → 10 * C₀ ≤ log (q (k + 1)) →
      ε / 20 * t k - K * ∑ n ∈ W k, ((n : ℝ) ^ 2)⁻¹ ≤ ∑ n ∈ W k, b n := by
    intro k h5 h10
    have hqk := hq1 k
    have hqk0 : (0 : ℝ) < q k := by linarith
    have hQ0 : (0 : ℝ) < q (k + 1) := by linarith [hq1 (k + 1)]
    have hlk : 0 < log (q k : ℝ) := by linarith [hlogq k]
    have hA1 : 1 ≤ A k := le_trans (hq1 k) (hA k)
    -- `log (B/(A+1)) ≥ log Q / 10`
    have hratio : log (q (k + 1)) / 10 ≤ log (B k / (A k + 1)) := by
      have hb1 : ε ^ 4 * q (k + 1) / (2 * (q k : ℝ) ^ 4) ≤ B k / (A k + 1) := by
        have hlq : log (q k : ℝ) ≤ q k := (log_le_sub_one_of_pos hqk0).trans (by linarith)
        rw [div_le_div_iff₀ (by positivity) (by linarith)]
        simp only [A, B]
        have e1 : (q k : ℝ) ^ 2 * log (q k) / ε ^ 2 + 1 ≤ 2 * ((q k : ℝ) ^ 2 * log (q k) / ε ^ 2) := by
          linarith
        calc ε ^ 4 * q (k + 1) * ((q k : ℝ) ^ 2 * log (q k) / ε ^ 2 + 1)
            ≤ ε ^ 4 * q (k + 1) * (2 * ((q k : ℝ) ^ 2 * log (q k) / ε ^ 2)) := by gcongr
          _ = ε ^ 2 * q (k + 1) * 2 * (q k : ℝ) ^ 2 * log (q k) := by field_simp
          _ ≤ ε ^ 2 * q (k + 1) * 2 * (q k : ℝ) ^ 2 * q k := by gcongr
          _ = ε ^ 2 * q (k + 1) / q k * (2 * (q k : ℝ) ^ 4) := by field_simp
      have hlog1 : log (ε ^ 4 * q (k + 1) / (2 * (q k : ℝ) ^ 4)) =
          log (q (k + 1)) - 4 * log (q k) - C₀ := by
        simp only [C₀]
        rw [log_div (by positivity) (by positivity), log_mul (by positivity) hQ0.ne',
          log_mul (by norm_num) (by positivity), log_div (by norm_num) (by positivity)]
        simp only [Real.log_pow]
        push_cast; ring
      have := log_le_log (by positivity) hb1
      rw [hlog1] at this
      linarith
    -- `⌈A⌉ ≤ ⌊B⌋`
    have hBA : A k + 1 ≤ B k := by
      have hpos : 0 < log (B k / (A k + 1)) := by
        have : 0 < log (q (k + 1) : ℝ) := by linarith [hlogq (k + 1)]
        linarith
      have := (log_pos_iff (by
        have : 0 < B k := by simp only [B]; positivity
        positivity)).mp hpos
      rw [one_lt_div (by linarith)] at this
      linarith
    set m := ⌈A k⌉₊
    set M := ⌊B k⌋₊
    have hm1 : 1 ≤ m := Nat.lt_ceil.mpr (by push_cast; linarith)
    have hmM : m ≤ M := by
      apply Nat.le_floor
      exact (Nat.ceil_lt_add_one (by linarith)).le.trans hBA
    -- harmonic lower bound
    have hharm : log (B k / (A k + 1)) ≤ ∑ n ∈ W k, (1 / (n : ℝ)) := by
      have e : ∑ n ∈ W k, (1 / (n : ℝ)) = ∑ i ∈ range (M - m + 1), 1 / ((m + i : ℕ) : ℝ) := by
        simp only [W]
        rw [sum_Ico_eq_sum_range, show M + 1 - m = M - m + 1 by omega]
      rw [e]
      refine le_trans ?_ (log_le_sum_inv m hm1 (M - m))
      have hMm : m + (M - m) + 1 = M + 1 := by omega
      rw [hMm]
      apply log_le_log (by
        have : 0 < B k := by simp only [B]; positivity
        positivity)
      rw [div_le_div_iff₀ (by linarith) (by exact_mod_cast hm1)]
      have h1 : B k < ((M + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
      have h2 : (m : ℝ) < A k + 1 := Nat.ceil_lt_add_one (by linarith)
      have hB0 : 0 < B k := by simp only [B]; positivity
      nlinarith
    -- termwise bound
    have hterm : ∀ n ∈ W k, ε * log (q k) / q k / 2 * (1 / (n : ℝ)) - K * ((n : ℝ) ^ 2)⁻¹ ≤ b n := by
      intro n hn
      obtain ⟨h1, h2⟩ := hmem k n hn
      have hn1 : (1 : ℝ) ≤ n := le_trans hA1 h1
      refine le_trans ?_ (hwin k n h1 h2)
      have hn0 : (0 : ℝ) < n := by linarith
      rw [le_div_iff₀ (by positivity)]
      have hc : 0 ≤ ε * log (q k) / q k := by positivity
      have e1 : (ε * log (q k) / q k / 2 * (1 / (n : ℝ)) - K * ((n : ℝ) ^ 2)⁻¹) * (1 + n ^ 2) =
          ε * log (q k) / q k * ((1 + n ^ 2) / (2 * n)) - K * ((1 + n ^ 2) / n ^ 2) := by
        field_simp
      rw [e1]
      have e2 : ε * n * log (q k) / q k = ε * log (q k) / q k * n := by ring
      rw [e2]
      have h3 : (1 + (n : ℝ) ^ 2) / (2 * n) ≤ n := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have h4 : (1 : ℝ) ≤ (1 + (n : ℝ) ^ 2) / n ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      nlinarith [mul_le_mul_of_nonneg_left h3 hc, mul_le_mul_of_nonneg_left h4 hK]
    have hsum := sum_le_sum hterm
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hsum
    have hc : 0 ≤ ε * log (q k) / q k / 2 := by positivity
    have : ε / 20 * t k ≤ ε * log (q k) / q k / 2 * ∑ n ∈ W k, (1 / (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left (hratio.trans hharm) hc
      simp only [t]
      calc ε / 20 * (log (q k) * log (q (k + 1)) / q k)
          = ε * log (q k) / q k / 2 * (log (q (k + 1)) / 10) := by ring
        _ ≤ _ := this
    linarith
  -- eventually `10 C₀ ≤ log q_{k+1}`
  obtain ⟨k₁, hk₁⟩ : ∃ k₁, ∀ k ≥ k₁, 10 * C₀ ≤ log (q (k + 1)) := by
    have hgrow' : ∀ k, 2 * (q k : ℝ) ≤ (q (k + 2) : ℝ) := fun k => by exact_mod_cast hgrow k
    have hge := fun k => q_ge_geom (q := fun k => (q k : ℝ)) hq1 hgrow' k
    have ht : Tendsto (fun k : ℕ => Real.sqrt 2 ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by
        rw [show (1:ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    obtain ⟨k₁, hk⟩ := eventually_atTop.mp (tendsto_atTop.mp ht (2 * Real.exp (10 * C₀)))
    refine ⟨k₁, fun k hk' => ?_⟩
    have h1 := hk (k + 1) (by omega)
    have h2 := hge (k + 1)
    have h3 : Real.exp (10 * C₀) ≤ q (k + 1) := by linarith
    calc 10 * C₀ = log (Real.exp (10 * C₀)) := (log_exp _).symm
      _ ≤ log (q (k + 1)) := log_le_log (Real.exp_pos _) h3
  -- the good indices
  set good : ℕ → Prop := fun k => k₁ ≤ k ∧ 5 * log (q k) ≤ log (q (k + 1))
  classical
  set g : ℕ → ℝ := fun k => if good k then t k else 0
  have ht0 : ∀ k, 0 ≤ t k := fun k => by
    simp only [t]
    have := hlogq (k + 1)
    have := hlogq k
    have := hq1 k
    positivity
  have hz : Summable fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ := by
    have := Real.summable_nat_pow_inv.mpr (show 1 < 2 by norm_num)
    exact this
  have hgsum : Summable g := by
    refine summable_of_sum_le (c := 20 / ε * (∑' n, b n + K * ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹))
      (fun k => by simp only [g]; split_ifs <;> simp [ht0]) fun u => ?_
    set F := u.filter good
    have e : ∑ k ∈ u, g k = ∑ k ∈ F, t k := by
      rw [sum_filter]
    rw [e]
    have hpd : (F : Set ℕ).PairwiseDisjoint W := by
      intro k _ k' _ hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hdisj k k' h
      · exact (hdisj k' k h).symm
    have h1 : ∑ k ∈ F, ∑ n ∈ W k, b n ≤ ∑' n, b n := by
      rw [← sum_biUnion hpd]
      exact hbs.sum_le_tsum _ (fun n _ => hb0 n)
    have h2 : ∑ k ∈ F, ∑ n ∈ W k, ((n : ℝ) ^ 2)⁻¹ ≤ ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹ := by
      rw [← sum_biUnion hpd]
      exact hz.sum_le_tsum _ (fun n _ => by positivity)
    have h3 : ∑ k ∈ F, (ε / 20 * t k - K * ∑ n ∈ W k, ((n : ℝ) ^ 2)⁻¹) ≤
        ∑ k ∈ F, ∑ n ∈ W k, b n := by
      refine sum_le_sum fun k hk => ?_
      have hk' := (mem_filter.mp hk).2
      exact hgood_sum k hk'.2 (hk₁ k hk'.1)
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at h3
    have hK2 := mul_le_mul_of_nonneg_left h2 hK
    have : ε / 20 * ∑ k ∈ F, t k ≤ ∑' n, b n + K * ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹ := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    nlinarith
  -- the rest
  set h : ℕ → ℝ := fun k => 5 * (16 / Real.sqrt (q k)) + (if k < k₁ then t k else 0)
  have hhsum : Summable h := by
    refine ((inv_sqrt_summable q hq2 hgrow).mul_left 5).add ?_
    exact summable_of_ne_finset_zero (s := range k₁) fun k hk => by
      simp only [mem_range, not_lt] at hk
      simp [not_lt.mpr hk]
  apply hσ
  refine Summable.of_nonneg_of_le ht0 (fun k => ?_) (hgsum.add hhsum)
  simp only [g, h, Pi.add_apply]
  have hs0 : 0 ≤ 5 * (16 / Real.sqrt (q k)) := by positivity
  by_cases hk : k < k₁
  · have : ¬ good k := fun hg => by simp only [good] at hg; omega
    simp only [this, if_false, hk, if_true]; linarith
  · simp only [hk, if_false, add_zero]
    by_cases hg : good k
    · simp only [hg, if_true]; linarith
    · simp only [hg, if_false, zero_add]
      have h5 : log (q (k + 1)) < 5 * log (q k) := by
        simp only [good, not_and, not_le] at hg; exact hg (by omega)
      have hlk : 0 ≤ log (q k : ℝ) := by linarith [hlogq k]
      have := logsq_div_le (hq1 k)
      simp only [t]
      calc log (q k) * log (q (k + 1)) / q k ≤ log (q k) * (5 * log (q k)) / q k := by
            gcongr
        _ = 5 * (log (q k) * log (q k) / q k) := by ring
        _ ≤ 5 * (16 / Real.sqrt (q k)) := by linarith

end Core

end MathFormal.Subspace.Bishop
