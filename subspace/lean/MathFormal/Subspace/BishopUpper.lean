import Mathlib

/-!
# The Beurling-majorant lemma (Theorem 1.1(i) of the Bishop paper)

Abstract setting: `q : ℕ → ℝ` with `1 ≤ q k`, `q k ≤ q (k+1)`, `2 q k ≤ q (k+2)` (true for
continued-fraction denominators). Put `ε k = log (q k + 1) / q k` and `N k = q k ^ (3/2)`.

If a sequence `a : ℕ → ℝ≥0`-valued (orbit norms) satisfies, on every scale `N k ≤ n < N (k+1)`,
`log (1 + a n) ≤ C (n^(2/3) + n ε k)`, and `∑ ε k log (q (k+1) + 1) < ∞`, then `a` is dominated by a
Beurling sequence.
-/

open Filter Topology Finset

namespace MathFormal.Subspace.Bishop

/-- A Beurling sequence on `ℕ` (we work with `|n|`): `ω 0 = 0`, `ω ≥ 0`, monotone, subadditive,
`∑ ω n / (1 + n²) < ∞`. Then `ρ n = exp (ω |n|)` is a Beurling sequence on `ℤ`. -/
structure BeurlingWeight (ω : ℕ → ℝ) : Prop where
  zero : ω 0 = 0
  nonneg : ∀ n, 0 ≤ ω n
  mono : Monotone ω
  subadd : ∀ m n, ω (m + n) ≤ ω m + ω n
  summ : Summable fun n : ℕ => ω n / (1 + (n : ℝ) ^ 2)

/-- The induced weight on `ℤ` is a Beurling sequence. -/
theorem beurling_int {ω : ℕ → ℝ} (hω : BeurlingWeight ω) :
    (fun n : ℤ => Real.exp (ω n.natAbs)) 0 = 1 ∧
    (∀ n : ℤ, 1 ≤ Real.exp (ω n.natAbs)) ∧
    (∀ m n : ℤ, Real.exp (ω (m + n).natAbs) ≤ Real.exp (ω m.natAbs) * Real.exp (ω n.natAbs)) ∧
    Summable (fun n : ℤ => Real.log (Real.exp (ω n.natAbs)) / (1 + (n : ℝ) ^ 2)) := by
  refine ⟨by simp [hω.zero], fun n => Real.one_le_exp (hω.nonneg _), fun m n => ?_, ?_⟩
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc ω (m + n).natAbs ≤ ω (m.natAbs + n.natAbs) := hω.mono (Int.natAbs_add_le m n)
      _ ≤ ω m.natAbs + ω n.natAbs := hω.subadd _ _
  · simp only [Real.log_exp]
    have h1 : Summable fun n : ℕ => ω ((n : ℤ).natAbs) / (1 + ((n : ℤ) : ℝ) ^ 2) := by
      simpa using hω.summ
    have h2 : Summable fun n : ℕ => ω ((-(n : ℤ)).natAbs) / (1 + ((-(n : ℤ)) : ℝ) ^ 2) := by
      simpa using hω.summ
    exact Summable.of_nat_of_neg h1 h2

/-- `log (x + 1) / x` is antitone on `(0, ∞)` (secants of the concave `log`). -/
theorem log_succ_div_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log (y + 1) / y ≤ Real.log (x + 1) / x := by
  have hconv : ConvexOn ℝ (Set.Ioi 0) (fun t => -Real.log t) :=
    strictConcaveOn_log_Ioi.concaveOn.neg
  have h := hconv.secant_mono (a := 1) (x := x + 1) (y := y + 1)
    (by norm_num) (by simp; linarith) (by simp; linarith) (by linarith) (by linarith)
    (by linarith)
  simp only [Real.log_one, neg_zero, sub_zero, add_sub_cancel_right] at h
  have h' : -(Real.log (x + 1) / x) ≤ -(Real.log (y + 1) / y) := by
    rw [← neg_div, ← neg_div]; exact h
  linarith

section Scales

variable (q : ℕ → ℝ)

/-- `ε k = log (q k + 1) / q k`. -/
noncomputable def eps (k : ℕ) : ℝ := Real.log (q k + 1) / q k

/-- Scale boundaries `N k = q k ^ (3/2)`. -/
noncomputable def Nsc (k : ℕ) : ℝ := q k * Real.sqrt (q k)

variable {q} (hq1 : ∀ k, 1 ≤ q k) (hmono : ∀ k, q k ≤ q (k + 1))
  (hgrow : ∀ k, 2 * q k ≤ q (k + 2))
include hq1

theorem eps_nonneg (k : ℕ) : 0 ≤ eps q k :=
  div_nonneg (Real.log_nonneg (by linarith [hq1 k])) (by linarith [hq1 k])

include hmono in
theorem eps_antitone : Antitone (eps q) := by
  refine antitone_nat_of_succ_le fun k => ?_
  exact log_succ_div_antitone (by linarith [hq1 k]) (hmono k)

theorem Nsc_pos (k : ℕ) : 0 < Nsc q k := by
  have := hq1 k
  exact mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))

include hmono in
theorem Nsc_mono : Monotone (Nsc q) := by
  refine monotone_nat_of_le_succ fun k => ?_
  have h1 := hq1 k
  exact mul_le_mul (hmono k) (Real.sqrt_le_sqrt (hmono k)) (Real.sqrt_nonneg _)
    (by linarith [hmono k])

include hgrow in
/-- Geometric growth: `q k ≥ √2^k / √2`. -/
theorem q_ge_geom (k : ℕ) : Real.sqrt 2 ^ k ≤ 2 * q k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · simp; linarith [hq1 0]
    · simp; nlinarith [hq1 1, Real.sqrt_le_sqrt (show (2:ℝ) ≤ 4 by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    · have h := ih k (by omega)
      have hs : Real.sqrt 2 ^ (k + 2) = 2 * Real.sqrt 2 ^ k := by
        rw [pow_add, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
      rw [hs]
      linarith [hgrow k]

include hgrow in
include hmono in
/-- `N k → ∞`. -/
theorem Nsc_tendsto : Tendsto (Nsc q) atTop atTop := by
  have hq : Tendsto q atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) ((tendsto_pow_atTop_atTop_of_one_lt
      (show (1 : ℝ) < Real.sqrt 2 by
        rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))).atTop_div_const
        (show (0:ℝ) < 2 by norm_num))
    have := q_ge_geom hq1 hgrow k
    linarith
  refine tendsto_atTop_mono (fun k => ?_) hq
  have h1 := hq1 k
  have : 1 ≤ Real.sqrt (q k) := by rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h1
  unfold Nsc; nlinarith

end Scales


section Weight

variable (q : ℕ → ℝ)

open Classical in
/-- The scale index of `s`: the least `k` with `s < N (k+1)`. -/
noncomputable def sc (s : ℝ) : ℕ :=
  if h : ∃ k, s < Nsc q (k + 1) then Nat.find h else 0

/-- The scale-wise slope, antitone in `n`. -/
noncomputable def eslope (n : ℕ) : ℝ :=
  if Nsc q 0 ≤ (n : ℝ) then eps q (sc q n) else eps q 0

/-- `w n = n e(n)`. -/
noncomputable def wfun (n : ℕ) : ℝ := n * eslope q n

/-- Running maximum of `w`. -/
noncomputable def Wfun (n : ℕ) : ℝ := (range (n + 1)).sup' nonempty_range_add_one (wfun q)

/-- Cross-scale constants `A k = ∑_{m<k} N(m+1) ε(m)`. -/
noncomputable def Acon (k : ℕ) : ℝ := ∑ m ∈ range k, Nsc q (m + 1) * eps q m

variable {q} (hq1 : ∀ k, 1 ≤ q k) (hmono : ∀ k, q k ≤ q (k + 1))
  (hgrow : ∀ k, 2 * q k ≤ q (k + 2))

include hq1 hmono hgrow in
theorem exists_scale (s : ℝ) : ∃ k, s < Nsc q (k + 1) := by
  have := (Nsc_tendsto hq1 hmono hgrow).eventually (eventually_gt_atTop s)
  obtain ⟨K, hK⟩ := eventually_atTop.mp this
  exact ⟨K, hK (K + 1) (by omega)⟩

include hq1 hmono hgrow in
theorem sc_lt (s : ℝ) : s < Nsc q (sc q s + 1) := by
  have h := exists_scale hq1 hmono hgrow s
  unfold sc; rw [dif_pos h]; exact Nat.find_spec h

include hq1 hmono hgrow in
theorem sc_le (s : ℝ) (hs : Nsc q 0 ≤ s) : Nsc q (sc q s) ≤ s := by
  have h := exists_scale hq1 hmono hgrow s
  unfold sc; rw [dif_pos h]
  rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | hpos
  · rw [h0]; exact hs
  · have := Nat.find_min h (Nat.sub_lt hpos one_pos)
    have e : Nat.find h - 1 + 1 = Nat.find h := Nat.sub_add_cancel hpos
    rw [e] at this
    exact not_lt.mp this

include hq1 hmono hgrow in
theorem sc_mono {s t : ℝ} (hst : s ≤ t) : sc q s ≤ sc q t := by
  have hs := exists_scale hq1 hmono hgrow s
  have ht := exists_scale hq1 hmono hgrow t
  unfold sc; rw [dif_pos hs, dif_pos ht]
  exact Nat.find_mono fun k hk => lt_of_le_of_lt hst hk

include hq1 hmono hgrow in
theorem eslope_antitone : Antitone (eslope q) := by
  intro m n hmn
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  unfold eslope
  by_cases hm : Nsc q 0 ≤ (m : ℝ)
  · have hn : Nsc q 0 ≤ (n : ℝ) := le_trans hm hmn'
    rw [if_pos hm, if_pos hn]
    exact eps_antitone hq1 hmono (sc_mono hq1 hmono hgrow hmn')
  · rw [if_neg hm]
    by_cases hn : Nsc q 0 ≤ (n : ℝ)
    · rw [if_pos hn]; exact eps_antitone hq1 hmono (Nat.zero_le _)
    · rw [if_neg hn]

include hq1 in
theorem eslope_nonneg (n : ℕ) : 0 ≤ eslope q n := by
  unfold eslope; split_ifs <;> exact eps_nonneg hq1 _

include hq1 hmono hgrow in
theorem wfun_subadd (m n : ℕ) : wfun q (m + n) ≤ wfun q m + wfun q n := by
  unfold wfun
  have h1 := eslope_antitone hq1 hmono hgrow (Nat.le_add_right m n)
  have h2 := eslope_antitone hq1 hmono hgrow (Nat.le_add_left n m)
  push_cast
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

include hq1 in
theorem wfun_nonneg (n : ℕ) : 0 ≤ wfun q n :=
  mul_nonneg (Nat.cast_nonneg _) (eslope_nonneg hq1 n)

theorem Wfun_ge (n t : ℕ) (ht : t ≤ n) : wfun q t ≤ Wfun q n :=
  Finset.le_sup' (wfun q) (mem_range.mpr (by omega))

theorem Wfun_mono : Monotone (Wfun q) := by
  intro m n hmn
  apply Finset.sup'_le
  intro t ht
  exact Wfun_ge n t (by have := mem_range.mp ht; omega)

theorem Wfun_zero : Wfun q 0 = 0 := by
  simp [Wfun, wfun]

include hq1 in
theorem Wfun_nonneg (n : ℕ) : 0 ≤ Wfun q n :=
  le_trans (wfun_nonneg hq1 0) (Wfun_ge n 0 (Nat.zero_le _))

include hq1 hmono hgrow in
theorem Wfun_subadd (m n : ℕ) : Wfun q (m + n) ≤ Wfun q m + Wfun q n := by
  obtain ⟨t, ht, hteq⟩ := Finset.exists_mem_eq_sup' nonempty_range_add_one (wfun q)
    (s := range (m + n + 1))
  have ht' : t ≤ m + n := by have := mem_range.mp ht; omega
  change Wfun q (m + n) = wfun q t at hteq
  rw [hteq]
  set t1 := min t m
  set t2 := t - t1
  have hsplit : t = t1 + t2 := by omega
  calc wfun q t = wfun q (t1 + t2) := by rw [← hsplit]
    _ ≤ wfun q t1 + wfun q t2 := wfun_subadd hq1 hmono hgrow t1 t2
    _ ≤ Wfun q m + Wfun q n :=
        add_le_add (Wfun_ge m t1 (min_le_right _ _)) (Wfun_ge n t2 (by omega))

include hq1 hmono hgrow in
/-- On scale `k = sc n`, `W n ≤ A k + n ε k`. -/
theorem Wfun_le (n : ℕ) (hn : Nsc q 0 ≤ (n : ℝ)) :
    Wfun q n ≤ Acon q (sc q n) + n * eps q (sc q n) := by
  apply Finset.sup'_le
  intro t ht
  have htn : t ≤ n := by have := mem_range.mp ht; omega
  have htn' : (t : ℝ) ≤ n := by exact_mod_cast htn
  have hA0 : 0 ≤ Acon q (sc q n) := Finset.sum_nonneg fun m _ =>
    mul_nonneg (le_of_lt (Nsc_pos hq1 _)) (eps_nonneg hq1 _)
  have heps0 := eps_nonneg hq1 (sc q n)
  unfold wfun eslope
  by_cases htN : Nsc q 0 ≤ (t : ℝ)
  · rw [if_pos htN]
    have hle := sc_mono hq1 hmono hgrow htn'
    rcases lt_or_eq_of_le hle with hlt | heq
    · -- earlier scale: `t ε(sc t) < N(sc t + 1) ε(sc t) ≤ A (sc n)`
      have h1 : (t : ℝ) * eps q (sc q t) ≤ Nsc q (sc q t + 1) * eps q (sc q t) :=
        mul_le_mul_of_nonneg_right (le_of_lt (sc_lt hq1 hmono hgrow t)) (eps_nonneg hq1 _)
      have h2 : Nsc q (sc q t + 1) * eps q (sc q t) ≤ Acon q (sc q n) :=
        Finset.single_le_sum (f := fun m => Nsc q (m + 1) * eps q m)
          (fun m _ => mul_nonneg (le_of_lt (Nsc_pos hq1 _)) (eps_nonneg hq1 _))
          (mem_range.mpr hlt)
      have h3 : 0 ≤ (n : ℝ) * eps q (sc q n) := mul_nonneg (Nat.cast_nonneg _) heps0
      linarith
    · rw [heq]
      have := mul_le_mul_of_nonneg_right htn' heps0
      linarith
  · rw [if_neg htN]
    -- `t < N 0`
    have ht0 : (t : ℝ) * eps q 0 ≤ Nsc q 0 * eps q 0 :=
      mul_le_mul_of_nonneg_right (le_of_lt (not_le.mp htN)) (eps_nonneg hq1 0)
    by_cases hsc : sc q n = 0
    · rw [hsc]
      have := mul_le_mul_of_nonneg_right htn' (eps_nonneg hq1 0)
      rw [hsc] at hA0
      linarith
    · have h2 : Nsc q (0 + 1) * eps q 0 ≤ Acon q (sc q n) :=
        Finset.single_le_sum (f := fun m => Nsc q (m + 1) * eps q m)
          (fun m _ => mul_nonneg (le_of_lt (Nsc_pos hq1 _)) (eps_nonneg hq1 _))
          (mem_range.mpr (Nat.pos_of_ne_zero hsc))
      have h3 : Nsc q 0 * eps q 0 ≤ Nsc q (0 + 1) * eps q 0 :=
        mul_le_mul_of_nonneg_right (Nsc_mono hq1 hmono (Nat.zero_le 1)) (eps_nonneg hq1 0)
      have h4 : 0 ≤ (n : ℝ) * eps q (sc q n) := mul_nonneg (Nat.cast_nonneg _) heps0
      linarith

end Weight


section Summability

variable {q : ℕ → ℝ} (hq1 : ∀ k, 1 ≤ q k) (hmono : ∀ k, q k ≤ q (k + 1))
  (hgrow : ∀ k, 2 * q k ≤ q (k + 2))

/-- `log (x + 1) ≤ 2 √x`. -/
theorem log_succ_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log (x + 1) ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr (by linarith)
  have h1 : Real.log (x + 1) = 2 * Real.log (Real.sqrt (x + 1)) := by
    rw [Real.log_sqrt (by linarith)]; ring
  have h2 := Real.log_le_sub_one_of_pos hs
  have h3 : Real.sqrt (x + 1) ≤ Real.sqrt x + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
  rw [h1]; linarith

include hq1 in
theorem eps_le (k : ℕ) : eps q k ≤ 2 / Real.sqrt (q k) := by
  have h1 := hq1 k
  have hs : 0 < Real.sqrt (q k) := Real.sqrt_pos.mpr (by linarith)
  unfold eps
  rw [div_le_div_iff₀ (by linarith) hs]
  have := log_succ_le_two_sqrt (show 0 ≤ q k by linarith)
  have hsq : Real.sqrt (q k) * Real.sqrt (q k) = q k := Real.mul_self_sqrt (by linarith)
  nlinarith [Real.sqrt_nonneg (q k)]

include hq1 hgrow in
theorem eps_summable : Summable (eps q) := by
  set t := Real.sqrt (Real.sqrt 2) with ht
  have ht1 : 1 < t := by
    rw [ht, show (1:ℝ) = Real.sqrt (Real.sqrt 1) by simp]
    exact Real.sqrt_lt_sqrt (by positivity) (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have ht2 : t ^ 2 = Real.sqrt 2 := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hgeo : Summable (fun k : ℕ => 2 * Real.sqrt 2 * (t⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ht1)).mul_left _
  refine Summable.of_nonneg_of_le (eps_nonneg hq1) (fun k => ?_) hgeo
  refine (eps_le hq1 k).trans ?_
  -- `√(q k) ≥ t^k / √2`
  have hq := q_ge_geom hq1 hgrow k
  have hqk : t ^ k * t ^ k / 2 ≤ q k := by
    have : t ^ k * t ^ k = Real.sqrt 2 ^ k := by rw [← mul_pow, ← sq, ht2]
    rw [this]; linarith
  have hsq : t ^ k / Real.sqrt 2 ≤ Real.sqrt (q k) := by
    rw [Real.le_sqrt (by positivity) (by linarith [hq1 k]), div_pow, Real.sq_sqrt (by norm_num)]
    calc (t ^ k) ^ 2 / 2 = t ^ k * t ^ k / 2 := by ring
      _ ≤ q k := hqk
  have htk : 0 < t ^ k := by positivity
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith [hq1 k]))]
  calc (2 : ℝ) = 2 * Real.sqrt 2 * (t⁻¹) ^ k * (t ^ k / Real.sqrt 2) := by
        rw [inv_pow]; field_simp
    _ ≤ 2 * Real.sqrt 2 * (t⁻¹) ^ k * Real.sqrt (q k) := by gcongr

include hq1 hmono hgrow in
theorem Nsc_geom (i d : ℕ) : Real.sqrt 2 ^ d * Nsc q i ≤ Real.sqrt 2 * Nsc q (i + d) := by
  have hN0 := Nsc_pos hq1 i
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have htwo : ∀ j, 2 * Nsc q j ≤ Nsc q (j + 2) := by
    intro j
    have h1 := hq1 j
    have hg := hgrow j
    unfold Nsc
    have : Real.sqrt (q j) ≤ Real.sqrt (q (j + 2)) := Real.sqrt_le_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (q j)]
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases d with _ | _ | d
    · simp; nlinarith
    · show Real.sqrt 2 ^ (0 + 1) * Nsc q i ≤ Real.sqrt 2 * Nsc q (i + (0 + 1))
      rw [zero_add, pow_one]
      exact mul_le_mul_of_nonneg_left (Nsc_mono hq1 hmono (Nat.le_succ i)) (by positivity)
    · have h := ih d (by omega)
      have hs : Real.sqrt 2 ^ (d + 2) = 2 * Real.sqrt 2 ^ d := by
        rw [pow_add, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
      rw [hs, show i + (d + 2) = (i + d) + 2 by ring]
      have := htwo (i + d)
      nlinarith [Real.sqrt_nonneg 2]

include hq1 hmono hgrow in
theorem Acon_div_summable : Summable (fun k => Acon q k / Nsc q k) := by
  set r := (Real.sqrt 2)⁻¹ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  -- convolution of `ε` with a geometric sequence
  have hf1 : Summable (fun k => ‖eps q k‖) :=
    (eps_summable hq1 hgrow).congr fun k => (Real.norm_of_nonneg (eps_nonneg hq1 k)).symm
  have hg0 : Summable (fun j : ℕ => Real.sqrt 2 * r ^ j) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hg1 : Summable (fun j : ℕ => ‖Real.sqrt 2 * r ^ j‖) :=
    hg0.congr fun j => (Real.norm_of_nonneg (by positivity)).symm
  have hconv : Summable fun n => ∑ kl ∈ antidiagonal n,
      eps q kl.1 * (Real.sqrt 2 * r ^ kl.2) :=
    summable_sum_mul_antidiagonal_of_summable_norm' (R := ℝ) (f := eps q)
      (g := fun j : ℕ => Real.sqrt 2 * r ^ j) hf1 (eps_summable hq1 hgrow) hg1 hg0
  refine (summable_nat_add_iff 1).mp ?_
  refine Summable.of_nonneg_of_le (fun k => div_nonneg (Finset.sum_nonneg fun m _ =>
    mul_nonneg (le_of_lt (Nsc_pos hq1 _)) (eps_nonneg hq1 _)) (le_of_lt (Nsc_pos hq1 _)))
    (fun n => ?_) hconv
  -- `A (n+1) / N (n+1) ≤ ∑_{i+j=n} ε i √2 r^j`
  have hNpos := Nsc_pos hq1 (n + 1)
  rw [div_le_iff₀ hNpos, Acon, Finset.sum_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm' : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  -- `N (m+1) ≤ √2 r^(n-m) N (n+1)`
  have hg := Nsc_geom hq1 hmono hgrow (m + 1) (n - m)
  rw [show m + 1 + (n - m) = n + 1 by omega] at hg
  have hpow : Real.sqrt 2 ^ (n - m) * r ^ (n - m) = 1 := by
    rw [← mul_pow, hr, mul_inv_cancel₀ (by positivity), one_pow]
  have hN : Nsc q (m + 1) ≤ Real.sqrt 2 * r ^ (n - m) * Nsc q (n + 1) := by
    have h0 : 0 < Real.sqrt 2 ^ (n - m) := by positivity
    calc Nsc q (m + 1) = r ^ (n - m) * (Real.sqrt 2 ^ (n - m) * Nsc q (m + 1)) := by
          rw [← mul_assoc, mul_comm (r ^ (n - m)), hpow, one_mul]
      _ ≤ r ^ (n - m) * (Real.sqrt 2 * Nsc q (n + 1)) := by gcongr
      _ = Real.sqrt 2 * r ^ (n - m) * Nsc q (n + 1) := by ring
  have he := eps_nonneg hq1 m
  calc Nsc q (m + 1) * eps q m ≤ Real.sqrt 2 * r ^ (n - m) * Nsc q (n + 1) * eps q m :=
        mul_le_mul_of_nonneg_right hN he
    _ = eps q m * (Real.sqrt 2 * r ^ (n - m)) * Nsc q (n + 1) := by ring


include hq1 hmono hgrow in
theorem series_summable (hσ : Summable fun k => eps q k * Real.log (q (k + 1) + 1)) :
    Summable (fun k => 2 * (Acon q k / Nsc q k) +
      eps q k * (1 + Real.log (Nsc q (k + 1) / Nsc q k))) := by
  refine ((Acon_div_summable hq1 hmono hgrow).mul_left 2).add ?_
  have hb : ∀ k, eps q k * (1 + Real.log (Nsc q (k + 1) / Nsc q k)) ≤
      eps q k + 2 * (eps q k * Real.log (q (k + 1) + 1)) := by
    intro k
    have he := eps_nonneg hq1 k
    have hN0 := Nsc_pos hq1 k
    have hN1 : 1 ≤ Nsc q k := by
      have h1 := hq1 k
      have : 1 ≤ Real.sqrt (q k) := by
        rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h1
      unfold Nsc; nlinarith
    -- `log (N(k+1)/N k) ≤ log N(k+1) = (3/2) log q(k+1) ≤ 2 log (q(k+1)+1)`
    have hq' := hq1 (k + 1)
    have hlog1 : Real.log (Nsc q (k + 1) / Nsc q k) ≤ Real.log (Nsc q (k + 1)) := by
      rw [Real.log_div (Nsc_pos hq1 _).ne' hN0.ne']
      linarith [Real.log_nonneg hN1]
    have hlog2 : Real.log (Nsc q (k + 1)) ≤ 2 * Real.log (q (k + 1) + 1) := by
      unfold Nsc
      rw [Real.log_mul (by linarith) (Real.sqrt_pos.mpr (by linarith)).ne', Real.log_sqrt (by linarith)]
      have : Real.log (q (k + 1)) ≤ Real.log (q (k + 1) + 1) :=
        Real.log_le_log (by linarith) (by linarith)
      have h0 : 0 ≤ Real.log (q (k + 1)) := Real.log_nonneg hq'
      linarith
    nlinarith
  exact Summable.of_nonneg_of_le (fun k => mul_nonneg (eps_nonneg hq1 k) (by
      have h1 : Nsc q k ≤ Nsc q (k + 1) := Nsc_mono hq1 hmono (Nat.le_succ k)
      have h2 : 1 ≤ Nsc q (k + 1) / Nsc q k := by
        rw [le_div_iff₀ (Nsc_pos hq1 k)]; linarith
      linarith [Real.log_nonneg h2])) hb ((eps_summable hq1 hgrow).add (hσ.mul_left 2))

/-- `∑_{n ∈ F} 1/n² ≤ 2/N` when every `n ∈ F` is at least `N ≥ 1`. -/
theorem block_sq_bound (F : Finset ℕ) (N : ℝ) (hN : 1 ≤ N) (hF : ∀ n ∈ F, N ≤ (n : ℝ)) :
    ∑ n ∈ F, ((n : ℝ) ^ 2)⁻¹ ≤ 2 / N := by
  set a := ⌈N⌉₊ with ha
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (by
    intro h; have := Nat.le_ceil N; rw [← ha, h] at this; push_cast at this; linarith)
  have hNa : N ≤ (a : ℝ) := Nat.le_ceil N
  set M := F.sup id + 1
  have hsub : F ⊆ Ioo (a - 1) M := by
    intro n hn
    rw [mem_Ioo]
    constructor
    · have : (a : ℝ) ≤ n := by
        have h := hF n hn
        have : a ≤ n := Nat.ceil_le.mpr h
        exact_mod_cast this
      have : a ≤ n := by exact_mod_cast this
      omega
    · have := Finset.le_sup (f := id) hn; simp at this; omega
  calc ∑ n ∈ F, ((n : ℝ) ^ 2)⁻¹ ≤ ∑ n ∈ Ioo (a - 1) M, ((n : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 / (((a - 1 : ℕ) : ℝ) + 1) := sum_Ioo_inv_sq_le (a - 1) M
    _ = 2 / a := by rw [Nat.cast_sub ha1]; push_cast; ring_nf
    _ ≤ 2 / N := div_le_div_of_nonneg_left (by norm_num) (by linarith) hNa

/-- `∑_{n ∈ F} 1/n ≤ 1 + log (N'/N)` when every `n ∈ F` lies in `[N, N')`, `N ≥ 1`. -/
theorem block_harm_bound (F : Finset ℕ) (N N' : ℝ) (hN : 1 ≤ N) (hNN : N ≤ N')
    (hF : ∀ n ∈ F, N ≤ (n : ℝ) ∧ (n : ℝ) < N') :
    ∑ n ∈ F, (n : ℝ)⁻¹ ≤ 1 + Real.log (N' / N) := by
  by_cases hFe : F = ∅
  · subst hFe
    simp only [sum_empty]
    have : 1 ≤ N' / N := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith [Real.log_nonneg this]
  set a := ⌈N⌉₊ with ha
  set b := ⌊N'⌋₊ with hb
  have hNa : N ≤ (a : ℝ) := Nat.le_ceil N
  have ha1 : 1 ≤ a := by
    have : (1 : ℝ) ≤ a := le_trans hN hNa
    exact_mod_cast this
  have hbN' : (b : ℝ) ≤ N' := Nat.floor_le (by linarith)
  have hsub : F ⊆ Icc a b := by
    intro n hn
    obtain ⟨h1, h2⟩ := hF n hn
    rw [mem_Icc]
    exact ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2.le⟩
  obtain ⟨n0, hn0⟩ := Finset.nonempty_iff_ne_empty.mpr hFe
  have hab : a ≤ b := by
    have := hsub hn0; rw [mem_Icc] at this; omega
  have hb1 : 1 ≤ b := le_trans ha1 hab
  -- `∑_{Icc a b} 1/n = H b - H (a-1) ≤ 1 + log b - log a`
  have hsplit : ∑ n ∈ Icc 1 b, (n : ℝ)⁻¹ =
      ∑ n ∈ Icc 1 (a - 1), (n : ℝ)⁻¹ + ∑ n ∈ Icc a b, (n : ℝ)⁻¹ := by
    have h1 : Icc 1 b = Ico 1 (b + 1) := rfl
    have h2 : Icc 1 (a - 1) = Ico 1 a := by
      ext n; simp only [mem_Icc, mem_Ico]; omega
    have h3 : Icc a b = Ico a (b + 1) := rfl
    rw [h1, h2, h3, Finset.sum_Ico_consecutive _ ha1 (by omega)]
  have hHb : ∑ n ∈ Icc 1 b, (n : ℝ)⁻¹ ≤ 1 + Real.log b := by
    have := harmonic_le_one_add_log b
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
    exact this
  have hHa : Real.log a ≤ ∑ n ∈ Icc 1 (a - 1), (n : ℝ)⁻¹ := by
    have := log_add_one_le_harmonic (a - 1)
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
    rw [Nat.sub_add_cancel ha1] at this
    exact this
  calc ∑ n ∈ F, (n : ℝ)⁻¹ ≤ ∑ n ∈ Icc a b, (n : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 + Real.log b - Real.log a := by linarith
    _ ≤ 1 + Real.log (N' / N) := by
        rw [Real.log_div (by linarith) (by linarith)]
        have h1 : Real.log b ≤ Real.log N' :=
          Real.log_le_log (by exact_mod_cast (show 0 < b by omega)) hbN'
        have h2 : Real.log N ≤ Real.log a := Real.log_le_log (by linarith) hNa
        linarith


include hq1 hmono hgrow in
theorem Wfun_summable (hσ : Summable fun k => eps q k * Real.log (q (k + 1) + 1)) :
    Summable (fun n : ℕ => Wfun q n / (1 + (n : ℝ) ^ 2)) := by
  set S : ℕ → ℝ := fun k => 2 * (Acon q k / Nsc q k) +
      eps q k * (1 + Real.log (Nsc q (k + 1) / Nsc q k)) with hS
  have hSs := series_summable hq1 hmono hgrow hσ
  have hS0 : ∀ k, 0 ≤ S k := by
    intro k
    have h1 : 0 ≤ Acon q k / Nsc q k := div_nonneg (Finset.sum_nonneg fun m _ =>
      mul_nonneg (le_of_lt (Nsc_pos hq1 _)) (eps_nonneg hq1 _)) (le_of_lt (Nsc_pos hq1 _))
    have h2 : 0 ≤ Real.log (Nsc q (k + 1) / Nsc q k) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (Nsc_pos hq1 k)]; simpa using Nsc_mono hq1 hmono (Nat.le_succ k)
    have := eps_nonneg hq1 k
    positivity
  set N0 := Nsc q 0
  have hN01 : 1 ≤ N0 := by
    have h1 := hq1 0
    have : 1 ≤ Real.sqrt (q 0) := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h1
    show 1 ≤ q 0 * Real.sqrt (q 0); nlinarith
  set c0 := ∑ n ∈ range ⌈N0⌉₊, Wfun q n
  refine summable_of_sum_le (c := c0 + ∑' k, S k)
    (fun n => div_nonneg (Wfun_nonneg hq1 n) (by positivity)) (fun u => ?_)
  rw [← Finset.sum_filter_add_sum_filter_not u (fun n : ℕ => (n : ℝ) < N0)]
  apply add_le_add
  · -- small `n`
    calc ∑ n ∈ u.filter (fun n : ℕ => (n : ℝ) < N0), Wfun q n / (1 + (n : ℝ) ^ 2)
        ≤ ∑ n ∈ u.filter (fun n : ℕ => (n : ℝ) < N0), Wfun q n := by
          refine Finset.sum_le_sum fun n _ => ?_
          exact div_le_self (Wfun_nonneg hq1 n) (by nlinarith [sq_nonneg (n : ℝ)])
      _ ≤ c0 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => Wfun_nonneg hq1 n)
          intro n hn
          rw [mem_filter] at hn
          rw [mem_range]
          exact Nat.lt_ceil.mpr hn.2
  · -- large `n`, grouped by scale
    set uf := u.filter (fun n : ℕ => ¬ (n : ℝ) < N0)
    have hbig : ∀ n ∈ uf, N0 ≤ (n : ℝ) := by
      intro n hn; rw [mem_filter] at hn; exact not_lt.mp hn.2
    have hstep : ∀ n ∈ uf, Wfun q n / (1 + (n : ℝ) ^ 2) ≤
        Acon q (sc q n) * ((n : ℝ) ^ 2)⁻¹ + eps q (sc q n) * (n : ℝ)⁻¹ := by
      intro n hn
      have hn1 : (1 : ℝ) ≤ n := le_trans hN01 (hbig n hn)
      have hW := Wfun_le hq1 hmono hgrow n (hbig n hn)
      have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
      calc Wfun q n / (1 + (n : ℝ) ^ 2) ≤ Wfun q n / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (Wfun_nonneg hq1 n) hn2 (by linarith)
        _ ≤ (Acon q (sc q n) + n * eps q (sc q n)) / (n : ℝ) ^ 2 := by gcongr
        _ = Acon q (sc q n) * ((n : ℝ) ^ 2)⁻¹ + eps q (sc q n) * (n : ℝ)⁻¹ := by
            field_simp
    calc ∑ n ∈ uf, Wfun q n / (1 + (n : ℝ) ^ 2)
        ≤ ∑ n ∈ uf, (Acon q (sc q n) * ((n : ℝ) ^ 2)⁻¹ + eps q (sc q n) * (n : ℝ)⁻¹) :=
          Finset.sum_le_sum hstep
      _ = ∑ k ∈ uf.image (fun n : ℕ => sc q (n : ℝ)), ∑ n ∈ uf.filter (fun n : ℕ => sc q (n : ℝ) = k),
            (Acon q k * ((n : ℝ) ^ 2)⁻¹ + eps q k * (n : ℝ)⁻¹) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun n : ℕ => sc q (n : ℝ))
            (fun n hn => Finset.mem_image.mpr ⟨n, hn, rfl⟩)]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n hn => ?_
          rw [(mem_filter.mp hn).2]
      _ ≤ ∑ k ∈ uf.image (fun n : ℕ => sc q (n : ℝ)), S k := by
          refine Finset.sum_le_sum fun k _ => ?_
          set F := uf.filter (fun n : ℕ => sc q (n : ℝ) = k)
          have hFk : ∀ n ∈ F, Nsc q k ≤ (n : ℝ) ∧ (n : ℝ) < Nsc q (k + 1) := by
            intro n hn
            obtain ⟨hnu, hnk⟩ := mem_filter.mp hn
            rw [← hnk]
            exact ⟨sc_le hq1 hmono hgrow n (hbig n hnu), sc_lt hq1 hmono hgrow n⟩
          have hNk1 : 1 ≤ Nsc q k := le_trans hN01 (Nsc_mono hq1 hmono (Nat.zero_le k))
          have h1 := block_sq_bound F (Nsc q k) hNk1 (fun n hn => (hFk n hn).1)
          have h2 := block_harm_bound F (Nsc q k) (Nsc q (k + 1)) hNk1
            (Nsc_mono hq1 hmono (Nat.le_succ k)) hFk
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have hA0 : 0 ≤ Acon q k := Finset.sum_nonneg fun m _ =>
            mul_nonneg (le_of_lt (Nsc_pos hq1 _)) (eps_nonneg hq1 _)
          have he0 := eps_nonneg hq1 k
          calc Acon q k * ∑ n ∈ F, ((n : ℝ) ^ 2)⁻¹ + eps q k * ∑ n ∈ F, (n : ℝ)⁻¹
              ≤ Acon q k * (2 / Nsc q k) + eps q k * (1 + Real.log (Nsc q (k + 1) / Nsc q k)) :=
                add_le_add (mul_le_mul_of_nonneg_left h1 hA0) (mul_le_mul_of_nonneg_left h2 he0)
            _ = S k := by rw [hS]; ring
      _ ≤ ∑' k, S k := hSs.sum_le_tsum _ (fun k _ => hS0 k)

end Summability

section Conclusion

variable {q : ℕ → ℝ} (hq1 : ∀ k, 1 ≤ q k) (hmono : ∀ k, q k ≤ q (k + 1))
  (hgrow : ∀ k, 2 * q k ≤ q (k + 2))

/-- The weight `ω n = C (n^(2/3) + W n)`. -/
noncomputable def omega (q : ℕ → ℝ) (C : ℝ) (n : ℕ) : ℝ :=
  C * ((n : ℝ) ^ (2 / 3 : ℝ) + Wfun q n)

include hq1 hmono hgrow in
theorem omega_beurling (C : ℝ) (hC : 0 ≤ C)
    (hσ : Summable fun k => eps q k * Real.log (q (k + 1) + 1)) :
    BeurlingWeight (omega q C) := by
  have hP0 : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [omega, Wfun_zero, Real.zero_rpow (show (2 / 3 : ℝ) ≠ 0 by norm_num)]
  · intro n; exact mul_nonneg hC (add_nonneg (hP0 n) (Wfun_nonneg hq1 n))
  · intro m n hmn
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ (Wfun_mono hmn)) hC
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmn) (by norm_num)
  · intro m n
    unfold omega
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have hP : ((m + n : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ (m : ℝ) ^ (2 / 3 : ℝ) + (n : ℝ) ^ (2 / 3 : ℝ) := by
      have := NNReal.rpow_add_le_add_rpow (m : NNReal) (n : NNReal) (p := 2 / 3)
        (by norm_num) (by norm_num)
      have h := congrArg (fun x : NNReal => (x : ℝ)) (rfl : (m : NNReal) = m)
      exact_mod_cast this
    have hW := Wfun_subadd hq1 hmono hgrow m n
    linarith
  · have hP : Summable (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) / (1 + (n : ℝ) ^ 2)) := by
      refine Summable.of_nonneg_of_le (fun n => div_nonneg (hP0 n) (by positivity)) (fun n => ?_)
        ((Real.summable_nat_rpow.mpr (show (2 / 3 : ℝ) - 2 < -1 by norm_num)).add
          (summable_of_ne_finset_zero (s := {0}) (f := fun n : ℕ => if n = 0 then (1 : ℝ) else 0)
            (fun n hn => by simp at hn; simp [hn])))
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        simp only [Nat.cast_zero, Real.zero_rpow (show (2 / 3 : ℝ) ≠ 0 by norm_num), zero_div]
        positivity
      · have hn : (1 : ℝ) ≤ n := by exact_mod_cast hpos
        have hne : n ≠ 0 := by omega
        simp only [hne, if_false, add_zero]
        rw [div_le_iff₀ (by positivity), Real.rpow_sub (by linarith), Real.rpow_two]
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith [hP0 n]
    have hW := Wfun_summable hq1 hmono hgrow hσ
    refine ((hP.add hW).mul_left C).congr fun n => ?_
    unfold omega; ring

include hq1 hmono hgrow in
/-- **Domination.** If `log (1 + a n) ≤ C (n^(2/3) + n ε k)` on every scale `N k ≤ n < N(k+1)`,
then `a n ≤ M exp (ω n)` for all `n`. -/
theorem dominated (C : ℝ) (hC : 0 ≤ C) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hbound : ∀ (n k : ℕ), Nsc q k ≤ (n : ℝ) → (n : ℝ) < Nsc q (k + 1) →
      Real.log (1 + a n) ≤ C * ((n : ℝ) ^ (2 / 3 : ℝ) + n * eps q k)) :
    ∃ M, ∀ n, a n ≤ M * Real.exp (omega q C n) := by
  set N0 := Nsc q 0
  set B := ∑ m ∈ range ⌈N0⌉₊, a m
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun m _ => ha m
  refine ⟨1 + B, fun n => ?_⟩
  have hω0 : 0 ≤ omega q C n := mul_nonneg hC (add_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Wfun_nonneg hq1 n))
  have hexp1 : 1 ≤ Real.exp (omega q C n) := Real.one_le_exp hω0
  by_cases hn : (n : ℝ) < N0
  · have : a n ≤ B := Finset.single_le_sum (fun m _ => ha m)
      (mem_range.mpr (Nat.lt_ceil.mpr hn))
    nlinarith
  · have hn' : N0 ≤ (n : ℝ) := not_lt.mp hn
    have hb := hbound n (sc q n) (sc_le hq1 hmono hgrow n hn') (sc_lt hq1 hmono hgrow n)
    -- `n ε(sc n) = w n ≤ W n`
    have hw : (n : ℝ) * eps q (sc q n) ≤ Wfun q n := by
      have := Wfun_ge (q := q) n n le_rfl
      unfold wfun eslope at this
      rw [if_pos hn'] at this
      exact this
    have h1 : Real.log (1 + a n) ≤ omega q C n := by
      unfold omega
      exact hb.trans (mul_le_mul_of_nonneg_left (by linarith) hC)
    have h2 : 1 + a n ≤ Real.exp (omega q C n) := by
      calc 1 + a n = Real.exp (Real.log (1 + a n)) := (Real.exp_log (by linarith [ha n])).symm
        _ ≤ Real.exp (omega q C n) := Real.exp_le_exp.mpr h1
    nlinarith


/-- `log (x + 2) ≤ 9 x^(2/3)` for `x ≥ 1`. -/
theorem log_add_two_le (x : ℝ) (hx : 1 ≤ x) : Real.log (x + 2) ≤ 9 * x ^ (2 / 3 : ℝ) := by
  have h1 := Real.log_le_rpow_div (show 0 ≤ x + 2 by linarith) (show (0 : ℝ) < 1 / 3 by norm_num)
  have h2 : (x + 2) ^ (1 / 3 : ℝ) ≤ (3 * x) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have h3 : (3 * x) ^ (1 / 3 : ℝ) = 3 ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ) :=
    Real.mul_rpow (by norm_num) (by linarith)
  have h4 : (3 : ℝ) ^ (1 / 3 : ℝ) ≤ 3 := by
    calc (3 : ℝ) ^ (1 / 3 : ℝ) ≤ 3 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 3 := Real.rpow_one 3
  have h5 : x ^ (1 / 3 : ℝ) ≤ x ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have h6 : 0 ≤ x ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [h3] at h2
  have : Real.log (x + 2) ≤ 3 * (3 * x ^ (1 / 3 : ℝ)) := by
    calc Real.log (x + 2) ≤ (x + 2) ^ (1 / 3 : ℝ) / (1 / 3) := h1
      _ = 3 * (x + 2) ^ (1 / 3 : ℝ) := by ring
      _ ≤ 3 * (3 ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ)) := by gcongr
      _ ≤ 3 * (3 * x ^ (1 / 3 : ℝ)) := by gcongr
  linarith

include hq1 hmono hgrow in
/-- **Reduction of the [CGMU] Corollary 3.17 bound to scale-wise form.** -/
theorem cgmu_to_scale (K : ℝ) (hK : 0 ≤ K) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hcgmu : ∀ (k n : ℕ), (n : ℝ) ≤ Nsc q (k + 1) →
      Real.log (1 + a n) ≤ K * (q k + n / q k * Real.log (q k + 1) +
        (n + q (k + 1)) / q (k + 1) * Real.log (n + 2))) :
    ∀ (n k : ℕ), Nsc q k ≤ (n : ℝ) → (n : ℝ) < Nsc q (k + 1) →
      Real.log (1 + a n) ≤ (10 * K) * ((n : ℝ) ^ (2 / 3 : ℝ) + n * eps q k) := by
  intro n k hlo hhi
  have hb := hcgmu k n hhi.le
  have hqk := hq1 k
  have hqk1 := hq1 (k + 1)
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ Nsc q k := by
      have : 1 ≤ Real.sqrt (q k) := by
        rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hqk
      unfold Nsc; nlinarith
    linarith
  -- `q k ≤ n^(2/3)`
  have hq23 : q k ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 : q k ^ (3 / 2 : ℝ) ≤ n := by
      have : q k ^ (3 / 2 : ℝ) = Nsc q k := by
        unfold Nsc
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
          ← Real.sqrt_eq_rpow]
      linarith
    calc q k = (q k ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  -- `(n / q(k+1)) log (n+2) ≤ 2 n ε k`
  have hlogn : Real.log (n + 2) ≤ 2 * Real.log (q (k + 1) + 1) := by
    have e : 2 * Real.log (q (k + 1) + 1) = Real.log ((q (k + 1) + 1) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [e]
    apply Real.log_le_log (by linarith)
    have : (n : ℝ) < q (k + 1) * Real.sqrt (q (k + 1)) := hhi
    have hs : Real.sqrt (q (k + 1)) ≤ q (k + 1) := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    nlinarith
  have hepsk : eps q (k + 1) ≤ eps q k := eps_antitone hq1 hmono (Nat.le_succ k)
  have hcross : (n : ℝ) / q (k + 1) * Real.log (n + 2) ≤ 2 * (n * eps q k) := by
    calc (n : ℝ) / q (k + 1) * Real.log (n + 2) ≤ (n : ℝ) / q (k + 1) * (2 * Real.log (q (k + 1) + 1)) := by
          gcongr
      _ = 2 * (n * eps q (k + 1)) := by unfold eps; ring
      _ ≤ 2 * (n * eps q k) := by gcongr
  have hlog9 := log_add_two_le (n : ℝ) hn1
  have hsplit : ((n : ℝ) + q (k + 1)) / q (k + 1) * Real.log (n + 2) =
      (n : ℝ) / q (k + 1) * Real.log (n + 2) + Real.log (n + 2) := by
    field_simp
  have heps : (n : ℝ) / q k * Real.log (q k + 1) = n * eps q k := by unfold eps; ring
  rw [hsplit, heps] at hb
  have hne : 0 ≤ (n : ℝ) * eps q k := mul_nonneg (by linarith) (eps_nonneg hq1 k)
  calc Real.log (1 + a n) ≤ K * (q k + n * eps q k + ((n : ℝ) / q (k + 1) * Real.log (n + 2) +
        Real.log (n + 2))) := hb
    _ ≤ K * ((n : ℝ) ^ (2 / 3 : ℝ) + n * eps q k + (2 * (n * eps q k) +
        9 * (n : ℝ) ^ (2 / 3 : ℝ))) := by gcongr
    _ ≤ 10 * K * ((n : ℝ) ^ (2 / 3 : ℝ) + n * eps q k) := by
        have : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
        nlinarith

include hq1 hmono hgrow in
/-- The paper's `σ(α) = ∑ log q_k log q_{k+1} / q_k < ∞` implies the summability used here. -/
theorem sigma_summable_of_paper
    (hσ : Summable fun k => Real.log (q k) * Real.log (q (k + 1)) / q k) :
    Summable fun k => eps q k * Real.log (q (k + 1) + 1) := by
  have h2 : ∀ k, 2 ≤ q (k + 2) := fun k => by linarith [hgrow k, hq1 k]
  have hlog : ∀ x : ℝ, 2 ≤ x → Real.log (x + 1) ≤ 2 * Real.log x := by
    intro x hx
    rw [← Real.log_rpow (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    exact Real.log_le_log (by linarith) (by nlinarith)
  refine (summable_nat_add_iff 2).mp ?_
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (eps_nonneg hq1 _)
    (Real.log_nonneg (by linarith [hq1 (k + 2 + 1)]))) (fun k => ?_)
    (((summable_nat_add_iff 2).mpr hσ).mul_left 4)
  have hk := h2 k
  have hk1 : 2 ≤ q (k + 2 + 1) := le_trans hk (hmono (k + 2))
  have l1 := hlog _ hk
  have l2 := hlog _ hk1
  have p1 : 0 ≤ Real.log (q (k + 2) + 1) := Real.log_nonneg (by linarith)
  have p2 : 0 ≤ Real.log (q (k + 2)) := Real.log_nonneg (by linarith)
  have p3 : 0 ≤ Real.log (q (k + 2 + 1)) := Real.log_nonneg (by linarith)
  have hq0 : 0 < q (k + 2) := by linarith
  show eps q (k + 2) * Real.log (q (k + 2 + 1) + 1) ≤
    4 * (Real.log (q (k + 2)) * Real.log (q (k + 2 + 1)) / q (k + 2))
  unfold eps
  rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff_of_pos_right hq0]
  nlinarith

include hq1 hmono hgrow in
/-- **Theorem 1.1(i), analytic core.** If `σ(α) < ∞` and the orbit norms `a n` (`n ∈ ℤ`) satisfy
the bound of [CGMU, Corollary 3.17] on every scale, then they are dominated by a Beurling
sequence `ρ`. Combined with Atzmon's theorem ([CGMU, Theorem 3.6]) this gives the hyperinvariant
subspace. -/
theorem bishop_beurling_domination
    (hσ : Summable fun k => Real.log (q k) * Real.log (q (k + 1)) / q k)
    (K : ℝ) (hK : 0 ≤ K) (a : ℤ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hcgmu : ∀ (k : ℕ) (n : ℤ), ((n.natAbs : ℕ) : ℝ) ≤ Nsc q (k + 1) →
      Real.log (1 + a n) ≤ K * (q k + (n.natAbs : ℝ) / q k * Real.log (q k + 1) +
        ((n.natAbs : ℝ) + q (k + 1)) / q (k + 1) * Real.log ((n.natAbs : ℝ) + 2))) :
    ∃ ρ : ℤ → ℝ, ρ 0 = 1 ∧ (∀ n, 1 ≤ ρ n) ∧ (∀ m n, ρ (m + n) ≤ ρ m * ρ n) ∧
      Summable (fun n : ℤ => Real.log (ρ n) / (1 + (n : ℝ) ^ 2)) ∧
      ∃ M, ∀ n, a n ≤ M * ρ n := by
  have hσ' := sigma_summable_of_paper hq1 hmono hgrow hσ
  -- symmetrise
  set a' : ℕ → ℝ := fun m => max (a m) (a (-(m : ℤ)))
  have ha' : ∀ m, 0 ≤ a' m := fun m => le_max_of_le_left (ha _)
  have hcg' : ∀ (k n : ℕ), (n : ℝ) ≤ Nsc q (k + 1) →
      Real.log (1 + a' n) ≤ K * (q k + n / q k * Real.log (q k + 1) +
        (n + q (k + 1)) / q (k + 1) * Real.log (n + 2)) := by
    intro k n hn
    rcases le_total (a n) (a (-(n : ℤ))) with h | h
    · have : a' n = a (-(n : ℤ)) := max_eq_right h
      rw [this]
      have := hcgmu k (-(n : ℤ)) (by simpa using hn)
      simpa using this
    · have : a' n = a n := max_eq_left h
      rw [this]
      have := hcgmu k (n : ℤ) (by simpa using hn)
      simpa using this
  have hscale := cgmu_to_scale hq1 hmono hgrow K hK a' ha' hcg'
  obtain ⟨M, hM⟩ := dominated hq1 hmono hgrow (10 * K) (by positivity) a' ha' hscale
  have hω := omega_beurling hq1 hmono hgrow (10 * K) (by positivity) hσ'
  obtain ⟨h0, h1, h2, h3⟩ := beurling_int hω
  refine ⟨fun n => Real.exp (omega q (10 * K) n.natAbs), h0, h1, h2, h3, M, fun n => ?_⟩
  have := hM n.natAbs
  have hle : a n ≤ a' n.natAbs := by
    show a n ≤ max (a (n.natAbs : ℤ)) (a (-(n.natAbs : ℤ)))
    rcases Int.natAbs_eq n with h | h
    · conv_lhs => rw [h]
      exact le_max_left _ _
    · conv_lhs => rw [h]
      exact le_max_right _ _
  exact hle.trans this

end Conclusion

end MathFormal.Subspace.Bishop
