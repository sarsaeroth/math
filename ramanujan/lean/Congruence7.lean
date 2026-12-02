import Congruence5

/-!
# Ramanujan's congruence `p(7n + 5) ≡ 0 (mod 7)`

Same template as `Congruence5`, with `E^6 = E^3 * E^3` and Jacobi's identity
used twice: if `m(m+1)/2 + m'(m'+1)/2 ≡ 5 (mod 7)` then `7 ∣ 2m+1`, so every coefficient of
`X^{7n+5}` in `E^6` is divisible by `7`; modulo `7`, `E^7` only has exponents divisible by `7`,
and `E^6 = E^7 * P`.
-/

open PowerSeries Finset

namespace Ramanujan

/-- Every coefficient of `X^{7n+5}` in `E^3 * E^3` is divisible by `7`. -/
theorem seven_dvd_coeff_jacobiSeries_mul_jacobiSeries (n : ℕ) :
    (7 : ℤ) ∣ coeff (7 * n + 5) (jacobiSeries * jacobiSeries) := by
  rw [coeff_mul]
  apply dvd_sum
  rintro ⟨i, j⟩ hij
  have hij' : i + j = 7 * n + 5 := mem_antidiagonal.mp hij
  change (7 : ℤ) ∣ coeff i jacobiSeries * coeff j jacobiSeries
  by_cases hi : ∃ m, tri (m + 1) = i
  swap
  · simp only [not_exists] at hi
    rw [coeff_jacobiSeries_eq_zero hi, zero_mul]
    exact dvd_zero _
  by_cases hj : ∃ m, tri (m + 1) = j
  swap
  · simp only [not_exists] at hj
    rw [coeff_jacobiSeries_eq_zero hj, mul_zero]
    exact dvd_zero _
  obtain ⟨m, rfl⟩ := hi
  obtain ⟨m', rfl⟩ := hj
  rw [coeff_jacobiSeries_tri, coeff_jacobiSeries_tri, jacobiCoeff]
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_right
  have hm : 2 * (tri (m + 1) : ℤ) + ((m : ℤ) + 1) = ((m : ℤ) + 1) * ((m : ℤ) + 1) := by
    exact_mod_cast two_mul_tri_add (m + 1)
  have hm' : 2 * (tri (m' + 1) : ℤ) + ((m' : ℤ) + 1) = ((m' : ℤ) + 1) * ((m' : ℤ) + 1) := by
    exact_mod_cast two_mul_tri_add (m' + 1)
  have hsum : (tri (m + 1) : ℤ) + (tri (m' + 1) : ℤ) = 7 * (n : ℤ) + 5 := by
    exact_mod_cast hij'
  have hz : (m : ℤ) * ((m : ℤ) + 1) + (m' : ℤ) * ((m' : ℤ) + 1) = 2 * (7 * (n : ℤ) + 5) := by
    linear_combination 2 * hsum - hm - hm'
  have hz7 := congrArg (Int.cast : ℤ → ZMod 7) hz
  push_cast at hz7
  have h7 : (7 : ZMod 7) = 0 := by decide
  have hz7' : (m : ZMod 7) * ((m : ZMod 7) + 1) + (m' : ZMod 7) * ((m' : ZMod 7) + 1) = 3 := by
    linear_combination hz7 + (2 * (n : ZMod 7) + 1) * h7
  have key : ∀ a b : ZMod 7, a * (a + 1) + b * (b + 1) = 3 → 2 * a + 1 = 0 := by decide
  have hm7 : ((2 * (m : ℤ) + 1 : ℤ) : ZMod 7) = 0 := by
    push_cast
    exact key _ _ hz7'
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hm7

/-! ### Reduction modulo 7 -/

/-- Reduction of integer power series modulo `7`. -/
noncomputable abbrev red7 : ℤ⟦X⟧ →+* (ZMod 7)⟦X⟧ := PowerSeries.map (Int.castRingHom (ZMod 7))

lemma one_sub_pow_seven (Y : (ZMod 7)⟦X⟧) : (1 - Y) ^ 7 = 1 - Y ^ 7 := by
  have h7 : (7 : (ZMod 7)⟦X⟧) = 0 := by
    rw [show (7 : (ZMod 7)⟦X⟧) = C (7 : ZMod 7) from (map_ofNat C 7).symm,
      show (7 : ZMod 7) = 0 by decide, map_zero]
  linear_combination (-Y + 3 * Y ^ 2 - 5 * Y ^ 3 + 5 * Y ^ 4 - 3 * Y ^ 5 + Y ^ 6) * h7

/-- A power series supported on exponents divisible by `7`. -/
def Supp7 (f : (ZMod 7)⟦X⟧) : Prop := ∀ i, ¬ 7 ∣ i → coeff i f = 0

lemma supp7_one : Supp7 1 := fun i hi ↦ by
  have h0 : i ≠ 0 := by rintro rfl; simp at hi
  simp [coeff_one, h0]

lemma supp7_mul {f g : (ZMod 7)⟦X⟧} (hf : Supp7 f) (hg : Supp7 g) : Supp7 (f * g) := by
  intro i hi
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨a, b⟩ hab
  have hab' : a + b = i := mem_antidiagonal.mp hab
  change coeff a f * coeff b g = 0
  by_cases ha : 7 ∣ a
  · have hb : ¬ 7 ∣ b := fun hb ↦ hi (hab' ▸ dvd_add ha hb)
    rw [hg b hb, mul_zero]
  · rw [hf a ha, zero_mul]

lemma supp7_term (j : ℕ) : Supp7 (1 - X ^ (7 * (j + 1))) := by
  intro i hi
  have h0 : i ≠ 0 := by rintro rfl; simp at hi
  have h1 : i ≠ 7 * (j + 1) := by rintro rfl; simp at hi
  simp [coeff_one, coeff_X_pow, h0, h1]

lemma supp7_prod (m : ℕ) : Supp7 (∏ j ∈ range m, (1 - X ^ (7 * (j + 1)))) :=
  prod_induction _ Supp7 (fun _ _ ↦ supp7_mul) supp7_one (fun j _ ↦ supp7_term j)

/-- Modulo `7`, `E^7` only has exponents divisible by `7` (Frobenius). -/
lemma supp7_red7_pow_seven : Supp7 (red7 (pentagonalSeries ℤ) ^ 7) := by
  intro i hi
  have hd7 : (X : ℤ⟦X⟧) ^ (i + 1) ∣ pentagonalSeries ℤ ^ 7 - eulerProd i ^ 7 :=
    dvd_trans (X_pow_dvd_pentagonalSeries_sub i) (sub_dvd_pow_sub_pow _ _ 7)
  have hd7' := map_dvd red7 hd7
  rw [map_pow, map_X, map_sub, map_pow, map_pow] at hd7'
  have hc := X_pow_dvd_iff.mp hd7' i (by omega)
  rw [map_sub, sub_eq_zero] at hc
  rw [hc]
  have : red7 (eulerProd i) ^ 7 = ∏ j ∈ range i, (1 - X ^ (7 * (j + 1))) := by
    rw [eulerProd, map_prod, ← prod_pow]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [map_sub, map_one, map_pow, map_X, one_sub_pow_seven, ← pow_mul, mul_comm]
  rw [this]
  exact supp7_prod i i hi

lemma coeff_zero_red7_pow_seven : coeff 0 (red7 (pentagonalSeries ℤ) ^ 7) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_pentagonalSeries, map_one, one_pow]

theorem coeff_red7_partitionSeries (n : ℕ) : coeff (7 * n + 5) (red7 partitionSeries) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hep : red7 (pentagonalSeries ℤ) * red7 partitionSeries = 1 := by
    rw [← map_mul, pentagonalSeries_mul_partitionSeries, map_one]
  have h6 : red7 (pentagonalSeries ℤ) ^ 6 =
      red7 (pentagonalSeries ℤ) ^ 7 * red7 partitionSeries := by
    calc red7 (pentagonalSeries ℤ) ^ 6
        = red7 (pentagonalSeries ℤ) ^ 6 * (red7 (pentagonalSeries ℤ) * red7 partitionSeries) := by
          rw [hep, mul_one]
      _ = red7 (pentagonalSeries ℤ) ^ 7 * red7 partitionSeries := by ring
  have hz : coeff (7 * n + 5) (red7 (pentagonalSeries ℤ) ^ 6) = 0 := by
    rw [← map_pow, show pentagonalSeries ℤ ^ 6 = jacobiSeries * jacobiSeries by
      rw [← pentagonalSeries_pow_three]; ring, coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr
      (by exact_mod_cast seven_dvd_coeff_jacobiSeries_mul_jacobiSeries n)
  rw [h6, coeff_mul, sum_eq_single (0, 7 * n + 5)] at hz
  · rwa [coeff_zero_red7_pow_seven, one_mul] at hz
  · rintro ⟨a, b⟩ hab hne
    have hab' : a + b = 7 * n + 5 := mem_antidiagonal.mp hab
    by_cases ha : 7 ∣ a
    · obtain ⟨u, rfl⟩ := ha
      have hu : u ≠ 0 := by
        rintro rfl
        exact hne (Prod.ext (by simp) (show b = 7 * n + 5 by omega))
      have hb : b = 7 * (n - u) + 5 := by omega
      rw [hb, ih (n - u) (by omega), mul_zero]
    · rw [supp7_red7_pow_seven a ha, zero_mul]
  · intro h
    exact absurd (mem_antidiagonal.mpr (by simp)) h

/-- **Ramanujan's congruence**: `p(7n + 5) ≡ 0 (mod 7)`. -/
theorem ramanujan_congr_seven (n : ℕ) : 7 ∣ Fintype.card (Nat.Partition (7 * n + 5)) := by
  have h := coeff_red7_partitionSeries n
  rw [coeff_map, partitionSeries, coeff_mk, eq_intCast, Int.cast_natCast] at h
  exact (ZMod.natCast_eq_zero_iff _ _).mp h

end Ramanujan
