import Jacobi
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Data.ZMod.Basic

/-!
# Ramanujan's congruence `p(5n + 4) ≡ 0 (mod 5)`

Let `E = ∏ (1 - X^(n+1))` and `P = ∑ p(n) X^n`, so that `E * P = 1`.

* Euler's pentagonal theorem (Mathlib) and Jacobi's identity (`Ramanujan.Jacobi`) give
  `E^4 = E * E^3 = (∑ (-1)^k X^{k(3k-1)/2}) * (∑ (-1)^m (2m+1) X^{m(m+1)/2})`.
  If `k(3k-1)/2 + m(m+1)/2 ≡ 4 (mod 5)` then `5 ∣ 2m+1`, so every coefficient of `X^{5n+4}`
  in `E^4` is divisible by `5`.
* Modulo `5`, `E^5 = ∏ (1 - X^{5(n+1)})` only has exponents divisible by `5` and constant
  term `1`; since `E^4 = E^5 * P`, strong induction gives `p(5n+4) ≡ 0 (mod 5)`.
-/

open PowerSeries Finset
open scoped PowerSeries.WithPiTopology

namespace Ramanujan

/-- The partition generating function `∑ p(n) X^n`, with `p(n) = #(Nat.Partition n)`. -/
noncomputable def partitionSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (Fintype.card (Nat.Partition n) : ℤ)

/-- `∏ (1 - X^(n+1)) * ∑ p(n) X^n = 1`. -/
theorem pentagonalSeries_mul_partitionSeries : pentagonalSeries ℤ * partitionSeries = 1 := by
  have hP := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (fun _ ↦ True)
  have hcard : (PowerSeries.mk fun n ↦
      ((Nat.Partition.restricted n (fun _ ↦ True)).card : ℤ)) = partitionSeries := by
    ext n
    simp [partitionSeries, Nat.Partition.restricted]
  rw [hcard] at hP
  simp only [↓reduceIte] at hP
  have h := (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ).mul hP
  have h1 : (fun i ↦ (1 - X ^ (i + 1) : ℤ⟦X⟧) * ∑' j : ℕ, X ^ ((i + 1) * j)) = fun _ ↦ 1 := by
    funext i
    simp_rw [pow_mul]
    exact PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero (by simp)
  have h2 : HasProd (fun _ : ℕ ↦ (1 : ℤ⟦X⟧)) (pentagonalSeries ℤ * partitionSeries) := by
    convert h using 1
    exact h1.symm
  exact h2.unique hasProd_one

/-- Every coefficient of `X^{5n+4}` in `E * E^3` is divisible by `5`. -/
theorem five_dvd_coeff_pentagonalSeries_mul_jacobiSeries (n : ℕ) :
    (5 : ℤ) ∣ coeff (5 * n + 4) (pentagonalSeries ℤ * jacobiSeries) := by
  rw [coeff_mul]
  apply dvd_sum
  rintro ⟨i, j⟩ hij
  have hij' : i + j = 5 * n + 4 := mem_antidiagonal.mp hij
  change (5 : ℤ) ∣ coeff i (pentagonalSeries ℤ) * coeff j jacobiSeries
  by_cases hi : i ∈ Set.range pentagonal
  swap
  · rw [coeff_pentagonalSeries_eq_zero ℤ hi, zero_mul]
    exact dvd_zero _
  by_cases hj : ∃ m, tri (m + 1) = j
  swap
  · simp only [not_exists] at hj
    rw [coeff_jacobiSeries_eq_zero hj, mul_zero]
    exact dvd_zero _
  obtain ⟨k, rfl⟩ := hi
  obtain ⟨m, rfl⟩ := hj
  rw [coeff_jacobiSeries_tri, jacobiCoeff]
  apply dvd_mul_of_dvd_right
  apply dvd_mul_of_dvd_right
  have hk := two_mul_natCast_pentagonal k
  have hm : 2 * (tri (m + 1) : ℤ) + ((m : ℤ) + 1) = ((m : ℤ) + 1) * ((m : ℤ) + 1) := by
    exact_mod_cast two_mul_tri_add (m + 1)
  have hsum : (pentagonal k : ℤ) + (tri (m + 1) : ℤ) = 5 * (n : ℤ) + 4 := by
    exact_mod_cast hij'
  have hz : k * (3 * k - 1) + (m : ℤ) * ((m : ℤ) + 1) = 2 * (5 * (n : ℤ) + 4) := by
    linear_combination 2 * hsum - hk - hm
  have hz5 := congrArg (Int.cast : ℤ → ZMod 5) hz
  push_cast at hz5
  have h5 : (5 : ZMod 5) = 0 := by decide
  have hz5' : (k : ZMod 5) * (3 * k - 1) + (m : ZMod 5) * ((m : ZMod 5) + 1) = 3 := by
    linear_combination hz5 + (2 * (n : ZMod 5) + 1) * h5
  have key : ∀ a b : ZMod 5, a * (3 * a - 1) + b * (b + 1) = 3 → 2 * b + 1 = 0 := by decide
  have hm5 : ((2 * (m : ℤ) + 1 : ℤ) : ZMod 5) = 0 := by
    push_cast
    exact key _ _ hz5'
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hm5

/-! ### Reduction modulo 5 -/

/-- Reduction of integer power series modulo `5`. -/
noncomputable abbrev red5 : ℤ⟦X⟧ →+* (ZMod 5)⟦X⟧ := PowerSeries.map (Int.castRingHom (ZMod 5))

lemma one_sub_pow_five (Y : (ZMod 5)⟦X⟧) : (1 - Y) ^ 5 = 1 - Y ^ 5 := by
  have h5 : (5 : (ZMod 5)⟦X⟧) = 0 := by
    rw [show (5 : (ZMod 5)⟦X⟧) = C (5 : ZMod 5) from (map_ofNat C 5).symm,
      show (5 : ZMod 5) = 0 by decide, map_zero]
  linear_combination (-Y + 2 * Y ^ 2 - 2 * Y ^ 3 + Y ^ 4) * h5

/-- A power series supported on exponents divisible by `5`. -/
def Supp5 (f : (ZMod 5)⟦X⟧) : Prop := ∀ i, ¬ 5 ∣ i → coeff i f = 0

lemma supp5_one : Supp5 1 := fun i hi ↦ by
  have h0 : i ≠ 0 := by rintro rfl; simp at hi
  simp [coeff_one, h0]

lemma supp5_mul {f g : (ZMod 5)⟦X⟧} (hf : Supp5 f) (hg : Supp5 g) : Supp5 (f * g) := by
  intro i hi
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨a, b⟩ hab
  have hab' : a + b = i := mem_antidiagonal.mp hab
  change coeff a f * coeff b g = 0
  by_cases ha : 5 ∣ a
  · have hb : ¬ 5 ∣ b := fun hb ↦ hi (hab' ▸ dvd_add ha hb)
    rw [hg b hb, mul_zero]
  · rw [hf a ha, zero_mul]

lemma supp5_term (j : ℕ) : Supp5 (1 - X ^ (5 * (j + 1))) := by
  intro i hi
  have h0 : i ≠ 0 := by rintro rfl; simp at hi
  have h1 : i ≠ 5 * (j + 1) := by rintro rfl; simp at hi
  simp [coeff_one, coeff_X_pow, h0, h1]

lemma supp5_prod (m : ℕ) : Supp5 (∏ j ∈ range m, (1 - X ^ (5 * (j + 1)))) :=
  prod_induction _ Supp5 (fun _ _ ↦ supp5_mul) supp5_one (fun j _ ↦ supp5_term j)

/-- Modulo `5`, `E^5` only has exponents divisible by `5` (Frobenius). -/
lemma supp5_red5_pow_five : Supp5 (red5 (pentagonalSeries ℤ) ^ 5) := by
  intro i hi
  have hd5 : (X : ℤ⟦X⟧) ^ (i + 1) ∣ pentagonalSeries ℤ ^ 5 - eulerProd i ^ 5 :=
    dvd_trans (X_pow_dvd_pentagonalSeries_sub i) (sub_dvd_pow_sub_pow _ _ 5)
  have hd5' := map_dvd red5 hd5
  rw [map_pow, map_X, map_sub, map_pow, map_pow] at hd5'
  have hc := X_pow_dvd_iff.mp hd5' i (by omega)
  rw [map_sub, sub_eq_zero] at hc
  rw [hc]
  have : red5 (eulerProd i) ^ 5 = ∏ j ∈ range i, (1 - X ^ (5 * (j + 1))) := by
    rw [eulerProd, map_prod, ← prod_pow]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [map_sub, map_one, map_pow, map_X, one_sub_pow_five, ← pow_mul, mul_comm]
  rw [this]
  exact supp5_prod i i hi

lemma coeff_zero_red5_pow_five : coeff 0 (red5 (pentagonalSeries ℤ) ^ 5) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_pentagonalSeries, map_one, one_pow]

theorem coeff_red5_partitionSeries (n : ℕ) : coeff (5 * n + 4) (red5 partitionSeries) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hep : red5 (pentagonalSeries ℤ) * red5 partitionSeries = 1 := by
    rw [← map_mul, pentagonalSeries_mul_partitionSeries, map_one]
  have h4 : red5 (pentagonalSeries ℤ) ^ 4 =
      red5 (pentagonalSeries ℤ) ^ 5 * red5 partitionSeries := by
    calc red5 (pentagonalSeries ℤ) ^ 4
        = red5 (pentagonalSeries ℤ) ^ 4 * (red5 (pentagonalSeries ℤ) * red5 partitionSeries) := by
          rw [hep, mul_one]
      _ = red5 (pentagonalSeries ℤ) ^ 5 * red5 partitionSeries := by ring
  have hz : coeff (5 * n + 4) (red5 (pentagonalSeries ℤ) ^ 4) = 0 := by
    rw [← map_pow, show pentagonalSeries ℤ ^ 4 = pentagonalSeries ℤ * jacobiSeries by
      rw [← pentagonalSeries_pow_three]; ring, coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr
      (by exact_mod_cast five_dvd_coeff_pentagonalSeries_mul_jacobiSeries n)
  rw [h4, coeff_mul, sum_eq_single (0, 5 * n + 4)] at hz
  · rwa [coeff_zero_red5_pow_five, one_mul] at hz
  · rintro ⟨a, b⟩ hab hne
    have hab' : a + b = 5 * n + 4 := mem_antidiagonal.mp hab
    by_cases ha : 5 ∣ a
    · obtain ⟨u, rfl⟩ := ha
      have hu : u ≠ 0 := by
        rintro rfl
        exact hne (Prod.ext (by simp) (show b = 5 * n + 4 by omega))
      have hb : b = 5 * (n - u) + 4 := by omega
      rw [hb, ih (n - u) (by omega), mul_zero]
    · rw [supp5_red5_pow_five a ha, zero_mul]
  · intro h
    exact absurd (mem_antidiagonal.mpr (by simp)) h

/-- **Ramanujan's congruence**: `p(5n + 4) ≡ 0 (mod 5)`. -/
theorem ramanujan_congr_five (n : ℕ) : 5 ∣ Fintype.card (Nat.Partition (5 * n + 4)) := by
  have h := coeff_red5_partitionSeries n
  rw [coeff_map, partitionSeries, coeff_mk, eq_intCast, Int.cast_natCast] at h
  exact (ZMod.natCast_eq_zero_iff _ _).mp h

end Ramanujan
