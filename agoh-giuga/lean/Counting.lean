import GapDense
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# The counting theorem `W(x) ≤ 3 √(C x) + O(1)` (`weak_giuga_below_35.md` §3.4)

* (W1) `giuga_sq_dvd_sub`: if `n, m` are Giuga and `d ∣ n`, `d ∣ m`, then `d² ∣ n - m`
  (each prime `p ∣ d` has `n ≡ p ≡ m (mod p²)`).
* `card_le_of_dvd_sub`: a set of naturals in `[0, x]` that are pairwise congruent mod `M` has
  at most `x / M + 1` elements.
* `sum_inv_sq_Icc_le`: `∑_{d=c}^{N} 1/d² ≤ 1/(c-1)` for `c ≥ 2`.
* `giuga_count_le` (finite version): if `C ≥ 1` bounds `ω(n)` for every Giuga `n ≤ x` and
  `t > 1`, then `#{Giuga n ≤ x} ≤ t + C t + 1 + x / (t - 1)`.
* `giuga_count_le_sqrt`: with `t = √(x/C)` and `x ≥ 4C`, `#{Giuga n ≤ x} ≤ 3 √(C x) + 2 C + 1`.
-/

namespace MathFormal.AgohGiuga

open Finset

/-- For a Giuga number `n` and a prime `p ∣ n`: `p² ∣ n - p`. -/
theorem giuga_sq_dvd_sub_prime {n p : ℕ} (hG : IsGiuga n) (hp : p ∈ n.primeFactors) :
    ((p : ℤ) ^ 2) ∣ (n : ℤ) - p := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have h := hG.2.2.2 p hp
  have h1 := div_pos_of_mem_primeFactors hp
  obtain ⟨k, hk⟩ := Nat.dvd_of_mem_primeFactors hp
  have hkp : n / p = k := by rw [hk, Nat.mul_div_cancel_left k pp.pos]
  rw [hkp] at h h1
  have h' : (p : ℤ) ∣ (k : ℤ) - 1 := by
    have := Int.natCast_dvd_natCast.mpr h
    rwa [Nat.cast_sub h1, Nat.cast_one] at this
  have e : (n : ℤ) - p = p * ((k : ℤ) - 1) := by rw [hk]; push_cast; ring
  rw [e, pow_two]
  exact mul_dvd_mul_left _ h'

/-- **(W1).** Two Giuga numbers with a common divisor `d` are congruent modulo `d²`. -/
theorem giuga_sq_dvd_sub {n m d : ℕ} (hn : IsGiuga n) (hm : IsGiuga m) (hdn : d ∣ n)
    (hdm : d ∣ m) : ((d : ℤ) ^ 2) ∣ (n : ℤ) - m := by
  have hsq : Squarefree d := Squarefree.squarefree_of_dvd hdn hn.2.2.1
  have hprod : ((d : ℤ)) ^ 2 = ∏ p ∈ d.primeFactors, ((p : ℤ)) ^ 2 := by
    rw [prod_pow]
    congr 1
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  rw [hprod]
  apply prod_dvd_of_coprime
  · intro p hp q hq hpq
    exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq)).pow
  · intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have hpn : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨pp, dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdn, by have := hn.1; omega⟩
    have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr
      ⟨pp, dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdm, by have := hm.1; omega⟩
    have := dvd_sub (giuga_sq_dvd_sub_prime hn hpn) (giuga_sq_dvd_sub_prime hm hpm)
    have e : (n : ℤ) - m = ((n : ℤ) - p) - ((m : ℤ) - p) := by ring
    rw [e]
    exact this

/-- Naturals in `[0, x]` that are pairwise congruent modulo `M > 0`: at most `x / M + 1`. -/
theorem card_le_of_dvd_sub (T : Finset ℕ) (M : ℕ) (hM : 0 < M) (x : ℝ) (hx : 0 ≤ x)
    (hT : ∀ n ∈ T, (n : ℝ) ≤ x) (h : ∀ n ∈ T, ∀ m ∈ T, (M : ℤ) ∣ (n : ℤ) - m) :
    (T.card : ℝ) ≤ x / M + 1 := by
  have hcard : T.card ≤ (range (⌊x⌋₊ / M + 1)).card := by
    apply card_le_card_of_injOn (fun n => n / M)
    · intro n hn
      simp only [coe_range, Set.mem_Iio]
      have : n ≤ ⌊x⌋₊ := Nat.le_floor (hT n hn)
      exact Nat.lt_succ_of_le (Nat.div_le_div_right this)
    · intro n hn m hm hnm
      simp only at hnm
      have hmod : n % M = m % M := Nat.modEq_iff_dvd.mpr (h m hm n hn)
      rw [← Nat.div_add_mod n M, ← Nat.div_add_mod m M, hnm, hmod]
  rw [card_range] at hcard
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  calc (T.card : ℝ) ≤ ((⌊x⌋₊ / M + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = ((⌊x⌋₊ / M : ℕ) : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    _ ≤ (⌊x⌋₊ : ℝ) / M + 1 := by gcongr; exact Nat.cast_div_le
    _ ≤ x / M + 1 := by gcongr; exact Nat.floor_le hx

lemma sum_inv_sq_Ico_le (a k : ℕ) (ha : 2 ≤ a) :
    ∑ d ∈ Ico a (a + k), 1 / (d : ℝ) ^ 2 ≤ 1 / ((a : ℝ) - 1) - 1 / ((a : ℝ) + k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by ring, sum_Ico_succ_top (by omega)]
    have hb : (2 : ℝ) ≤ (a : ℝ) + k := by exact_mod_cast (by omega : 2 ≤ a + k)
    set b : ℝ := (a : ℝ) + k with hbdef
    have hb1 : 0 < b - 1 := by linarith
    have hb0 : 0 < b := by linarith
    have e : 1 / (b - 1) - 1 / b = 1 / (b * (b - 1)) := by
      field_simp
      ring
    have key : 1 / b ^ 2 ≤ 1 / (b * (b - 1)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hcast : (((a + k : ℕ)) : ℝ) = b := by push_cast; rfl
    rw [hcast]
    have : (a : ℝ) + ((k + 1 : ℕ) : ℝ) - 1 = b := by push_cast; ring
    rw [this]
    linarith

/-- `∑_{d=c}^{N} 1/d² ≤ 1/(c-1)` for `c ≥ 2`. -/
theorem sum_inv_sq_Icc_le (c N : ℕ) (hc : 2 ≤ c) :
    ∑ d ∈ Icc c N, 1 / (d : ℝ) ^ 2 ≤ 1 / ((c : ℝ) - 1) := by
  have hsub : Icc c N ⊆ Ico c (c + (N + 1 - c)) := by
    intro d hd
    rw [mem_Icc] at hd
    rw [mem_Ico]
    omega
  have h1 := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => 1 / (d : ℝ) ^ 2) hsub
    (fun d _ _ => by positivity)
  have h2 := sum_inv_sq_Ico_le c (N + 1 - c) hc
  have h3 : 0 ≤ 1 / ((c : ℝ) + ((N + 1 - c : ℕ) : ℝ) - 1) := by
    have : (2 : ℝ) ≤ c := by exact_mod_cast hc
    have : (0 : ℝ) ≤ ((N + 1 - c : ℕ) : ℝ) := Nat.cast_nonneg _
    apply div_nonneg zero_le_one
    linarith
  linarith

open scoped Classical in
/-- **Counting theorem, finite version** (`weak_giuga_below_35.md` §3.4). Let `x ≥ 0`, `t > 1`,
and `C ≥ 1` with `ω(n) ≤ C` for every Giuga number `n ≤ x`. Then
`#{n ≤ x : n Giuga} ≤ t + C t + 1 + x / (t - 1)`. -/
theorem giuga_count_le (x C t : ℝ) (hx : 0 ≤ x) (hC : 1 ≤ C) (ht : 1 < t)
    (hω : ∀ n : ℕ, IsGiuga n → (n : ℝ) ≤ x → (n.primeFactors.card : ℝ) ≤ C) :
    (((Icc 1 ⌊x⌋₊).filter IsGiuga).card : ℝ) ≤ t + C * t + 1 + x / (t - 1) := by
  set S := (Icc 1 ⌊x⌋₊).filter IsGiuga with hS
  have hSx : ∀ n ∈ S, (n : ℝ) ≤ x ∧ IsGiuga n := fun n hn => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hn
    exact ⟨(Nat.le_floor_iff hx).mp (mem_Icc.mp h1).2, h2⟩
  set Sb := S.filter (fun n : ℕ => t ≤ (n : ℝ)) with hSb
  set Ss := S.filter (fun n : ℕ => ¬ t ≤ (n : ℝ)) with hSs
  have hsplit : Sb.card + Ss.card = S.card := card_filter_add_card_filter_not (s := S) _
  -- small `n < t`
  have hsmall : (Ss.card : ℝ) ≤ t := by
    have hsub : Ss ⊆ Ico 1 ⌈t⌉₊ := by
      intro n hn
      obtain ⟨hnS, hnt⟩ := mem_filter.mp hn
      have h1 := (mem_Icc.mp (mem_filter.mp hnS).1).1
      exact mem_Ico.mpr ⟨h1, Nat.lt_ceil.mpr (not_le.mp hnt)⟩
    have h1 := card_le_card hsub
    rw [Nat.card_Ico] at h1
    have hc := Nat.ceil_lt_add_one (show 0 ≤ t by linarith)
    have h2 : (Ss.card : ℝ) ≤ ((⌈t⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : ((⌈t⌉₊ - 1 : ℕ) : ℝ) = (⌈t⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_ceil_iff.mpr (by linarith)), Nat.cast_one]
    linarith
  -- large `n ≥ t`: a divisor in `[t, C t]` (Lemmas G + D)
  have hex : ∀ n ∈ Sb, ∃ d, d ∣ n ∧ t ≤ (d : ℝ) ∧ (d : ℝ) ≤ C * t := by
    intro n hn
    obtain ⟨hnS, hnt⟩ := mem_filter.mp hn
    obtain ⟨hnx, hG⟩ := hSx n hnS
    obtain ⟨d, hd, h1, h2⟩ := giuga_dense_divisors hG t ht.le hnt
    exact ⟨d, hd, h1, h2.trans (mul_le_mul_of_nonneg_right (hω n hG hnx) (by linarith))⟩
  choose! g hg using hex
  set D := Icc ⌈t⌉₊ ⌊C * t⌋₊ with hD
  have hmaps : Set.MapsTo g Sb D := by
    intro n hn
    obtain ⟨-, h1, h2⟩ := hg n hn
    exact mem_Icc.mpr ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩
  have hfib := card_eq_sum_card_fiberwise hmaps
  have hc2 : 2 ≤ ⌈t⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast ht)
  have hfiber : ∀ d ∈ D, (((Sb.filter (fun n => g n = d)).card : ℕ) : ℝ) ≤ x / (d : ℝ) ^ 2 + 1 := by
    intro d hd
    have hd2 : 2 ≤ d := le_trans hc2 (mem_Icc.mp hd).1
    have := card_le_of_dvd_sub (Sb.filter (fun n => g n = d)) (d ^ 2) (by positivity) x hx
      (fun n hn => (hSx n (mem_filter.mp (mem_filter.mp hn).1).1).1) (by
        intro n hn m hm
        obtain ⟨hnb, hnd⟩ := mem_filter.mp hn
        obtain ⟨hmb, hmd⟩ := mem_filter.mp hm
        have := giuga_sq_dvd_sub (hSx n (mem_filter.mp hnb).1).2 (hSx m (mem_filter.mp hmb).1).2
          (hnd ▸ (hg n hnb).1) (hmd ▸ (hg m hmb).1)
        push_cast
        exact this)
    push_cast at this
    exact this
  have hDcard : (D.card : ℝ) ≤ C * t + 1 := by
    rw [hD, Nat.card_Icc]
    have h1 : ((⌊C * t⌋₊ + 1 - ⌈t⌉₊ : ℕ) : ℝ) ≤ ((⌊C * t⌋₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le _ _
    have h2 : (⌊C * t⌋₊ : ℝ) ≤ C * t := Nat.floor_le (by nlinarith)
    push_cast at h1
    linarith
  have hsum : ∑ d ∈ D, 1 / (d : ℝ) ^ 2 ≤ 1 / (t - 1) := by
    refine (sum_inv_sq_Icc_le _ _ hc2).trans ?_
    apply one_div_le_one_div_of_le (by linarith)
    have := Nat.le_ceil t
    linarith
  calc (S.card : ℝ) = Sb.card + Ss.card := by rw [← hsplit, Nat.cast_add]
    _ ≤ ∑ d ∈ D, (x / (d : ℝ) ^ 2 + 1) + t := by
        rw [hfib, Nat.cast_sum]
        exact add_le_add (sum_le_sum hfiber) hsmall
    _ = x * ∑ d ∈ D, 1 / (d : ℝ) ^ 2 + D.card + t := by
        rw [sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul, mul_one]
        congr 2
        exact sum_congr rfl fun d _ => by rw [mul_one_div]
    _ ≤ x * (1 / (t - 1)) + (C * t + 1) + t := by
        gcongr
    _ = t + C * t + 1 + x / (t - 1) := by rw [mul_one_div]; ring

open scoped Classical in
/-- **Counting theorem** (`weak_giuga_below_35.md` §3.4, with the `O(1)` made explicit):
if `C ≥ 1` bounds `ω(n)` for every Giuga `n ≤ x` and `x ≥ 4 C`, then
`#{n ≤ x : n Giuga} ≤ 3 √(C x) + 2 C + 1`. (Take `t = √(x/C)` in `giuga_count_le`.) -/
theorem giuga_count_le_sqrt (x C : ℝ) (hC : 1 ≤ C) (hx : 4 * C ≤ x)
    (hω : ∀ n : ℕ, IsGiuga n → (n : ℝ) ≤ x → (n.primeFactors.card : ℝ) ≤ C) :
    (((Icc 1 ⌊x⌋₊).filter IsGiuga).card : ℝ) ≤ 3 * Real.sqrt (C * x) + 2 * C + 1 := by
  have hC0 : 0 < C := by linarith
  have hx0 : 0 ≤ x := by linarith
  set s := Real.sqrt (x / C) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = x / C := Real.sq_sqrt (div_nonneg hx0 hC0.le)
  have hxs : x = C * s ^ 2 := by rw [hs2]; field_simp
  have hs4 : 4 ≤ s ^ 2 := by rw [hs2, le_div_iff₀ hC0]; linarith
  have hs_ge : 2 ≤ s := by nlinarith
  have hsqrt : Real.sqrt (C * x) = C * s := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ C * s)]
    congr 1
    rw [hxs]; ring
  have h := giuga_count_le x C s hx0 hC (by linarith) hω
  have hdiv : x / (s - 1) ≤ C * s + 2 * C := by
    rw [div_le_iff₀ (by linarith), hxs]
    nlinarith
  rw [hsqrt]
  nlinarith

end MathFormal.AgohGiuga
