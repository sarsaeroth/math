import Mathlib

/-!
# Elementary arithmetic in the proof of Lemma `lem:HB2`

1. Primitivity of the coordinate vector `(x₁^i x₂^{a-i} y_j)` of the embedding by
   `𝒪(a,1)`, for primitive `x` and `y`.
2. A height bound for a primitive root `(y₁ : y₂)` of a nonzero integral binary form:
   `max(|y₁|,|y₂|) ≤ ∑ |coefficients|`. This replaces the Mahler-measure step of the
   paper (`|y| ≤ M(g_x) ≤ √(k₂+1)·(k₁+1)‖G‖X^{k₁}`) by an elementary bound of the same
   shape `|y| ≤ C_k ‖G‖ X^{k₁}`, which is all the proof uses.
-/

namespace Sylvester

open Finset

/-- If `x₁, x₂` are coprime and `y₁, y₂` are coprime, every common divisor of all
`x₁^i x₂^{a-i} y_j` (`0 ≤ i ≤ a`, `j ∈ {0,1}`) is a unit. (`a ≥ 1` is not needed.) -/
theorem coords_coprime (x₁ x₂ : ℤ) (y : Fin 2 → ℤ) (hx : IsCoprime x₁ x₂)
    (hy : IsCoprime (y 0) (y 1)) (a : ℕ) (d : ℤ)
    (hd : ∀ i ∈ range (a + 1), ∀ j, d ∣ x₁ ^ i * x₂ ^ (a - i) * y j) : IsUnit d := by
  obtain ⟨u, v, huv⟩ := hy
  have hA0 : d ∣ x₁ ^ a * y 0 := by simpa using hd a (by simp) 0
  have hA1 : d ∣ x₁ ^ a * y 1 := by simpa using hd a (by simp) 1
  have hB0 : d ∣ x₂ ^ a * y 0 := by simpa using hd 0 (by simp) 0
  have hB1 : d ∣ x₂ ^ a * y 1 := by simpa using hd 0 (by simp) 1
  have h1 : d ∣ x₁ ^ a := by
    have e : x₁ ^ a = u * (x₁ ^ a * y 0) + v * (x₁ ^ a * y 1) := by
      linear_combination (-x₁ ^ a) * huv
    rw [e]; exact dvd_add (dvd_mul_of_dvd_right hA0 _) (dvd_mul_of_dvd_right hA1 _)
  have h2 : d ∣ x₂ ^ a := by
    have e : x₂ ^ a = u * (x₂ ^ a * y 0) + v * (x₂ ^ a * y 1) := by
      linear_combination (-x₂ ^ a) * huv
    rw [e]; exact dvd_add (dvd_mul_of_dvd_right hB0 _) (dvd_mul_of_dvd_right hB1 _)
  obtain ⟨p, q, hpq⟩ := hx.pow (m := a) (n := a)
  apply isUnit_of_dvd_one
  rw [← hpq]
  exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

/-- The same statement as an equality of gcds: the (normalised) gcd of all coordinates
`x₁^i x₂^{a-i} y_j` is `1`. -/
theorem coords_gcd_eq_one (x₁ x₂ : ℤ) (y : Fin 2 → ℤ) (hx : IsCoprime x₁ x₂)
    (hy : IsCoprime (y 0) (y 1)) (a : ℕ) :
    (range (a + 1) ×ˢ (univ : Finset (Fin 2))).gcd
      (fun p => x₁ ^ p.1 * x₂ ^ (a - p.1) * y p.2) = 1 := by
  have hunit : IsUnit ((range (a + 1) ×ˢ (univ : Finset (Fin 2))).gcd
      (fun p => x₁ ^ p.1 * x₂ ^ (a - p.1) * y p.2)) :=
    coords_coprime x₁ x₂ y hx hy a _ (fun i hi j =>
      Finset.gcd_dvd (f := fun p : ℕ × Fin 2 => x₁ ^ p.1 * x₂ ^ (a - p.1) * y p.2)
        (b := (i, j)) (by simp only [mem_product, mem_univ, and_true]; exact hi))
  rw [← Finset.normalize_gcd, normalize_eq_one]
  exact hunit

/-- Height bound for the second coordinate of a primitive root of a nonzero binary form
`g(Y₁,Y₂) = ∑_{i=0}^n c_i Y₁^i Y₂^{n-i}`: `|y₂| ≤ ∑ |c_i|` (in fact `≤ |c_{i₀}|` for the
largest `i₀` with `c_{i₀} ≠ 0`). -/
theorem root_bound_snd (n : ℕ) (c : ℕ → ℤ) (hc : ∃ i ∈ range (n + 1), c i ≠ 0)
    (y₁ y₂ : ℤ) (hy : IsCoprime y₁ y₂)
    (hroot : ∑ i ∈ range (n + 1), c i * y₁ ^ i * y₂ ^ (n - i) = 0) :
    |y₂| ≤ ∑ i ∈ range (n + 1), |c i| := by
  by_cases h0 : y₂ = 0
  · rw [h0, abs_zero]; exact sum_nonneg (fun i _ => abs_nonneg _)
  set S := (range (n + 1)).filter (fun i => c i ≠ 0) with hS
  have hSne : S.Nonempty := by
    obtain ⟨i, hi, hci⟩ := hc; exact ⟨i, by rw [hS, mem_filter]; exact ⟨hi, hci⟩⟩
  set i₀ := S.max' hSne
  have hi₀S : i₀ ∈ S := S.max'_mem hSne
  rw [hS, mem_filter] at hi₀S
  obtain ⟨hi₀r, hci₀⟩ := hi₀S
  have hi₀n : i₀ ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi₀r)
  have hmax : ∀ i ∈ range (n + 1), c i ≠ 0 → i ≤ i₀ := fun i hi hci =>
    S.le_max' i (by rw [hS, mem_filter]; exact ⟨hi, hci⟩)
  -- all other terms are divisible by `y₂^(n - i₀ + 1)`
  have hrest : y₂ ^ (n - i₀ + 1) ∣
      ∑ i ∈ (range (n + 1)).erase i₀, c i * y₁ ^ i * y₂ ^ (n - i) := by
    apply dvd_sum
    intro i hi
    rw [mem_erase] at hi
    obtain ⟨hne, hir⟩ := hi
    by_cases hci : c i = 0
    · rw [hci]; simp
    · have hlt : i < i₀ := lt_of_le_of_ne (hmax i hir hci) hne
      have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hir)
      exact dvd_mul_of_dvd_right (pow_dvd_pow y₂ (by omega)) _
  have hsplit := add_sum_erase (range (n + 1)) (fun i => c i * y₁ ^ i * y₂ ^ (n - i)) hi₀r
  rw [hroot] at hsplit
  have hterm : y₂ ^ (n - i₀) * y₂ ∣ y₂ ^ (n - i₀) * (c i₀ * y₁ ^ i₀) := by
    have e : y₂ ^ (n - i₀) * (c i₀ * y₁ ^ i₀) =
        -∑ i ∈ (range (n + 1)).erase i₀, c i * y₁ ^ i * y₂ ^ (n - i) := by
      linear_combination hsplit
    rw [e, ← pow_succ]; exact (dvd_neg).2 hrest
  have hdiv : y₂ ∣ c i₀ * y₁ ^ i₀ :=
    (mul_dvd_mul_iff_left (pow_ne_zero _ h0)).1 hterm
  have hdiv' : y₂ ∣ c i₀ := (hy.symm.pow_right (n := i₀)).dvd_of_dvd_mul_right hdiv
  calc |y₂| ≤ |c i₀| := Int.le_of_dvd (abs_pos.2 hci₀) ((abs_dvd_abs _ _).2 hdiv')
    _ ≤ ∑ i ∈ range (n + 1), |c i| :=
      single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _) hi₀r

/-- **Root height bound.** A primitive root `(y₁ : y₂)` of a nonzero integral binary form
`∑_{i=0}^n c_i Y₁^i Y₂^{n-i}` satisfies `max(|y₁|, |y₂|) ≤ ∑ |c_i|`. -/
theorem root_bound (n : ℕ) (c : ℕ → ℤ) (hc : ∃ i ∈ range (n + 1), c i ≠ 0)
    (y₁ y₂ : ℤ) (hy : IsCoprime y₁ y₂)
    (hroot : ∑ i ∈ range (n + 1), c i * y₁ ^ i * y₂ ^ (n - i) = 0) :
    max |y₁| |y₂| ≤ ∑ i ∈ range (n + 1), |c i| := by
  refine max_le ?_ (root_bound_snd n c hc y₁ y₂ hy hroot)
  -- reflect `i ↦ n - i`
  have hc' : ∃ i ∈ range (n + 1), c (n - i) ≠ 0 := by
    obtain ⟨i, hi, hci⟩ := hc
    have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
    exact ⟨n - i, mem_range.2 (by omega), by rwa [Nat.sub_sub_self hin]⟩
  have hroot' : ∑ i ∈ range (n + 1), c (n - i) * y₂ ^ i * y₁ ^ (n - i) = 0 := by
    rw [← hroot, ← sum_range_reflect]
    apply sum_congr rfl
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
    simp only [Nat.add_sub_cancel]
    rw [Nat.sub_sub_self hin]; ring
  have h := root_bound_snd n (fun i => c (n - i)) hc' y₂ y₁ hy.symm hroot'
  refine le_trans h (le_of_eq ?_)
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self hin]

/-- Form used in the proof of Lemma `lem:HB2`: if every coefficient of `g_x` has modulus
`≤ K` (there `K = (k₁+1)‖G‖X^{k₁}`), then `max(|y₁|,|y₂|) ≤ (n+1)·K`
(there `n = k₂`, giving `|y| ≤ (k₂+1)(k₁+1)‖G‖X^{k₁}`). -/
theorem root_bound_of_coeff_le (n : ℕ) (c : ℕ → ℤ) (hc : ∃ i ∈ range (n + 1), c i ≠ 0)
    (K : ℤ) (hK : ∀ i ∈ range (n + 1), |c i| ≤ K)
    (y₁ y₂ : ℤ) (hy : IsCoprime y₁ y₂)
    (hroot : ∑ i ∈ range (n + 1), c i * y₁ ^ i * y₂ ^ (n - i) = 0) :
    max |y₁| |y₂| ≤ (n + 1) * K := by
  refine le_trans (root_bound n c hc y₁ y₂ hy hroot) ?_
  have := sum_le_card_nsmul (range (n + 1)) (fun i => |c i|) K hK
  simpa [card_range, nsmul_eq_mul] using this

end Sylvester
