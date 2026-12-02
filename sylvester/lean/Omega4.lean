import NW
import BP

/-!
# Mersenne numbers with at most four prime factors (nw:thm:omega4)

* `not_square`, `not_cube`: `2^n - 1` (`n ≥ 2`) is neither a square nor a cube.
* `square_or_cube_of_powerful`: a powerful `N > 1` with `Ω(N) ≤ 4` is a square or a cube.
* `omega4`: if `n ≥ 2` and `Ω(2^n - 1) ≤ 4`, some prime `p ∥ 2^n - 1`, and this `p` is
  non-Wieferich (`w_p = 1`).
-/

namespace NonWieferich

open ArithmeticFunction

lemma not_square {n : ℕ} (hn : 2 ≤ n) (y : ℕ) : 2 ^ n - 1 ≠ y ^ 2 := by
  intro h
  have h4 : 4 ∣ 2 ^ n := by
    rw [show n = 2 + (n - 2) by omega, pow_add]; exact dvd_mul_right _ _
  have hpos : 4 ≤ 2 ^ n := Nat.le_of_dvd (by positivity) h4
  have : (2 ^ n - 1) % 4 = 3 := by omega
  rw [h] at this
  have : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
    rcases Nat.even_or_odd y with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> ring_nf <;> omega
  omega

lemma odd_dvd_two_pow {d n : ℕ} (hd : d % 2 = 1) (h : d ∣ 2 ^ n) : d = 1 := by
  have hcop : Nat.Coprime d (2 ^ n) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (by omega) |>.symm)
  exact Nat.Coprime.eq_one_of_dvd hcop h

lemma not_cube {n : ℕ} (hn : 2 ≤ n) (y : ℕ) : 2 ^ n - 1 ≠ y ^ 3 := by
  intro h
  have hpos : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hy : 2 ≤ y := by
    by_contra hy; push Not at hy
    interval_cases y <;> simp at h <;> omega
  have e : 2 ^ n = (y + 1) * (y ^ 2 - y + 1) := by
    have h1 : y ≤ y ^ 2 := by nlinarith
    zify [h1, (show 1 ≤ 2 ^ n by omega)] at h ⊢
    linear_combination h
  have hodd : (y ^ 2 - y + 1) % 2 = 1 := by
    have h1 : y ≤ y ^ 2 := by nlinarith
    have : y ^ 2 - y = y * (y - 1) := by
      rw [Nat.mul_sub, mul_one, pow_two]
    rw [this]
    rcases Nat.even_or_odd y with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) by ring]; omega
    · rw [show (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) by
        rw [Nat.add_sub_cancel]; ring]; omega
  have := odd_dvd_two_pow hodd (e ▸ dvd_mul_left _ _)
  have h2 : 2 * y ≤ y ^ 2 := by nlinarith
  omega

/-- A powerful `N > 1` with `Ω(N) ≤ 4` is a square or a cube. -/
theorem square_or_cube_of_powerful {N : ℕ} (hN : 1 < N) (hpow : Powerful N)
    (hΩ : cardFactors N ≤ 4) : (∃ y, N = y ^ 2) ∨ (∃ y, N = y ^ 3) := by
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨e, M, hpM, hNe⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : N ≠ 0) p hp.ne_one
  have hM0 : M ≠ 0 := by rintro rfl; simp at hpM
  have he2 : 2 ≤ e := by
    have h2 := hpow p hp (Nat.minFac_dvd N)
    rw [hNe] at h2
    by_contra hlt
    interval_cases e
    · simp at h2; exact hpM ((dvd_pow_self p two_ne_zero).trans h2)
    · rw [pow_two, pow_one] at h2
      exact hpM (Nat.dvd_of_mul_dvd_mul_left hp.pos h2)
  have hΩN : cardFactors N = e + cardFactors M := by
    rw [hNe, cardFactors_mul (pow_ne_zero _ hp.ne_zero) hM0, cardFactors_apply_prime_pow hp]
  rcases Nat.lt_or_ge 1 M with hM | hM
  · -- a second prime `r`
    set r := M.minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hrM : r ∣ M := Nat.minFac_dvd M
    have hrp : r ≠ p := by rintro h; exact hpM (h ▸ hrM)
    have hr2N := hpow r hr (hNe ▸ dvd_mul_of_dvd_right hrM _)
    have hcop : Nat.Coprime (r ^ 2) (p ^ e) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes hr hp).mpr hrp)
    rw [hNe] at hr2N
    obtain ⟨M', hM'⟩ := hcop.dvd_of_dvd_mul_left hr2N
    have hM'0 : M' ≠ 0 := by rintro rfl; simp at hM'; exact hM0 hM'
    have hΩM : cardFactors M = 2 + cardFactors M' := by
      rw [hM', cardFactors_mul (pow_ne_zero _ hr.ne_zero) hM'0, cardFactors_apply_prime_pow hr]
    have hM'1 : cardFactors M' = 0 := by omega
    rw [cardFactors_eq_zero_iff_eq_zero_or_one] at hM'1
    have hM'eq : M' = 1 := hM'1.resolve_left hM'0
    have he : e = 2 := by omega
    left; exact ⟨p * r, by rw [hNe, hM', hM'eq, he]; ring⟩
  · have hM1 : M = 1 := by omega
    have hNp : N = p ^ e := by rw [hNe, hM1, mul_one]
    have : e ≤ 4 := by rw [hΩN, hM1] at hΩ; simp at hΩ; omega
    interval_cases e
    · left; exact ⟨p, hNp⟩
    · right; exact ⟨p, hNp⟩
    · left; exact ⟨p ^ 2, by rw [hNp]; ring⟩

/-- **nw:thm:omega4.** If `n ≥ 2` and `Ω(2^n - 1) ≤ 4`, then some prime `p` exactly divides
`2^n - 1`, and `p` is non-Wieferich: `w_p = 1`. -/
theorem omega4 {n : ℕ} (hn : 2 ≤ n) (hΩ : cardFactors (2 ^ n - 1) ≤ 4) :
    ∃ p, p.Prime ∧ p ∣ 2 ^ n - 1 ∧ ¬ p ^ 2 ∣ 2 ^ n - 1 ∧ wTwo p = 1 := by
  have hN : 1 < 2 ^ n - 1 := by
    have : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  by_cases hpow : Powerful (2 ^ n - 1)
  · exfalso
    rcases square_or_cube_of_powerful hN hpow hΩ with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact not_square hn y hy
    · exact not_cube hn y hy
  · simp only [Powerful, not_forall] at hpow
    obtain ⟨p, hp, hpd, hp2⟩ := hpow
    refine ⟨p, hp, hpd, hp2, ?_⟩
    have hpodd : p ≠ 2 := by rintro rfl; exact two_pow_sub_one_odd n (by omega) hpd
    have hd := (dvd_two_pow_sub_one_iff n).mp hpd
    have := (sq_dvd_iff hp hpodd hd (by omega)).not.mp hp2
    have := one_le_wTwo hp hpodd
    omega

/-- `NW(x)`: the number of odd non-Wieferich primes `p ≤ x`. -/
noncomputable def NWcount (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun p => p.Prime ∧ p ≠ 2 ∧ wTwo p = 1)).card

/-- Counting principle: if every prime `ℓ` in a set `S ⊆ [0, L]` has a non-Wieferich prime factor
`p ∥ 2^ℓ - 1`, then `#S ≤ NW(2^L)` (the `p` have `ord_p 2 = ℓ`, so they are distinct). -/
theorem count_of_exists (L : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ ℓ, ℓ.Prime → P ℓ → ∃ p, p.Prime ∧ p ∣ 2 ^ ℓ - 1 ∧ ¬ p ^ 2 ∣ 2 ^ ℓ - 1 ∧ wTwo p = 1) :
    ((Finset.range (L + 1)).filter (fun ℓ => ℓ.Prime ∧ P ℓ)).card ≤ NWcount (2 ^ L) := by
  classical
  let g : ℕ → ℕ := fun ℓ => if h : ℓ.Prime ∧ P ℓ then (hP ℓ h.1 h.2).choose else 0
  have hg : ∀ ℓ, ℓ.Prime → P ℓ → (g ℓ).Prime ∧ g ℓ ∣ 2 ^ ℓ - 1 ∧ wTwo (g ℓ) = 1 := by
    intro ℓ hℓ hPℓ
    have h : ℓ.Prime ∧ P ℓ := ⟨hℓ, hPℓ⟩
    simp only [g, h, dite_true]
    obtain ⟨a, b, _, c⟩ := (hP ℓ hℓ hPℓ).choose_spec
    exact ⟨a, b, c⟩
  apply Finset.card_le_card_of_injOn g
  · intro ℓ hℓ
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hℓ
    obtain ⟨hlt, hpr, hPℓ⟩ := hℓ
    obtain ⟨hp, hd, hw⟩ := hg ℓ hpr hPℓ
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    have hp2 : g ℓ ≠ 2 := by rintro h; rw [h] at hd; exact two_pow_sub_one_odd ℓ hpr.one_lt.le hd
    have h1 : 1 < 2 ^ ℓ := Nat.one_lt_two_pow hpr.ne_zero
    have hle : g ℓ ≤ 2 ^ ℓ - 1 := Nat.le_of_dvd (by omega) hd
    have : 2 ^ ℓ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact ⟨by omega, hp, hp2, hw⟩
  · intro ℓ hℓ ℓ' hℓ' he
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hℓ hℓ'
    obtain ⟨hp, hd, _⟩ := hg ℓ hℓ.2.1 hℓ.2.2
    obtain ⟨_, hd', _⟩ := hg ℓ' hℓ'.2.1 hℓ'.2.2
    rw [he] at hd
    exact (orderOf_two_of_dvd hℓ.2.1 (he ▸ hp) hd).symm.trans
      (orderOf_two_of_dvd hℓ'.2.1 (he ▸ hp) hd')

/-- **nw:thm:omega4, the count.** `NW(2^L) ≥ #{ℓ ≤ L prime : Ω(2^ℓ - 1) ≤ 4}`. -/
theorem omega4_count (L : ℕ) :
    ((Finset.range (L + 1)).filter (fun ℓ => ℓ.Prime ∧ cardFactors (2 ^ ℓ - 1) ≤ 4)).card ≤
      NWcount (2 ^ L) :=
  count_of_exists L _ (fun ℓ hℓ h => omega4 hℓ.two_le h)

end NonWieferich
