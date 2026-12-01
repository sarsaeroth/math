import NW
import LemmaF

/-!
# Exact additivity on the family `1 + M_n = 2^n` (ba:thm:additive (b), (c))

`D_c(N) = Σ_{p ∣ N} c_p v_p(N) N/p` (`leibniz`); `D` is *additive on `1 + M_n = 2^n`* if
`D(M_n) = n 2^{n-1} c_2`.

* `leibniz_mod`: `D_c(N) ≡ c_q v N/q (mod q^v)`, `v = v_q(N)`.
* `additive_b` (b): `q` odd non-Wieferich, `D` additive at `n = d` and `n = qd` ⇒ `q ∣ c_2`.
* `additive_c` (c): `D` additive at every `n ≥ 2` ⇒ `c_2 = 0`, `D(M_n) = 0` for all `n`, and
  `q ∣ c_q` for every odd prime `q` with `q ∤ w_q`.
-/

namespace NonWieferich

/-- `D_c(N) ≡ c_q v_q(N) N/q (mod q^{v_q(N)})`. -/
lemma leibniz_mod {q : ℕ} (hq : q.Prime) (c : ℕ → ℤ) {N : ℕ} (hN : N ≠ 0) (hqN : q ∣ N) :
    ((q : ℤ) ^ multiplicity q N) ∣
      leibniz c N - c q * (multiplicity q N : ℤ) * ((N / q : ℕ) : ℤ) := by
  have := Fact.mk hq
  have hmem : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqN, hN⟩
  rw [leibniz, ← Finset.add_sum_erase _ _ hmem, add_sub_cancel_left]
  apply Finset.dvd_sum
  intro p hp
  have hpq := Finset.ne_of_mem_erase hp
  have hp' := Finset.mem_of_mem_erase hp
  have hpp := Nat.prime_of_mem_primeFactors hp'
  have hpN := Nat.dvd_of_mem_primeFactors hp'
  apply Dvd.dvd.mul_left
  have hqv : q ^ multiplicity q N ∣ N := pow_multiplicity_dvd q N
  have key : q ^ multiplicity q N ∣ N / p := by
    rw [Nat.dvd_div_iff_mul_dvd hpN]
    have hcop : Nat.Coprime p (q ^ multiplicity q N) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes hpp hq).mpr hpq)
    exact hcop.mul_dvd_of_dvd_of_dvd hpN hqv
  exact_mod_cast key

lemma mult_eq_of' {r N k : ℕ} (hr : r.Prime) (hN : N ≠ 0) (h1 : r ^ k ∣ N)
    (h2 : ¬ r ^ (k + 1) ∣ N) : multiplicity r N = k := by
  have := Fact.mk hr
  have a := (multiplicity_dvd_iff_le hN).mp h1
  have b : ¬ k + 1 ≤ multiplicity r N := fun h => h2 ((multiplicity_dvd_iff_le hN).mpr h)
  omega

lemma natCast_two_pow_sub_one (n : ℕ) : ((2 ^ n - 1 : ℕ) : ℤ) = 2 ^ n - 1 := by
  push_cast [Nat.one_le_two_pow]; ring

/-- **ba:thm:additive(b).** Let `q` be an odd non-Wieferich prime, `d = ord_q(2)`. If `D_c` is
additive on `1 + M_n = 2^n` for `n = d` and `n = qd`, then `q ∣ c_2`. -/
theorem additive_b {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hw : wTwo q = 1) (c : ℕ → ℤ)
    (hd : leibniz c (2 ^ ordTwo q - 1) = (ordTwo q : ℤ) * 2 ^ (ordTwo q - 1) * c 2)
    (hqd : leibniz c (2 ^ (q * ordTwo q) - 1) =
      ((q * ordTwo q : ℕ) : ℤ) * 2 ^ (q * ordTwo q - 1) * c 2) :
    (q : ℤ) ∣ c 2 := by
  have := Fact.mk hq
  set d := ordTwo q with hddef
  have hd0 := ordTwo_pos hq hq2
  have hqd0 : q * d ≠ 0 := by have := hq.pos; positivity
  have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hodd : Odd q := hq.odd_of_ne_two hq2
  -- valuations
  have v1 : multiplicity q (2 ^ d - 1) = 1 := hw
  have v2 : multiplicity q (2 ^ (q * d) - 1) = 2 := by
    rw [lte hq hq2 (dvd_mul_left d q) hqd0, hw,
      multiplicity_mul (Nat.prime_iff.mp hq)
        (Nat.finiteMultiplicity_iff.mpr ⟨hq.ne_one, Nat.pos_of_ne_zero hqd0⟩),
      multiplicity_self (Nat.finiteMultiplicity_iff.mpr ⟨hq.ne_one, hq.pos⟩),
      multiplicity_eq_zero_of_not_dvd (not_dvd_ordTwo hq hq2)]
  have hdvd1 : q ∣ 2 ^ d - 1 := (dvd_two_pow_sub_one_iff d).mpr dvd_rfl
  have hdvd2 : q ∣ 2 ^ (q * d) - 1 := (dvd_two_pow_sub_one_iff _).mpr (dvd_mul_left d q)
  have m1 := leibniz_mod hq c (two_pow_sub_one_ne_zero (by omega)) hdvd1
  have m2 := leibniz_mod hq c (two_pow_sub_one_ne_zero (by omega)) hdvd2
  rw [v1, hd] at m1
  rw [v2, hqd] at m2
  -- `2^d - 1 = qA` and `2^{qd} - 1 = q²A + q³K`
  obtain ⟨A, hA⟩ := hdvd1
  have hAz : (2 : ℤ) ^ d - 1 = q * A := by
    rw [← natCast_two_pow_sub_one, hA]; push_cast; ring
  have hstep := pow_step hodd ((2 : ℤ) ^ d - 1) 0 (by rw [hAz]; simp)
  rw [show (1 : ℤ) + (2 ^ d - 1) = 2 ^ d by ring, ← pow_mul, mul_comm d q] at hstep
  obtain ⟨K, hK⟩ := hstep
  have hN2 : ((2 ^ (q * d) - 1 : ℕ) : ℤ) = q ^ 2 * A + q ^ 3 * K := by
    rw [natCast_two_pow_sub_one]; rw [hAz] at hK; linear_combination hK
  have hdiv1 : ((2 ^ d - 1) / q : ℕ) = A := by
    rw [hA, Nat.mul_div_cancel_left _ hq.pos]
  have hdiv2 : (((2 ^ (q * d) - 1) / q : ℕ) : ℤ) = q * A + q ^ 2 * K := by
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have : ((2 ^ (q * d) - 1 : ℕ) : ℤ) = q * (q * A + q ^ 2 * K) := by rw [hN2]; ring
    rw [Int.natCast_div, this, Int.mul_ediv_cancel_left _ hq0]
  rw [hdiv1] at m1
  rw [hdiv2] at m2
  -- `2^{qd-1} ≡ 2^{d-1} (mod q)`
  have hferm : (q : ℤ) ∣ 2 ^ (q * d - 1) - 2 ^ (d - 1) := by
    have h1 : (q : ℤ) ∣ (2 : ℤ) ^ (q - 1) - 1 := by
      have := (dvd_two_pow_sub_one_iff (p := q) (q - 1)).mpr ?_
      · rw [← natCast_two_pow_sub_one]; exact_mod_cast this
      · rw [ordTwo]; exact ZMod.orderOf_dvd_card_sub_one (two_ne_zero_zmod hq hq2)
    have h2 : (q : ℤ) ∣ ((2 : ℤ) ^ (q - 1)) ^ d - 1 := by
      have := sub_dvd_pow_sub_pow ((2 : ℤ) ^ (q - 1)) 1 d
      rw [one_pow] at this; exact h1.trans this
    have e : (2 : ℤ) ^ (q * d - 1) - 2 ^ (d - 1) = 2 ^ (d - 1) * (((2 : ℤ) ^ (q - 1)) ^ d - 1) := by
      rw [mul_sub, mul_one, ← pow_mul, ← pow_add]; congr 2
      have := hq.two_le
      have h1 : 1 ≤ q * d := Nat.one_le_iff_ne_zero.mpr hqd0
      zify [h1, show 1 ≤ d by omega, show 1 ≤ q by omega]
      ring
    rw [e]; exact dvd_mul_of_dvd_right h2 _
  -- combine
  have c1 : (q : ℤ) ∣ (d : ℤ) * 2 ^ (d - 1) * c 2 - c q * A := by simpa using m1
  have c2 : (q : ℤ) ∣ (d : ℤ) * 2 ^ (q * d - 1) * c 2 - 2 * c q * A := by
    obtain ⟨z, hz⟩ := m2
    have e : ((q * d : ℕ) : ℤ) * 2 ^ (q * d - 1) * c 2 - c q * ((2 : ℕ) : ℤ) * (q * A + q ^ 2 * K) =
        (q : ℤ) * ((d : ℤ) * 2 ^ (q * d - 1) * c 2 - 2 * c q * A - 2 * c q * q * K) := by
      push_cast; ring
    rw [e] at hz
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have hY : (d : ℤ) * 2 ^ (q * d - 1) * c 2 - 2 * c q * A - 2 * c q * q * K = q * z := by
      apply mul_left_cancel₀ hq0; rw [hz]; ring
    exact ⟨z + 2 * c q * K, by linear_combination hY⟩
  have c3 : (q : ℤ) ∣ (d : ℤ) * 2 ^ (d - 1) * c 2 := by
    have h5 : (q : ℤ) ∣ (d : ℤ) * c 2 * (2 ^ (q * d - 1) - 2 ^ (d - 1)) :=
      dvd_mul_of_dvd_right hferm _
    have := dvd_add (dvd_sub (dvd_mul_of_dvd_right c1 2) c2) h5
    have e : 2 * ((d : ℤ) * 2 ^ (d - 1) * c 2 - c q * A) -
        ((d : ℤ) * 2 ^ (q * d - 1) * c 2 - 2 * c q * A) +
        (d : ℤ) * c 2 * (2 ^ (q * d - 1) - 2 ^ (d - 1)) = (d : ℤ) * 2 ^ (d - 1) * c 2 := by ring
    rwa [e] at this
  rcases hqz.dvd_or_dvd c3 with h | h
  · rcases hqz.dvd_or_dvd h with h' | h'
    · exact absurd (by exact_mod_cast h') (not_dvd_ordTwo hq hq2)
    · exfalso
      have := hqz.dvd_of_dvd_pow h'
      have : q ∣ 2 := by exact_mod_cast this
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  · exact h

/-- **ba:thm:additive(c).** If `D_c` is additive on `1 + M_n = 2^n` for every `n ≥ 2`, then
`c_2 = 0`, `D_c(M_n) = 0` for all `n ≥ 2`, and `q ∣ c_q` for every odd prime `q` with `q ∤ w_q`. -/
theorem additive_c (c : ℕ → ℤ)
    (hadd : ∀ n : ℕ, 2 ≤ n → leibniz c (2 ^ n - 1) = (n : ℤ) * 2 ^ (n - 1) * c 2) :
    c 2 = 0 ∧ (∀ n : ℕ, 2 ≤ n → leibniz c (2 ^ n - 1) = 0) ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ wTwo q → (q : ℤ) ∣ c q := by
  have hd2 : ∀ q : ℕ, q.Prime → q ≠ 2 → 2 ≤ ordTwo q := by
    intro q hq hq2
    have h0 := ordTwo_pos hq hq2
    by_contra hlt
    have h1 : ordTwo q = 1 := by omega
    have := (dvd_two_pow_sub_one_iff (p := q) 1).mpr (h1 ▸ dvd_rfl)
    have := Nat.le_of_dvd (by norm_num) this
    have := hq.two_le; omega
  -- every odd prime divides `c 2`
  have hall : ∀ q : ℕ, q.Prime → q ≠ 2 → (q : ℤ) ∣ c 2 := by
    intro q hq hq2
    have hd := hd2 q hq hq2
    by_cases hw : wTwo q = 1
    · exact additive_b hq hq2 hw c (hadd _ hd) (by
        have := hadd (q * ordTwo q) (by nlinarith [hq.two_le]); exact this)
    · have hw2 : 2 ≤ wTwo q := by have := one_le_wTwo hq hq2; omega
      have := additive_a hq hq2 c (hadd _ hd)
      exact (dvd_pow_self (q : ℤ) (by omega)).trans this
  have hc2 : c 2 = 0 := by
    by_contra hne
    obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes ((c 2).natAbs + 3)
    have := Int.natAbs_dvd_natAbs.mpr (hall q hq (by omega))
    simp only [Int.natAbs_natCast] at this
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) this
    omega
  refine ⟨hc2, fun n hn => by rw [hadd n hn, hc2, mul_zero], ?_⟩
  intro q hq hq2 hqw
  have := Fact.mk hq
  have hd := hd2 q hq hq2
  have hD0 : leibniz c (2 ^ ordTwo q - 1) = 0 := by rw [hadd _ hd, hc2, mul_zero]
  have hdv : q ∣ 2 ^ ordTwo q - 1 := (dvd_two_pow_sub_one_iff _).mpr dvd_rfl
  have hN0 := two_pow_sub_one_ne_zero (show 1 ≤ ordTwo q by omega)
  have m := leibniz_mod hq c hN0 hdv
  rw [hD0, zero_sub, dvd_neg, ← wTwo] at m
  -- `v_q(M_d / q) = w_q - 1`, so `q^{w_q} ∣ c_q w_q (M_d/q)` forces `q ∣ c_q w_q`
  have hw1 := one_le_wTwo hq hq2
  obtain ⟨k, hk⟩ : ∃ k, wTwo q = k + 1 := ⟨wTwo q - 1, by omega⟩
  rw [hk] at m
  obtain ⟨B, hB⟩ : q ^ k ∣ (2 ^ ordTwo q - 1) / q := by
    rw [Nat.dvd_div_iff_mul_dvd hdv, ← pow_succ', ← hk]
    exact pow_multiplicity_dvd q _
  have hqB : ¬ q ∣ B := by
    intro hB'
    have : q ^ (k + 2) ∣ 2 ^ ordTwo q - 1 := by
      have e : 2 ^ ordTwo q - 1 = q * ((2 ^ ordTwo q - 1) / q) := (Nat.mul_div_cancel' hdv).symm
      rw [e, hB]
      obtain ⟨b, rfl⟩ := hB'
      exact ⟨b, by ring⟩
    have := (multiplicity_dvd_iff_le hN0).mp this
    rw [← wTwo] at this; omega
  rw [hB] at m
  push_cast at m
  have e : c q * ((k : ℤ) + 1) * ((q : ℤ) ^ k * B) = (q : ℤ) ^ k * (c q * ((k : ℤ) + 1) * B) := by
    ring
  rw [e, pow_succ] at m
  have h1 := (mul_dvd_mul_iff_left (pow_ne_zero k (by exact_mod_cast hq.ne_zero : (q : ℤ) ≠ 0))).mp m
  have hqw' : ¬ (q : ℤ) ∣ (k : ℤ) + 1 := by
    intro h; apply hqw; rw [hk]; exact_mod_cast h
  have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  rcases hqz.dvd_or_dvd h1 with h | h
  · rcases hqz.dvd_or_dvd h with h' | h'
    · exact h'
    · exact absurd h' hqw'
  · exact absurd (by exact_mod_cast h) hqB

end NonWieferich
