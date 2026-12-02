import Witness

/-!
# Certified good primes (Proposition C7)

A prime `p` is *good* if `G(p) = gcd(2^p - 1, 3^p - 1) = 1`.

* `G_eq_one_of_mersenne_prime` (C7(2)): `2^p - 1` prime, `p ≥ 3` ⇒ `G(p) = 1`. Proof by Euler's
  criterion: `(3 / M_p) = -1` because `M_p ≡ 7 (mod 8)` and `M_p ≡ 1 (mod 3)`, while
  `p ∣ (M_p - 1)/2 = 2^(p-1) - 1`.
* `G_eq_one_of_half_prime` (C7(1)): `(3^p - 1)/2` prime ⇒ `G(p) = 1`.
* `G_eq_one_iff_gcd` (C7(4), exact criterion): for prime `p`,
  `G(p) = 1 ↔ gcd(2^p - 1, 3·2^j - 1) = 1` for all `1 ≤ j < p`.
-/

namespace NonWieferich

lemma exists_prime_dvd_of_ne_one {n : ℕ} (h : n ≠ 1) : ∃ ℓ, ℓ.Prime ∧ ℓ ∣ n :=
  Nat.exists_prime_and_dvd h

lemma G_ne_one_of_dvd {ℓ p : ℕ} (hℓ : ℓ.Prime) (h : ℓ ∣ G p) : G p ≠ 1 := by
  intro h1; rw [h1] at h; exact hℓ.one_lt.ne' (Nat.dvd_one.mp h)

/-- Fermat: `p ∣ 2^(p-1) - 1` for an odd prime `p`. -/
lemma dvd_two_pow_pred_sub_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p ∣ 2 ^ (p - 1) - 1 := by
  have := Fact.mk hp
  rw [pow_sub_one_dvd_iff _ (by norm_num)]
  apply ZMod.pow_card_sub_one_eq_one
  intro h0
  have h0' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
  rw [ZMod.natCast_eq_zero_iff] at h0'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h0')

/-- **Proposition C7(2).** If `M_p = 2^p - 1` is prime (`p ≥ 3` prime), then `G(p) = 1`. -/
theorem G_eq_one_of_mersenne_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hM : (2 ^ p - 1).Prime) : G p = 1 := by
  set ℓ := 2 ^ p - 1 with hℓdef
  have := Fact.mk hM
  have h8 : 8 ∣ 2 ^ p := by
    rw [show p = 3 + (p - 3) by omega, pow_add]; exact dvd_mul_right _ _
  have hpos : 8 ≤ 2 ^ p := Nat.le_of_dvd (by positivity) h8
  have hℓ8 : ℓ % 8 = 7 := by omega
  have hℓ3 : ℓ % 3 ≠ 2 := by
    intro h
    have : 3 ∣ 2 ^ p := by omega
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three this
    omega
  rcases (Nat.dvd_prime hM).mp (Nat.gcd_dvd_left (2 ^ p - 1) (3 ^ p - 1)) with h | h
  · exact h
  exfalso
  have hdvd : ℓ ∣ G p := by rw [G, h]
  have h3p := (dvd_G_iff.mp hdvd).2
  have hns : ¬ IsSquare (3 : ZMod ℓ) := by
    rw [three_isSquare_iff (by omega) (by omega)]
    omega
  have h30 : (3 : ZMod ℓ) ≠ 0 := by
    intro h0
    have h0' : ((3 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    have := Nat.le_of_dvd (by norm_num) h0'; omega
  apply hns
  rw [ZMod.euler_criterion ℓ h30]
  have hhalf : ℓ / 2 = 2 ^ (p - 1) - 1 := by
    have : 2 ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  obtain ⟨c, hc⟩ := dvd_two_pow_pred_sub_one hp (by omega)
  rw [hhalf, hc, pow_mul, h3p, one_pow]

lemma two_mul_two_pow_lt_three_pow {p : ℕ} (hp : 2 ≤ p) : 2 * 2 ^ p < 3 ^ p + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
  have : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by norm_num) m
  rw [pow_add, pow_add]; norm_num; omega

/-- **Proposition C7(1).** If `(3^p - 1)/2` is prime (`p ≥ 2`), then `G(p) = 1`. -/
theorem G_eq_one_of_half_prime {p : ℕ} (hp : 2 ≤ p) (hq : ((3 ^ p - 1) / 2).Prime) :
    G p = 1 := by
  set q := (3 ^ p - 1) / 2 with hqdef
  have h3 : 3 ^ p % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have h1 : 1 ≤ 3 ^ p := Nat.one_le_pow _ _ (by norm_num)
  have hq2 : 3 ^ p - 1 = 2 * q := by omega
  have hodd : Nat.Coprime (G p) 2 := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h
    exact two_pow_sub_one_odd p (by omega) (h.trans (Nat.gcd_dvd_left _ _))
  have hGq : G p ∣ q := by
    have : G p ∣ 2 * q := hq2 ▸ Nat.gcd_dvd_right _ _
    exact hodd.dvd_of_dvd_mul_left this
  rcases (Nat.dvd_prime hq).mp hGq with h | h
  · exact h
  exfalso
  have hqd : q ∣ 2 ^ p - 1 := by rw [← h]; exact Nat.gcd_dvd_left _ _
  have h2p : 1 < 2 ^ p := Nat.one_lt_two_pow (by omega)
  have hle : q ≤ 2 ^ p - 1 := Nat.le_of_dvd (by omega) hqd
  have h4 := two_mul_two_pow_lt_three_pow hp
  omega

/-- **Proposition C7(4), the exact criterion.** For a prime `p`:
`G(p) = 1 ↔ gcd(2^p - 1, 3·2^j - 1) = 1` for every `1 ≤ j < p`. -/
theorem G_eq_one_iff_gcd {p : ℕ} (hp : p.Prime) :
    G p = 1 ↔ ∀ j, 1 ≤ j → j < p → Nat.gcd (2 ^ p - 1) (3 * 2 ^ j - 1) = 1 := by
  constructor
  · intro hG j _ hj
    by_contra hne
    obtain ⟨ℓ, hℓ, hdvd⟩ := exists_prime_dvd_of_ne_one hne
    rw [Nat.dvd_gcd_iff] at hdvd
    obtain ⟨hA, hB⟩ := hdvd
    rw [pow_sub_one_dvd_iff p (by norm_num)] at hA
    rw [show 3 * 2 ^ j - 1 = (3 * 2 ^ j) ^ 1 - 1 by rw [pow_one],
      pow_sub_one_dvd_iff 1 (by have := @Nat.one_le_two_pow j; omega)] at hB
    push_cast at hA hB
    rw [pow_one] at hB
    have h3 : (3 : ZMod ℓ) = 2 ^ (p - j) := by
      calc (3 : ZMod ℓ) = 3 * 2 ^ j * 2 ^ (p - j) := by
              rw [mul_assoc, ← pow_add, show j + (p - j) = p by omega, hA, mul_one]
        _ = 2 ^ (p - j) := by rw [hB, one_mul]
    have : ℓ ∣ G p := by
      rw [dvd_G_iff]
      refine ⟨hA, ?_⟩
      rw [h3, ← pow_mul, mul_comm, pow_mul, hA, one_pow]
    exact G_ne_one_of_dvd hℓ this hG
  · intro hall
    by_contra hne
    obtain ⟨ℓ, hℓ, hdvd⟩ := exists_prime_dvd_of_ne_one hne
    have := Fact.mk hℓ
    obtain ⟨o2, o3⟩ := witness_orderOf hp hℓ hdvd
    obtain ⟨_, h3p⟩ := dvd_G_iff.mp hdvd
    obtain ⟨k, hk, hk3⟩ := exists_pow_eq_of_pow_eq_one o2 hp.pos h3p
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hk3
      rw [← hk3, orderOf_one] at o3
      exact hp.one_lt.ne o3
    have hj := hall (p - k) (by omega) (by omega)
    have h2p : (2 : ZMod ℓ) ^ p = 1 := (dvd_G_iff.mp hdvd).1
    have hA : ℓ ∣ 2 ^ p - 1 := by
      rw [pow_sub_one_dvd_iff p (by norm_num)]; exact_mod_cast h2p
    have hB : ℓ ∣ 3 * 2 ^ (p - k) - 1 := by
      rw [show 3 * 2 ^ (p - k) - 1 = (3 * 2 ^ (p - k)) ^ 1 - 1 by rw [pow_one],
        pow_sub_one_dvd_iff 1 (by have := @Nat.one_le_two_pow (p - k); omega)]
      push_cast
      rw [pow_one, ← hk3, ← pow_add, show k + (p - k) = p by omega, h2p]
    have := Nat.dvd_gcd hA hB
    rw [hj] at this
    exact hℓ.one_lt.ne' (Nat.dvd_one.mp this)

end NonWieferich
