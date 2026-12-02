import Omega4
import Prop5

/-!
# Mersenne numbers with at most six prime factors (nw:thm:omega6)

* `not_odd_pow`: `2^n - 1` (`n ≥ 2`) is not a `k`-th power for odd `k ≥ 3`.
* `powerful_six`: a powerful `N > 1` with `Ω(N) ≤ 6` is a square, a cube, a fifth power, or
  `p³q²` with distinct primes.
* `omega6` (a): `Ω(2^n - 1) ≤ 6` ⇒ some `p ∥ 2^n - 1` with `w_p = 1`, or `2^n - 1 = p³q²`;
  `omega6_count`: `NW(2^L) ≥ #{ℓ ≤ L prime : Ω(M_ℓ) ≤ 6, M_ℓ ≠ p³q²}`.
* `omega6_b` (b): for a prime `ℓ ≥ 3` with `M_ℓ = p³q²`: `w_p = 3`, `w_q = 2`,
  `p ≡ q ≡ 1 (mod 2ℓ)`, `p ≡ 7 (mod 8)`, `q ≡ ±1 (mod 8)`, `p³(2ℓ+1)² < 2^ℓ`, and
  `3s + 2t ≡ q_ℓ(2) (mod 2ℓ)` where `p = 1 + 2ℓs`, `q = 1 + 2ℓt`.
-/

namespace NonWieferich

open ArithmeticFunction

/-- `2^n - 1` is not a `k`-th power for odd `k ≥ 3` (`n ≥ 2`). -/
lemma not_odd_pow {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) (hko : k % 2 = 1) (y : ℕ) :
    2 ^ n - 1 ≠ y ^ k := by
  intro h
  have hpos : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hy : 2 ≤ y := by
    by_contra hy; push Not at hy
    interval_cases y
    · rw [zero_pow (by omega)] at h; omega
    · rw [one_pow] at h; omega
  set S : ℤ := ∑ i ∈ Finset.range k, (-(y : ℤ)) ^ i
  have hS : (2 : ℤ) ^ n = (y + 1) * S := by
    have hg := geom_sum_mul (-(y : ℤ)) k
    have hodd : Odd k := Nat.odd_iff.mpr hko
    rw [hodd.neg_pow] at hg
    have : ((2 ^ n - 1 : ℕ) : ℤ) = ((y ^ k : ℕ) : ℤ) := by rw [h]
    push_cast [Nat.one_le_two_pow] at this
    linear_combination this + hg
  -- `S` is odd
  have hS2 : ((S : ℤ) : ZMod 2) = 1 := by
    simp only [S]; push_cast
    have hneg : (-(y : ZMod 2)) = (y : ZMod 2) := by
      rw [neg_eq_iff_add_eq_zero, ← two_mul]; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
    rw [hneg]
    rcases Nat.even_or_odd y with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have : ((m + m : ℕ) : ZMod 2) = 0 := by
        push_cast; rw [← two_mul]; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
      rw [this, show k = (k - 1) + 1 by omega, Finset.sum_range_succ']
      simp
    · have : ((2 * m + 1 : ℕ) : ZMod 2) = 1 := by
        push_cast; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
      rw [this]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [show k = 2 * (k / 2) + 1 by omega]; push_cast
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  have hSdvd : S ∣ 2 ^ n := ⟨y + 1, by rw [hS]; ring⟩
  have hcop : IsCoprime S 2 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hodd : ¬ (2 : ℤ) ∣ S := by
      intro h2
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd S 2).mpr (by exact_mod_cast h2)
      rw [hS2] at this; exact absurd this (by decide)
    have := Int.gcd_dvd_right S 2
    have h2 : (Int.gcd S 2 : ℤ) ∣ S := Int.gcd_dvd_left S 2
    have : Int.gcd S 2 ∣ 2 := by exact_mod_cast this
    rcases (Nat.dvd_prime Nat.prime_two).mp this with h1 | h1
    · exact h1
    · rw [h1] at h2; exact absurd (by exact_mod_cast h2) hodd
  have hunit : IsUnit S := (hcop.pow_right (n := n)).isUnit_of_dvd' dvd_rfl hSdvd
  have hyk : (y : ℤ) ^ 3 ≤ (y : ℤ) ^ k :=
    pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ y)) hk
  have h2 : ((2 ^ n - 1 : ℕ) : ℤ) = ((y ^ k : ℕ) : ℤ) := by rw [h]
  push_cast [Nat.one_le_two_pow] at h2
  have hy2 : (2 : ℤ) ≤ y := by exact_mod_cast hy
  have hy3 : 4 * (y : ℤ) ≤ (y : ℤ) ^ 3 := by
    have : (4 : ℤ) ≤ (y : ℤ) * y := by nlinarith
    nlinarith
  rcases Int.isUnit_iff.mp hunit with h1 | h1
  · rw [h1, mul_one] at hS; nlinarith
  · rw [h1] at hS
    have : (0 : ℤ) < 2 ^ n := by positivity
    nlinarith

/-- Peel off the full power of the least prime factor. -/
lemma peel {N : ℕ} (hN : 1 < N) (hpow : Powerful N) :
    ∃ p e M, p.Prime ∧ 2 ≤ e ∧ ¬ p ∣ M ∧ M ≠ 0 ∧ N = p ^ e * M := by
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
  exact ⟨p, e, M, hp, he2, hpM, hM0, hNe⟩

/-- A cofactor of a powerful number, prime to the removed prime power, is powerful. -/
lemma powerful_cofactor {N p e M : ℕ} (hpow : Powerful N) (hNe : N = p ^ e * M) (hp : p.Prime)
    (hpM : ¬ p ∣ M) : Powerful M := by
  intro r hr hrM
  have hrp : r ≠ p := by rintro rfl; exact hpM hrM
  have h := hpow r hr (hNe ▸ dvd_mul_of_dvd_right hrM _)
  rw [hNe] at h
  exact (Nat.Coprime.pow _ _ ((Nat.coprime_primes hr hp).mpr hrp)).dvd_of_dvd_mul_left h

/-- A powerful `N > 1` with `Ω(N) ≤ 6` is a square, a cube, a fifth power, or `p³q²` with distinct
primes `p, q`. -/
theorem powerful_six {N : ℕ} (hN : 1 < N) (hpow : Powerful N) (hΩ : cardFactors N ≤ 6) :
    (∃ y, N = y ^ 2) ∨ (∃ y, N = y ^ 3) ∨ (∃ y, N = y ^ 5) ∨
      ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ N = p ^ 3 * q ^ 2 := by
  obtain ⟨p, e, M, hp, he, hpM, hM0, hNe⟩ := peel hN hpow
  have hΩN : cardFactors N = e + cardFactors M := by
    rw [hNe, cardFactors_mul (pow_ne_zero _ hp.ne_zero) hM0, cardFactors_apply_prime_pow hp]
  rcases Nat.lt_or_ge 1 M with hM | hM
  · obtain ⟨r, f, M', hr, hf, hrM', hM'0, hMe⟩ :=
      peel hM (powerful_cofactor hpow hNe hp hpM)
    have hrp : r ≠ p := by rintro rfl; exact hpM (hMe ▸ dvd_mul_of_dvd_left
      (dvd_pow_self _ (by omega)) _)
    have hΩM : cardFactors M = f + cardFactors M' := by
      rw [hMe, cardFactors_mul (pow_ne_zero _ hr.ne_zero) hM'0, cardFactors_apply_prime_pow hr]
    rcases Nat.lt_or_ge 1 M' with hM' | hM'
    · -- a third prime: all exponents are `2`
      have hpM' : ¬ p ∣ M' := fun h => hpM (hMe ▸ dvd_mul_of_dvd_right h _)
      have hNe' : N = (p ^ e * r ^ f) * M' := by rw [hNe, hMe]; ring
      obtain ⟨s', g, M'', hs, hg, _, hM''0, hM'e⟩ :=
        peel hM' (powerful_cofactor (powerful_cofactor hpow hNe hp hpM) hMe hr hrM')
      have hΩM' : cardFactors M' = g + cardFactors M'' := by
        rw [hM'e, cardFactors_mul (pow_ne_zero _ hs.ne_zero) hM''0, cardFactors_apply_prime_pow hs]
      have h0 : cardFactors M'' = 0 := by omega
      rw [cardFactors_eq_zero_iff_eq_zero_or_one] at h0
      have hM''1 : M'' = 1 := h0.resolve_left hM''0
      have he2 : e = 2 := by omega
      have hf2 : f = 2 := by omega
      have hg2 : g = 2 := by omega
      left; exact ⟨p * r * s', by rw [hNe, hMe, hM'e, hM''1, he2, hf2, hg2]; ring⟩
    · have hM'1 : M' = 1 := by omega
      have hsum : e + f ≤ 6 := by rw [hΩN, hΩM, hM'1] at hΩ; simp at hΩ; omega
      have hN2 : N = p ^ e * r ^ f := by rw [hNe, hMe, hM'1, mul_one]
      have : e ≤ 4 := by omega
      have : f ≤ 4 := by omega
      interval_cases e <;> interval_cases f <;> simp at hsum
      · left; exact ⟨p * r, by rw [hN2]; ring⟩
      · right; right; right; exact ⟨r, p, hr, hp, hrp, by rw [hN2]; ring⟩
      · left; exact ⟨p * r ^ 2, by rw [hN2]; ring⟩
      · right; right; right; exact ⟨p, r, hp, hr, hrp.symm, hN2⟩
      · right; left; exact ⟨p * r, by rw [hN2]; ring⟩
      · left; exact ⟨p ^ 2 * r, by rw [hN2]; ring⟩
  · have hM1 : M = 1 := by omega
    have hNp : N = p ^ e := by rw [hNe, hM1, mul_one]
    have : e ≤ 6 := by rw [hΩN, hM1] at hΩ; simp at hΩ; omega
    interval_cases e
    · left; exact ⟨p, hNp⟩
    · right; left; exact ⟨p, hNp⟩
    · left; exact ⟨p ^ 2, by rw [hNp]; ring⟩
    · right; right; left; exact ⟨p, hNp⟩
    · left; exact ⟨p ^ 3, by rw [hNp]; ring⟩

/-- **nw:thm:omega6(a).** If `n ≥ 2` and `Ω(2^n - 1) ≤ 6`, then some prime `p ∥ 2^n - 1` has
`w_p = 1`, or `2^n - 1 = p³q²` with distinct primes `p, q`. -/
theorem omega6 {n : ℕ} (hn : 2 ≤ n) (hΩ : cardFactors (2 ^ n - 1) ≤ 6) :
    (∃ p, p.Prime ∧ p ∣ 2 ^ n - 1 ∧ ¬ p ^ 2 ∣ 2 ^ n - 1 ∧ wTwo p = 1) ∨
      ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 2 ^ n - 1 = p ^ 3 * q ^ 2 := by
  have hN : 1 < 2 ^ n - 1 := by
    have : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  by_cases hpow : Powerful (2 ^ n - 1)
  · right
    rcases powerful_six hN hpow hΩ with ⟨y, hy⟩ | ⟨y, hy⟩ | ⟨y, hy⟩ | h
    · exact absurd hy (not_square hn y)
    · exact absurd hy (not_cube hn y)
    · exact absurd hy (not_odd_pow hn (by norm_num) (by norm_num) y)
    · exact h
  · left
    simp only [Powerful, not_forall] at hpow
    obtain ⟨p, hp, hpd, hp2⟩ := hpow
    refine ⟨p, hp, hpd, hp2, ?_⟩
    have hpodd : p ≠ 2 := by rintro rfl; exact two_pow_sub_one_odd n (by omega) hpd
    have hd := (dvd_two_pow_sub_one_iff n).mp hpd
    have := (sq_dvd_iff hp hpodd hd (by omega)).not.mp hp2
    have := one_le_wTwo hp hpodd
    omega

/-- **nw:thm:omega6(a), the count.**
`NW(2^L) ≥ #{ℓ ≤ L prime : Ω(M_ℓ) ≤ 6, M_ℓ ≠ p³q²}`. -/
theorem omega6_count (L : ℕ) [DecidablePred (fun ℓ : ℕ => cardFactors (2 ^ ℓ - 1) ≤ 6 ∧
      ¬ ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 2 ^ ℓ - 1 = p ^ 3 * q ^ 2)] :
    ((Finset.range (L + 1)).filter (fun ℓ => ℓ.Prime ∧ (cardFactors (2 ^ ℓ - 1) ≤ 6 ∧
      ¬ ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 2 ^ ℓ - 1 = p ^ 3 * q ^ 2))).card ≤
      NWcount (2 ^ L) :=
  count_of_exists L _ (fun ℓ hℓ h => (omega6 hℓ.two_le h.1).resolve_right h.2)

lemma mult_eq_of {r N k : ℕ} (hr : r.Prime) (hN : N ≠ 0) (h1 : r ^ k ∣ N) (h2 : ¬ r ^ (k + 1) ∣ N) :
    multiplicity r N = k := by
  have := Fact.mk hr
  have a := (multiplicity_dvd_iff_le hN).mp h1
  have b : ¬ k + 1 ≤ multiplicity r N := fun h => h2 ((multiplicity_dvd_iff_le hN).mpr h)
  omega

/-- **nw:thm:omega6(b).** Let `ℓ ≥ 3` be prime with `M_ℓ = p³q²` (`p ≠ q` primes). Then
`w_p = 3`, `w_q = 2`, `p ≡ q ≡ 1 (mod 2ℓ)`, `p ≡ 7 (mod 8)`, `q ≡ ±1 (mod 8)`,
`p³(2ℓ+1)² < 2^ℓ`, and with `p = 1 + 2ℓs`, `q = 1 + 2ℓt`: `3s + 2t ≡ q_ℓ(2) (mod 2ℓ)`. -/
theorem omega6_b {ℓ p q : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (h : 2 ^ ℓ - 1 = p ^ 3 * q ^ 2) :
    wTwo p = 3 ∧ wTwo q = 2 ∧ 2 * ℓ ∣ p - 1 ∧ 2 * ℓ ∣ q - 1 ∧ p % 8 = 7 ∧
      (q % 8 = 1 ∨ q % 8 = 7) ∧ p ^ 3 * (2 * ℓ + 1) ^ 2 < 2 ^ ℓ ∧
      3 * (((p - 1) / (2 * ℓ) : ℕ) : ℤ) + 2 * (((q - 1) / (2 * ℓ) : ℕ) : ℤ) ≡
        fermatQuotient ℓ 2 [ZMOD (2 * ℓ : ℕ)] := by
  have hℓ2 : ℓ ≠ 2 := by omega
  have hN0 : 2 ^ ℓ - 1 ≠ 0 := two_pow_sub_one_ne_zero (by omega)
  have hdp : p ∣ 2 ^ ℓ - 1 := h ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by norm_num)) _
  have hdq : q ∣ 2 ^ ℓ - 1 := h ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by norm_num)) _
  -- facts for a prime factor `r` of `M_ℓ`
  have fac : ∀ r, r.Prime → r ∣ 2 ^ ℓ - 1 →
      r ≠ 2 ∧ ordTwo r = ℓ ∧ 2 * ℓ ∣ r - 1 ∧ 2 * ℓ + 1 ≤ r ∧ (r % 8 = 1 ∨ r % 8 = 7) := by
    intro r hr hrd
    have hr2 : r ≠ 2 := by rintro rfl; exact two_pow_sub_one_odd ℓ (by omega) hrd
    have hord : ordTwo r = ℓ := orderOf_two_of_dvd hℓ hr hrd
    have h1 := dvd_sub_one_of_dvd_two_pow hℓ hr hrd
    have hodd : 2 ∣ r - 1 := by have := hr.eq_two_or_odd; omega
    have h2l : 2 * ℓ ∣ r - 1 :=
      ((Nat.coprime_primes Nat.prime_two hℓ).mpr (Ne.symm hℓ2)).mul_dvd_of_dvd_of_dvd hodd h1
    have hge : 2 * ℓ + 1 ≤ r := by
      have := Nat.le_of_dvd (by have := hr.two_le; omega) h2l; omega
    have := Fact.mk hr
    have hsq : IsSquare (2 : ZMod r) := by
      have h2 : (2 : ZMod r) ^ ℓ = 1 := by
        have := (pow_sub_one_dvd_iff (ℓ := r) ℓ (by norm_num : 1 ≤ 2)).mp hrd
        exact_mod_cast this
      obtain ⟨k, hk⟩ : ∃ k, ℓ = 2 * k + 1 := ⟨ℓ / 2, by have := hℓ.eq_two_or_odd; omega⟩
      refine ⟨2 ^ (k + 1), ?_⟩
      rw [← pow_add, show k + 1 + (k + 1) = ℓ + 1 by omega, pow_succ, h2, one_mul]
    exact ⟨hr2, hord, h2l, hge, (ZMod.exists_sq_eq_two_iff hr2).mp hsq⟩
  obtain ⟨hp2, hop, h2p, hgep, hp8⟩ := fac p hp hdp
  obtain ⟨hq2, hoq, h2q, hgeq, hq8⟩ := fac q hq hdq
  -- the valuations
  have hpq' : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have vp : multiplicity p (2 ^ ℓ - 1) = 3 := by
    refine mult_eq_of hp hN0 (h ▸ dvd_mul_right _ _) ?_
    rw [h]; intro hd
    have : p ∣ q ^ 2 := by
      rw [pow_succ] at hd
      exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 3) hd
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow this))
  have vq : multiplicity q (2 ^ ℓ - 1) = 2 := by
    refine mult_eq_of hq hN0 (h ▸ dvd_mul_left _ _) ?_
    rw [h]; intro hd
    have : q ∣ p ^ 3 := by
      rw [pow_succ'] at hd
      exact Nat.dvd_of_mul_dvd_mul_right (pow_pos hq.pos 2) hd
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow this)).symm
  have notdvd : ∀ r, r.Prime → 2 * ℓ + 1 ≤ r → multiplicity r ℓ = 0 := by
    intro r hr hge
    apply multiplicity_eq_zero_of_not_dvd
    intro hd; have := Nat.le_of_dvd hℓ.pos hd; omega
  have wp : wTwo p = 3 := by
    have := lte hp hp2 (hop ▸ dvd_rfl) hℓ.ne_zero
    rw [vp, notdvd p hp hgep] at this; omega
  have wq : wTwo q = 2 := by
    have := lte hq hq2 (hoq ▸ dvd_rfl) hℓ.ne_zero
    rw [vq, notdvd q hq hgeq] at this; omega
  -- residues mod 8
  have hM8 : (2 ^ ℓ - 1) % 8 = 7 := by
    have : 8 ∣ 2 ^ ℓ := by
      rw [show ℓ = 3 + (ℓ - 3) by omega, pow_add]; exact dvd_mul_right _ _
    have : 8 ≤ 2 ^ ℓ := Nat.le_of_dvd (by positivity) this
    omega
  have hp8' : p % 8 = 7 := by
    rw [h, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod (a := q)] at hM8
    rcases hp8 with h1 | h1 <;> rcases hq8 with h2 | h2 <;> rw [h1, h2] at hM8 <;>
      norm_num at hM8 <;> omega
  -- size
  have hsize : p ^ 3 * (2 * ℓ + 1) ^ 2 < 2 ^ ℓ := by
    have : p ^ 3 * (2 * ℓ + 1) ^ 2 ≤ p ^ 3 * q ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgeq 2)
    have h1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    omega
  refine ⟨wp, wq, h2p, h2q, hp8', hq8, hsize, ?_⟩
  -- the congruence
  obtain ⟨s, hs⟩ := h2p
  obtain ⟨t, ht⟩ := h2q
  have hs' : (p - 1) / (2 * ℓ) = s := by rw [hs, Nat.mul_div_cancel_left _ (by omega)]
  have ht' : (q - 1) / (2 * ℓ) = t := by rw [ht, Nat.mul_div_cancel_left _ (by omega)]
  rw [hs', ht']
  have hpz : (p : ℤ) = 1 + 2 * ℓ * s := by
    have : p = 1 + 2 * ℓ * s := by have := hp.two_le; omega
    exact_mod_cast this
  have hqz : (q : ℤ) = 1 + 2 * ℓ * t := by
    have : q = 1 + 2 * ℓ * t := by have := hq.two_le; omega
    exact_mod_cast this
  have hF := pow_eq_one_add_fermatQuotient hℓ (a := 2) (by
    intro hd
    have : ℓ ∣ 2 := by exact_mod_cast hd
    exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp this))
  have hMz : (2 : ℤ) ^ ℓ - 1 = (p : ℤ) ^ 3 * q ^ 2 := by
    have : ((2 ^ ℓ - 1 : ℕ) : ℤ) = ((p ^ 3 * q ^ 2 : ℕ) : ℤ) := by rw [h]
    push_cast [Nat.one_le_two_pow] at this; exact this
  have h2l : (2 : ℤ) ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
    rw [← pow_succ']; congr 1; omega
  set Q := fermatQuotient ℓ 2
  set L : ℤ := (ℓ : ℤ)
  set x : ℤ := 2 * L * s
  set y : ℤ := 2 * L * t
  set K : ℤ := t ^ 2 * (1 + 3 * x + 3 * x ^ 2 + x ^ 3) + s * t * (6 + 6 * x + 2 * x ^ 2) +
    s ^ 2 * (3 + x)
  have hL0 : (0 : ℤ) < L := by simp only [L]; exact_mod_cast hℓ.pos
  have hL : (2 : ℤ) * L ≠ 0 := by positivity
  have e : 2 * L * (Q - (3 * s + 2 * t) - 2 * L * K) = 0 := by
    rw [hpz, hqz] at hMz
    simp only [x, K]
    linear_combination hMz - h2l - 2 * hF
  have e2 : Q - (3 * s + 2 * t) = 2 * L * K := by
    have := (mul_eq_zero.mp e).resolve_left hL
    linarith
  rw [Int.modEq_iff_dvd]
  exact ⟨K, by push_cast; rw [e2]⟩

end NonWieferich
