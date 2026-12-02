import Mathlib

/-!
# Lemma F (round 76)

For an odd prime `p`, an integer `a` and `n ≥ 0` with `p ∣ a^n - 1` and `v = v_p(a^n - 1)`,
\[ (a^n - 1)/p ≡ -n·q_p(a) \pmod{p^v}, \qquad q_p(a) = (a^{p-1} - 1)/p. \]

We prove the slightly stronger divisibility form `lemmaF_core`: for *every* `v ≥ 1` with
`p^v ∣ a^n - 1`, one has `p^(v+1) ∣ (a^n - 1) + n (a^(p-1) - 1)`. The paper form
`lemmaF` (exact quotients, `v = padicValInt p (a^n-1)`) follows.

The proof avoids the lifting-the-exponent lemma: it compares two expansions of
`t = a^{n(p-1)} - 1`, namely `(1+x)^{p-1} - 1` with `x = a^n - 1` and `(1+y)^n - 1` with
`y = a^{p-1} - 1`, and bounds `v` by the exact valuation of `n y`.
-/

namespace NonWieferich

/-- The Fermat quotient `q_p(a) = (a^(p-1) - 1)/p` (integer division; exact when `p ∤ a`). -/
def fermatQuotient (p : ℕ) (a : ℤ) : ℤ := (a ^ (p - 1) - 1) / p

/-- `x^2 ∣ (1+x)^m - 1 - m x`. -/
lemma sq_dvd_one_add_pow_sub (x : ℤ) (m : ℕ) : x ^ 2 ∣ (1 + x) ^ m - 1 - m * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨(1 + x) * c + m, by push_cast; linear_combination (1 + x) * hc⟩

/-- `X^2 ∣ (w+X)^(m+1) - w^(m+1) - (m+1) w^m X`. -/
lemma sq_dvd_add_pow_sub (w X : ℤ) (m : ℕ) :
    X ^ 2 ∣ (w + X) ^ (m + 1) - w ^ (m + 1) - (m + 1) * w ^ m * X := by
  induction m with
  | zero => exact ⟨0, by ring⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨(w + X) * c + (m + 1) * w ^ m, by push_cast; linear_combination (w + X) * hc⟩

/-- `z^3 ∣ (1+z)^m - 1 - m z - C(m,2) z^2`. -/
lemma cube_dvd_one_add_pow_sub (z : ℤ) (m : ℕ) :
    z ^ 3 ∣ (1 + z) ^ m - 1 - m * z - (m.choose 2 : ℕ) * z ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    have hch : (((m + 1).choose 2 : ℕ) : ℤ) = (m.choose 2 : ℕ) + m := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring
    refine ⟨(1 + z) * c + (m.choose 2 : ℕ), ?_⟩
    rw [hch]; push_cast; linear_combination (1 + z) * hc

lemma choose_two_of_odd {p : ℕ} (hodd : Odd p) : ∃ r : ℕ, p.choose 2 = p * r := by
  obtain ⟨r, rfl⟩ := hodd
  refine ⟨r, ?_⟩
  rw [Nat.choose_two_right]
  have : (2 * r + 1) * (2 * r + 1 - 1) = 2 * ((2 * r + 1) * r) := by
    rw [Nat.add_sub_cancel]; ring
  rw [this, Nat.mul_div_cancel_left _ two_pos]

/-- One `p`-power step: if `p^w ∣ z` with `w ≥ 1` and `p` odd, then
`p^(2w+1) ∣ (1+z)^p - 1 - p z`. -/
lemma pow_step {p : ℕ} (hodd : Odd p) (z : ℤ) (w : ℕ) (hz : (p : ℤ) ^ (w + 1) ∣ z) :
    (p : ℤ) ^ (2 * (w + 1) + 1) ∣ (1 + z) ^ p - 1 - p * z := by
  obtain ⟨e, rfl⟩ := hz
  obtain ⟨r, hr⟩ := choose_two_of_odd hodd
  obtain ⟨c, hc⟩ := cube_dvd_one_add_pow_sub ((p : ℤ) ^ (w + 1) * e) p
  rw [hr] at hc
  push_cast at hc
  exact ⟨r * e ^ 2 + (p : ℤ) ^ w * e ^ 3 * c, by linear_combination hc⟩

/-- Iterated `p`-power steps: if `p^u ∣ y` with `u ≥ 1`, then
`p^(2u+s) ∣ (1+y)^(p^s) - 1 - p^s y` for all `s`. -/
lemma pow_iter {p : ℕ} (hodd : Odd p) (y : ℤ) (u : ℕ) (hu : 1 ≤ u) (hy : (p : ℤ) ^ u ∣ y) :
    ∀ s : ℕ, (p : ℤ) ^ (2 * u + s) ∣ (1 + y) ^ (p ^ s) - 1 - (p : ℤ) ^ s * y := by
  intro s
  induction s with
  | zero => exact ⟨0, by ring⟩
  | succ s ih =>
    obtain ⟨E, hE⟩ := ih
    obtain ⟨f, hf⟩ := hy
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    set A := (1 + y) ^ (p ^ s) with hA
    have hz : (p : ℤ) ^ ((u' + s) + 1) ∣ A - 1 :=
      ⟨f + (p : ℤ) ^ (u' + 1) * E, by rw [hf] at hE; linear_combination hE⟩
    obtain ⟨F, hF⟩ := pow_step hodd (A - 1) (u' + s) hz
    rw [add_sub_cancel] at hF
    refine ⟨(p : ℤ) ^ s * F + E, ?_⟩
    rw [pow_succ, pow_mul, ← hA]
    linear_combination hF + (p : ℤ) * hE

/-- **Lemma F, divisibility form.** For an odd prime `p` and `v ≥ 1` with `p^v ∣ a^n - 1`:
`p^(v+1) ∣ (a^n - 1) + n (a^(p-1) - 1)`. -/
theorem lemmaF_core {p : ℕ} (hp : p.Prime) (hodd : Odd p) (a : ℤ) (n v : ℕ) (hv1 : 1 ≤ v)
    (hv : (p : ℤ) ^ v ∣ a ^ n - 1) : (p : ℤ) ^ (v + 1) ∣ (a ^ n - 1) + n * (a ^ (p - 1) - 1) := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hp1 : 1 ≤ p := hp.one_lt.le
  -- p ∤ a
  have hpa : ¬ (p : ℤ) ∣ a := by
    intro h
    have h1 : (p : ℤ) ∣ a ^ n - 1 := (dvd_pow_self _ (by omega : v ≠ 0)).trans hv
    have h2 : (p : ℤ) ∣ a ^ n := dvd_pow h (by omega)
    have : (p : ℤ) ∣ 1 := by have := dvd_sub h2 h1; simpa using this
    exact hpz.not_dvd_one this
  have hcop : IsCoprime a p := by
    exact ((Prime.coprime_iff_not_dvd hpz).mpr hpa).symm
  -- notation
  set x := a ^ n - 1 with hx
  set y := a ^ (p - 1) - 1 with hy
  set t := a ^ (n * (p - 1)) - 1 with ht
  -- (1): p^(v+1) ∣ t + x
  have h1 : (p : ℤ) ^ (v + 1) ∣ t + x := by
    obtain ⟨c, hc⟩ := sq_dvd_one_add_pow_sub x (p - 1)
    obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
    obtain ⟨g, hg⟩ := hv
    have hP : (((p - 1 : ℕ)) : ℤ) = p - 1 := by push_cast [Nat.cast_sub hp1]; ring
    have hax : 1 + x = a ^ n := by rw [hx]; ring
    rw [hax, hP, ← pow_mul] at hc
    refine ⟨(p : ℤ) ^ v' * g ^ 2 * c + g, ?_⟩
    rw [ht]
    rw [hg] at hc
    linear_combination hc + hg
  -- Fermat: p ∣ y
  have hpy : (p : ℤ) ∣ y := Int.prime_dvd_pow_sub_one hp hcop
  by_cases hy0 : y = 0
  · -- then t = 0 and p^(v+1) ∣ x
    have ht0 : t = 0 := by
      have : a ^ (p - 1) = 1 := by linear_combination hy0
      rw [ht, mul_comm, pow_mul, this, one_pow, sub_self]
    rw [hy0, mul_zero, add_zero]
    simpa [ht0] using h1
  -- exact valuation of y
  have := Fact.mk hp
  set u := padicValInt p y with hu
  have hyu : (p : ℤ) ^ u ∣ y := padicValInt_dvd y
  have hyu1 : ¬ (p : ℤ) ^ (u + 1) ∣ y := by
    rw [padicValInt_dvd_iff]; omega
  have hu1 : 1 ≤ u := by
    have := (padicValInt_dvd_iff 1 y).mp (by simpa using hpy)
    omega
  -- n = p^s * m with p ∤ m
  obtain ⟨s, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.ne_one
  -- (2): p^(2u+s) ∣ t - n y
  have h2 : (p : ℤ) ^ (2 * u + s) ∣ t - ((p ^ s * m : ℕ) : ℤ) * y := by
    have hit := pow_iter hodd y u hu1 hyu s
    set z := (1 + y) ^ (p ^ s) - 1 with hz
    have hzdvd : (p : ℤ) ^ (u + s) ∣ z := by
      have h3 : (p : ℤ) ^ (u + s) ∣ (p : ℤ) ^ s * y := by
        rw [pow_add, mul_comm ((p : ℤ) ^ u)]; exact mul_dvd_mul_left _ hyu
      have h4 : (p : ℤ) ^ (u + s) ∣ (p : ℤ) ^ (2 * u + s) := pow_dvd_pow _ (by omega)
      have := dvd_add (h4.trans hit) h3
      simpa using this
    have hsq : (p : ℤ) ^ (2 * u + s) ∣ z ^ 2 := by
      have := pow_dvd_pow_of_dvd hzdvd 2
      rw [← pow_mul] at this
      exact (pow_dvd_pow _ (by omega)).trans this
    have hid : t - ((p ^ s * m : ℕ) : ℤ) * y
        = ((1 + z) ^ m - 1 - m * z) + m * ((1 + y) ^ (p ^ s) - 1 - (p : ℤ) ^ s * y) := by
      have h1y : 1 + y = a ^ (p - 1) := by rw [hy]; ring
      have h1z : 1 + z = (1 + y) ^ (p ^ s) := by rw [hz]; ring
      have eA : a ^ (p ^ s * m * (p - 1)) = (1 + z) ^ m := by
        rw [h1z, h1y, ← pow_mul, ← pow_mul]; congr 1; ring
      rw [ht, eA, hz]; push_cast; ring
    rw [hid]
    exact dvd_add (hsq.trans (sq_dvd_one_add_pow_sub z m)) (dvd_mul_of_dvd_right hit _)
  -- v + 1 ≤ 2u + s
  have hvle : v + 1 ≤ 2 * u + s := by
    by_contra hlt
    push Not at hlt
    have hxd : (p : ℤ) ^ (2 * u + s) ∣ x := (pow_dvd_pow _ (by omega)).trans hv
    have htd : (p : ℤ) ^ (2 * u + s) ∣ t := by
      have := dvd_sub ((pow_dvd_pow _ (by omega)).trans h1) hxd
      simpa using this
    have hny : (p : ℤ) ^ (2 * u + s) ∣ ((p ^ s * m : ℕ) : ℤ) * y := by
      have := dvd_sub htd h2
      simpa using this
    have hmy : (p : ℤ) ^ (u + 1) ∣ (m : ℤ) * y := by
      have h5 : (p : ℤ) ^ (2 * u + s) = (p : ℤ) ^ s * ((p : ℤ) ^ (u + 1) * (p : ℤ) ^ (u - 1)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [h5] at hny
      push_cast at hny
      rw [mul_assoc] at hny
      have hps : (p : ℤ) ^ s ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      exact (dvd_of_mul_right_dvd ((mul_dvd_mul_iff_left hps).mp hny))
    have hcm : IsCoprime ((p : ℤ) ^ (u + 1)) (m : ℤ) := by
      apply IsCoprime.pow_left
      exact (Prime.coprime_iff_not_dvd hpz).mpr (by exact_mod_cast hpm)
    exact hyu1 (hcm.dvd_of_dvd_mul_left hmy)
  have := dvd_sub h1 ((pow_dvd_pow _ hvle).trans h2)
  have e : t + x - (t - ((p ^ s * m : ℕ) : ℤ) * y) = x + ((p ^ s * m : ℕ) : ℤ) * y := by ring
  rw [e] at this
  exact this

/-- **Lemma F (round 76), paper form.** Let `p` be an odd prime with `p ∣ a^n - 1`, and
`v = v_p(a^n - 1)`. Then `(a^n - 1)/p ≡ -n q_p(a) (mod p^v)`. -/
theorem lemmaF {p : ℕ} (hp : p.Prime) (hodd : Odd p) (a : ℤ) (n : ℕ)
    (hdiv : (p : ℤ) ∣ a ^ n - 1) :
    (a ^ n - 1) / p ≡ -(n * fermatQuotient p a) [ZMOD (p : ℤ) ^ padicValInt p (a ^ n - 1)] := by
  have := Fact.mk hp
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set v := padicValInt p (a ^ n - 1) with hvdef
  rw [Int.modEq_iff_dvd]
  by_cases hx0 : a ^ n - 1 = 0
  · -- then v = 0
    simp [hvdef, hx0]
  have hv1 : 1 ≤ v := by
    have := (padicValInt_dvd_iff 1 (a ^ n - 1)).mp (by simpa using hdiv)
    omega
  have hcore := lemmaF_core hp hodd a n v hv1 (padicValInt_dvd _)
  -- p ∤ a, so p ∣ a^(p-1) - 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hx0
  have hpa : ¬ (p : ℤ) ∣ a := by
    intro h
    have : (p : ℤ) ∣ 1 := by
      have := dvd_sub (dvd_pow h (by omega : n ≠ 0)) hdiv; simpa using this
    exact hpz.not_dvd_one this
  have hcop : IsCoprime a p := by
    exact ((Prime.coprime_iff_not_dvd hpz).mpr hpa).symm
  obtain ⟨X, hX⟩ := hdiv
  obtain ⟨Y, hY⟩ := Int.prime_dvd_pow_sub_one hp hcop
  have hq : fermatQuotient p a = Y := by
    rw [fermatQuotient, hY, Int.mul_ediv_cancel_left _ hp0]
  rw [hq, hX, Int.mul_ediv_cancel_left _ hp0]
  rw [hX, hY] at hcore
  obtain ⟨k, hk⟩ := hcore
  refine ⟨-k, ?_⟩
  have : (p : ℤ) * (X + n * Y) = (p : ℤ) * ((p : ℤ) ^ v * k) := by
    linear_combination hk
  have := mul_left_cancel₀ hp0 this
  linear_combination -this

end NonWieferich
