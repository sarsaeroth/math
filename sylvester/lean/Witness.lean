import Mathlib

/-!
# Witnesses of `G(p) = gcd(2^p - 1, 3^p - 1)`

For a prime `p` put `G(p) = gcd(2^p - 1, 3^p - 1)`. A prime `ℓ ∣ G(p)` is a *witness* for `p`.

* `pow_sub_one_dvd_iff`: `ℓ ∣ a^n - 1 ↔ (a : ZMod ℓ)^n = 1` (bridge lemma used throughout).
* `exists_pow_eq_of_pow_eq_one`: in `ZMod ℓ` (`ℓ` prime), if `ord g = p` and `x^p = 1`, then
  `x = g^k` for some `k < p` (the subgroup of order `p` is unique).
* `witness_orderOf`: `ℓ ∣ G(p)` ⇒ `ord_ℓ 2 = ord_ℓ 3 = p`.
* `witness_two_mul_dvd`: `ℓ ∣ G(p)`, `p` odd ⇒ `2p ∣ ℓ - 1`; `witness_ge`: `ℓ ≥ 2p + 1`.
* `witness_mod24`: `ℓ ∣ G(p)`, `p` odd ⇒ `ℓ ≡ ±1 (mod 24)`.
* `G_coprime`: for distinct primes `p ≠ p'`, `gcd(G(p), G(p')) = 1`.
* `sophieGermain_dvd_G`: `p > 3`, `p ≡ 3 (mod 4)`, `2p + 1` prime ⇒ `2p + 1 ∣ G(p)`.
-/

namespace NonWieferich

/-- `G(n) = gcd(2^n - 1, 3^n - 1)`. -/
def G (n : ℕ) : ℕ := Nat.gcd (2 ^ n - 1) (3 ^ n - 1)

/-- Bridge: `ℓ ∣ a^n - 1 ↔ a^n = 1` in `ZMod ℓ` (for `a ≥ 1`). -/
lemma pow_sub_one_dvd_iff {ℓ a : ℕ} (n : ℕ) (ha : 1 ≤ a) :
    ℓ ∣ a ^ n - 1 ↔ (a : ZMod ℓ) ^ n = 1 := by
  have h1 : 1 ≤ a ^ n := Nat.one_le_pow _ _ ha
  rw [← Nat.modEq_iff_dvd' h1, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact eq_comm

lemma two_pow_sub_one_odd (n : ℕ) (hn : 1 ≤ n) : ¬ 2 ∣ 2 ^ n - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [pow_succ]; omega

lemma three_not_dvd_three_pow_sub_one (n : ℕ) (hn : 1 ≤ n) : ¬ 3 ∣ 3 ^ n - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
  rw [pow_succ]; omega

/-- In `ZMod ℓ` the elements `x` with `x^p = 1` are the powers of any `g` of order `p`. -/
theorem exists_pow_eq_of_pow_eq_one {ℓ p : ℕ} [Fact ℓ.Prime] {g x : ZMod ℓ}
    (hg : orderOf g = p) (hp : 0 < p) (hx : x ^ p = 1) : ∃ k < p, g ^ k = x := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [orderOf_eq_zero_iff'.mpr] at hg
    · omega
    · intro n hn h; rw [zero_pow hn.ne'] at h; exact zero_ne_one h
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [zero_pow hp.ne'] at hx; exact zero_ne_one hx
  set ug := Units.mk0 g hg0
  set ux := Units.mk0 x hx0
  have hug : orderOf ug = p := by rw [← orderOf_units]; exact hg
  have hux : ux ^ p = 1 := Units.ext (by simp [ux, hx])
  -- the kernel of `x ↦ x^p` has order `p` and contains `⟨ug⟩`
  have hpd : p ∣ ℓ - 1 := by rw [← hug]; exact ZMod.orderOf_units_dvd_card_sub_one ug
  have hle : Subgroup.zpowers ug ≤ (powMonoidHom p : (ZMod ℓ)ˣ →* (ZMod ℓ)ˣ).ker := by
    rw [Subgroup.zpowers_le]
    rw [MonoidHom.mem_ker, powMonoidHom_apply, ← hug, pow_orderOf_eq_one]
  have heq : Subgroup.zpowers ug = (powMonoidHom p : (ZMod ℓ)ˣ →* (ZMod ℓ)ˣ).ker := by
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [IsCyclic.card_powMonoidHom_ker, Nat.card_zpowers, hug, Nat.card_eq_fintype_card,
      ZMod.card_units, Nat.gcd_eq_right hpd]
  have hmem : ux ∈ Subgroup.zpowers ug := by
    rw [heq, MonoidHom.mem_ker, powMonoidHom_apply, hux]
  classical
  rw [mem_zpowers_iff_mem_range_orderOf, Finset.mem_image] at hmem
  obtain ⟨k, hk, hk'⟩ := hmem
  rw [Finset.mem_range, hug] at hk
  refine ⟨k, hk, ?_⟩
  have := congrArg Units.val hk'
  simpa [ug, ux] using this

lemma ne_two_of_dvd_G {ℓ p : ℕ} (hp : 1 ≤ p) (h : ℓ ∣ G p) : ℓ ≠ 2 := by
  rintro rfl; exact two_pow_sub_one_odd p hp (h.trans (Nat.gcd_dvd_left _ _))

lemma ne_three_of_dvd_G {ℓ p : ℕ} (hp : 1 ≤ p) (h : ℓ ∣ G p) : ℓ ≠ 3 := by
  rintro rfl; exact three_not_dvd_three_pow_sub_one p hp (h.trans (Nat.gcd_dvd_right _ _))

lemma dvd_G_iff {ℓ p : ℕ} : ℓ ∣ G p ↔ (2 : ZMod ℓ) ^ p = 1 ∧ (3 : ZMod ℓ) ^ p = 1 := by
  rw [G, Nat.dvd_gcd_iff, pow_sub_one_dvd_iff p (by norm_num : 1 ≤ 2),
    pow_sub_one_dvd_iff p (by norm_num : 1 ≤ 3)]
  push_cast; rfl

/-- **Witness structure, orders.** If `ℓ` is a prime dividing `G(p)`, `p` prime, then
`ord_ℓ 2 = ord_ℓ 3 = p`. -/
theorem witness_orderOf {ℓ p : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (h : ℓ ∣ G p) :
    orderOf (2 : ZMod ℓ) = p ∧ orderOf (3 : ZMod ℓ) = p := by
  have := Fact.mk hp
  have := Fact.mk hℓ
  have hℓ2 := ne_two_of_dvd_G hp.one_lt.le h
  obtain ⟨h2, h3⟩ := dvd_G_iff.mp h
  refine ⟨orderOf_eq_prime h2 ?_, orderOf_eq_prime h3 ?_⟩
  · intro h21
    have : (1 : ZMod ℓ) = 0 := by linear_combination h21
    exact one_ne_zero this
  · intro h31
    have h20 : ((2 : ℕ) : ZMod ℓ) = 0 := by push_cast; linear_combination h31
    rw [ZMod.natCast_eq_zero_iff] at h20
    exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h20)

/-- `p ∣ ℓ - 1` for a witness `ℓ` of `p`. -/
theorem witness_dvd_sub_one {ℓ p : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (h : ℓ ∣ G p) :
    p ∣ ℓ - 1 := by
  have := Fact.mk hℓ
  have h2 := (witness_orderOf hp hℓ h).1
  rw [← h2]
  apply ZMod.orderOf_dvd_card_sub_one
  intro h0; rw [h0, orderOf_eq_zero_iff'.mpr] at h2
  · exact hp.ne_zero h2.symm
  · intro n hn h; rw [zero_pow hn.ne'] at h; exact zero_ne_one h

/-- **Witness structure, `ℓ ≡ 1 (mod 2p)`.** -/
theorem witness_two_mul_dvd {ℓ p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (h : ℓ ∣ G p) : 2 * p ∣ ℓ - 1 := by
  have h1 := witness_dvd_sub_one hp hℓ h
  have hℓ2 := ne_two_of_dvd_G hp.one_lt.le h
  have hodd : 2 ∣ ℓ - 1 := by
    rcases hℓ.eq_two_or_odd with h' | h'
    · exact absurd h' hℓ2
    · omega
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
  exact hcop.mul_dvd_of_dvd_of_dvd hodd h1

/-- A witness satisfies `ℓ ≥ 2p + 1`. -/
theorem witness_ge {ℓ p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (h : ℓ ∣ G p) :
    2 * p + 1 ≤ ℓ := by
  have h2 := hℓ.two_le
  have h3 : 2 * p ≤ ℓ - 1 := Nat.le_of_dvd (by omega) (witness_two_mul_dvd hp hp2 hℓ h)
  omega

lemma not_isSquare_two_zmod3 : ¬ IsSquare ((2 : ℕ) : ZMod 3) := by decide

lemma isSquare_one_zmod3 : IsSquare ((1 : ℕ) : ZMod 3) := ⟨1, by decide⟩

lemma three_isSquare_iff {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) (h3 : ℓ ≠ 3) :
    IsSquare (3 : ZMod ℓ) ↔ (ℓ % 4 = 1 ∧ ℓ % 3 = 1) ∨ (ℓ % 4 = 3 ∧ ℓ % 3 = 2) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hc : ((3 : ℕ) : ZMod ℓ) = 3 := by norm_num
  have hm3 : (ℓ : ZMod 3) = ((ℓ % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod ℓ 3).symm
  have hℓ3 : ℓ % 3 = 1 ∨ ℓ % 3 = 2 := by
    have : ℓ % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ ℓ := Nat.dvd_of_mod_eq_zero h0
      exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (Fact.out)).mp this).symm
    omega
  have hℓ4 : ℓ % 4 = 1 ∨ ℓ % 4 = 3 := by
    rcases (Fact.out : ℓ.Prime).eq_two_or_odd with h' | h'
    · exact absurd h' h2
    · omega
  have n2 := not_isSquare_two_zmod3
  have s1 := isSquare_one_zmod3
  rw [← hc]
  rcases hℓ4 with h4 | h4
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by norm_num), hm3]
    rcases hℓ3 with h' | h' <;> rw [h']
    · exact ⟨fun _ => Or.inl ⟨h4, by omega⟩, fun _ => s1⟩
    · exact ⟨fun hs => absurd hs n2, fun hh => by omega⟩
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4 (by norm_num) h3, hm3]
    rcases hℓ3 with h' | h' <;> rw [h']
    · exact ⟨fun hs => absurd s1 hs, fun hh => by omega⟩
    · exact ⟨fun _ => Or.inr ⟨h4, by omega⟩, fun _ => n2⟩

/-- **Witness structure, `ℓ ≡ ±1 (mod 24)`.** For an odd prime `p` and a prime `ℓ ∣ G(p)`,
`2` and `3` are squares mod `ℓ` (as `2 = (2^((p+1)/2))^2`), hence `ℓ ≡ ±1 (mod 24)`. -/
theorem witness_mod24 {ℓ p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (h : ℓ ∣ G p) :
    ℓ % 24 = 1 ∨ ℓ % 24 = 23 := by
  have := Fact.mk hℓ
  have hℓ2 := ne_two_of_dvd_G hp.one_lt.le h
  have hℓ3 := ne_three_of_dvd_G hp.one_lt.le h
  obtain ⟨h2, h3⟩ := dvd_G_iff.mp h
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := by
    rcases hp.eq_two_or_odd with h' | h'
    · exact absurd h' hp2
    · exact ⟨p / 2, by omega⟩
  have sq : ∀ a : ZMod ℓ, a ^ p = 1 → IsSquare a := by
    intro a ha
    refine ⟨a ^ (k + 1), ?_⟩
    rw [← pow_add, show k + 1 + (k + 1) = p + 1 by omega, pow_succ, ha, one_mul]
  have s2 := (ZMod.exists_sq_eq_two_iff hℓ2).mp (sq 2 h2)
  have s3 := (three_isSquare_iff hℓ2 hℓ3).mp (sq 3 h3)
  omega

/-- **Pairwise coprimality.** For distinct primes `p ≠ p'`, `gcd(G(p), G(p')) = 1`. -/
theorem G_coprime {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) (hne : p ≠ p') :
    Nat.Coprime (G p) (G p') := by
  apply Nat.coprime_of_dvd
  intro ℓ hℓ h1 h2
  exact hne ((witness_orderOf hp hℓ h1).1.symm.trans (witness_orderOf hp' hℓ h2).1)

/-- **Sophie Germain forcing.** If `p > 3` is prime, `p ≡ 3 (mod 4)` and `ℓ = 2p + 1` is prime,
then `ℓ ∣ G(p)`: `ℓ ≡ 7 (mod 8)` and `ℓ ≡ 2 (mod 3)`, so `2, 3` are squares mod `ℓ`, and Euler's
criterion gives `2^p ≡ 3^p ≡ 1`. -/
theorem sophieGermain_dvd_G {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hp4 : p % 4 = 3)
    (hℓ : (2 * p + 1).Prime) : (2 * p + 1) ∣ G p := by
  set ℓ := 2 * p + 1 with hℓdef
  have := Fact.mk hℓ
  have hp3' : p % 3 = 2 := by
    have h0 : p % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp this
      omega
    have h1 : p % 3 ≠ 1 := by
      intro h1
      have : 3 ∣ ℓ := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hℓ).mp this
      omega
    omega
  have hhalf : ℓ / 2 = p := by omega
  rw [dvd_G_iff]
  have euler : ∀ a : ZMod ℓ, a ≠ 0 → IsSquare a → a ^ p = 1 := by
    intro a ha hs
    rw [← hhalf]; exact (ZMod.euler_criterion ℓ ha).mp hs
  have h2ne : (2 : ZMod ℓ) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    have := Nat.le_of_dvd (by norm_num) h0'; omega
  have h3ne : (3 : ZMod ℓ) ≠ 0 := by
    intro h0
    have h0' : ((3 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    have := Nat.le_of_dvd (by norm_num) h0'; omega
  refine ⟨euler 2 h2ne ((ZMod.exists_sq_eq_two_iff (by omega)).mpr (by omega)), euler 3 h3ne ?_⟩
  exact (three_isSquare_iff (by omega) (by omega)).mpr (Or.inr ⟨by omega, by omega⟩)

end NonWieferich
