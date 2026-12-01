import Witness

/-!
# Erdős's `h(p) = b_p` at prime arguments (Lemma "basic facts")

* `gcdUpTo p m = gcd(a^p - 1 : 2 ≤ a ≤ m)`, `gcdPrimesUpTo p m = gcd(q^p - 1 : q ≤ m prime)`.
* `gcdUpTo_eq_gcdPrimesUpTo` (basic (d)): the two gcds coincide.
* `bp p` = the least `m ≥ 2` with `gcdUpTo p m = 1` (Erdős's `h(p)`; it exists, `exists_gcdUpTo_eq_one`).
* `bp_isLeast_prime`: `b_p` is the least prime `b` with `gcdPrimesUpTo p b = 1`.
* `bp_eq_three_iff` (basic (e)): for `p ≥ 2`, `b_p ≥ 3`, and `b_p = 3 ↔ G(p) = 1`.
* `lt_bp_iff_witness` (basic (b)): `r < b_p ↔ p` has a witness for `r`.
* `IsWitness` and its properties (basic (a)): `ord_ℓ 2 = p`, `2p ∣ ℓ - 1`, `ℓ > r`, disjointness.
* `nEll p ℓ` = least `n ≥ 1` with `n^p ≢ 1 (mod ℓ)`, i.e. the least positive integer outside the
  subgroup `H_ℓ = ker(x ↦ x^p)` of `(ℤ/ℓ)^×` (of order `p` when `p ∣ ℓ - 1`, `card_ker_pow`).
* `nEll_le_bp`, `exists_nEll_eq_bp` (basic (c)):
  `b_p = max{n_ℓ : ℓ prime, ℓ ≡ 1 (mod p)}`, the maximum being attained; `nEll_prime`.
-/

namespace NonWieferich

open Finset

/-- `gcd(a^p - 1 : 2 ≤ a ≤ m)`. -/
def gcdUpTo (p m : ℕ) : ℕ := (Icc 2 m).gcd (fun a => a ^ p - 1)

/-- `gcd(q^p - 1 : q ≤ m prime)`. -/
def gcdPrimesUpTo (p m : ℕ) : ℕ := ((Icc 2 m).filter Nat.Prime).gcd (fun q => q ^ p - 1)

/-- If `q^p ≡ 1 (mod d)` for every prime `q ≤ m`, then `a^p ≡ 1 (mod d)` for `1 ≤ a ≤ m`. -/
lemma pow_eq_one_of_primes {d p m : ℕ}
    (hq : ∀ q, q.Prime → q ≤ m → (q : ZMod d) ^ p = 1) :
    ∀ a, 1 ≤ a → a ≤ m → (a : ZMod d) ^ p = 1 := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha1 ham
    rcases Nat.lt_or_ge 1 a with h | h
    · have hq' := Nat.minFac_prime (show a ≠ 1 by omega)
      have hdvd := Nat.minFac_dvd a
      have hle := Nat.minFac_le (show 0 < a by omega)
      obtain ⟨c, hc⟩ := hdvd
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · rw [h0, mul_zero] at hc; omega
        · exact h0
      have hclt : c < a := by
        have := hq'.two_le
        rw [hc]; nlinarith
      have h1 := hq _ hq' (le_trans hle ham)
      have h2 := ih c hclt hc1 (by omega)
      rw [hc]; push_cast; rw [mul_pow, h1, h2, one_mul]
    · have : a = 1 := by omega
      subst this; simp

/-- **Basic facts (d).** `gcd(a^p - 1 : 2 ≤ a ≤ m) = gcd(q^p - 1 : q ≤ m prime)`. -/
theorem gcdUpTo_eq_gcdPrimesUpTo (p m : ℕ) : gcdUpTo p m = gcdPrimesUpTo p m := by
  apply Nat.dvd_antisymm
  · exact Finset.gcd_mono (Finset.filter_subset _ _)
  · rw [gcdUpTo, Finset.dvd_gcd_iff]
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [pow_sub_one_dvd_iff p (by omega)]
    refine pow_eq_one_of_primes ?_ a (by omega) ha.2
    intro q hq hqm
    rw [← pow_sub_one_dvd_iff p hq.one_lt.le]
    exact Finset.gcd_dvd (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.two_le, hqm⟩, hq⟩)

lemma dvd_gcdUpTo_iff {ℓ p m : ℕ} :
    ℓ ∣ gcdUpTo p m ↔ ∀ a, 2 ≤ a → a ≤ m → ℓ ∣ a ^ p - 1 := by
  rw [gcdUpTo, Finset.dvd_gcd_iff]
  simp only [Finset.mem_Icc, and_imp]

lemma dvd_gcdPrimesUpTo_iff {ℓ p m : ℕ} :
    ℓ ∣ gcdPrimesUpTo p m ↔ ∀ q, q.Prime → q ≤ m → ℓ ∣ q ^ p - 1 := by
  rw [gcdPrimesUpTo, Finset.dvd_gcd_iff]
  simp only [Finset.mem_filter, Finset.mem_Icc, and_imp]
  exact ⟨fun h q hq hqm => h q hq.two_le hqm hq, fun h q _ hqm hq => h q hq hqm⟩

lemma gcdUpTo_two (p : ℕ) : gcdUpTo p 2 = 2 ^ p - 1 := by
  simp [gcdUpTo]

lemma gcdUpTo_three (p : ℕ) : gcdUpTo p 3 = G p := by
  have : Icc 2 3 = {2, 3} := by decide
  simp [gcdUpTo, G, this]; rfl

lemma prime_dvd_self_pow_sub_one {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : 1 ≤ p) : ¬ ℓ ∣ ℓ ^ p - 1 := by
  intro h
  have h1 : ℓ ∣ ℓ ^ p := dvd_pow_self ℓ (by omega)
  have h2 : 1 ≤ ℓ ^ p := Nat.one_le_pow _ _ hℓ.pos
  have : ℓ ∣ ℓ ^ p - (ℓ ^ p - 1) := Nat.dvd_sub h1 h
  rw [show ℓ ^ p - (ℓ ^ p - 1) = 1 by omega] at this
  exact hℓ.one_lt.ne' (Nat.dvd_one.mp this)

/-- If a prime `ℓ` divides `gcdUpTo p m`, then `ℓ > m`. -/
lemma lt_of_dvd_gcdUpTo {ℓ p m : ℕ} (hp : 1 ≤ p) (hℓ : ℓ.Prime) (h : ℓ ∣ gcdUpTo p m) : m < ℓ := by
  by_contra hle
  exact prime_dvd_self_pow_sub_one hℓ hp (dvd_gcdUpTo_iff.mp h ℓ hℓ.two_le (by omega))

/-- `gcdUpTo p m = 1` for some `m ≥ 2` (e.g. `m = 2^p`). -/
theorem exists_gcdUpTo_eq_one {p : ℕ} (hp : 1 ≤ p) : ∃ m, 2 ≤ m ∧ gcdUpTo p m = 1 := by
  refine ⟨2 ^ p, ?_, ?_⟩
  · calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  · by_contra hne
    obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd hne
    have hlt := lt_of_dvd_gcdUpTo hp hℓ hdvd
    have h2 := dvd_gcdUpTo_iff.mp hdvd 2 le_rfl
      (by calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp)
    have h2p : 1 < 2 ^ p := Nat.one_lt_two_pow (by omega)
    have hle : ℓ ≤ 2 ^ p - 1 := Nat.le_of_dvd (by omega) h2
    omega

open Classical in
/-- `b_p = h(p)`: the least `m ≥ 2` with `gcd(a^p - 1 : 2 ≤ a ≤ m) = 1` (`0` if `p = 0`). -/
noncomputable def bp (p : ℕ) : ℕ :=
  if h : ∃ m, 2 ≤ m ∧ gcdUpTo p m = 1 then Nat.find h else 0

theorem bp_spec {p : ℕ} (hp : 1 ≤ p) :
    2 ≤ bp p ∧ gcdUpTo p (bp p) = 1 ∧ ∀ m, 2 ≤ m → m < bp p → gcdUpTo p m ≠ 1 := by
  classical
  have h := exists_gcdUpTo_eq_one hp
  have e : bp p = Nat.find h := by simp only [bp, h, dite_true]
  rw [e]
  refine ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun m hm hlt h1 => ?_⟩
  exact Nat.find_min h hlt ⟨hm, h1⟩

lemma gcdUpTo_eq_of_not_prime {p m : ℕ} (hm : 3 ≤ m) (hnp : ¬ m.Prime) :
    gcdUpTo p m = gcdUpTo p (m - 1) := by
  rw [gcdUpTo_eq_gcdPrimesUpTo, gcdUpTo_eq_gcdPrimesUpTo, gcdPrimesUpTo, gcdPrimesUpTo]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    rcases Nat.lt_or_ge q m with h | h
    · omega
    · exact absurd (show q = m by omega ▸ h3) hnp
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩

/-- `b_p` is prime. -/
theorem bp_prime {p : ℕ} (hp : 1 ≤ p) : (bp p).Prime := by
  obtain ⟨h2, h1, hmin⟩ := bp_spec hp
  by_contra hnp
  have h3 : 3 ≤ bp p := by
    rcases Nat.lt_or_ge (bp p) 3 with h | h
    · have : bp p = 2 := by omega
      exact absurd (this ▸ Nat.prime_two) hnp
    · exact h
  apply hmin (bp p - 1) (by omega) (by omega)
  rw [← gcdUpTo_eq_of_not_prime h3 hnp, h1]

/-- **Basic facts (d), second form.** `b_p` is the least prime `b` with
`gcd(q^p - 1 : q ≤ b prime) = 1`. -/
theorem bp_isLeast_prime {p : ℕ} (hp : 1 ≤ p) :
    IsLeast {b | b.Prime ∧ gcdPrimesUpTo p b = 1} (bp p) := by
  obtain ⟨h2, h1, hmin⟩ := bp_spec hp
  refine ⟨⟨bp_prime hp, by rw [← gcdUpTo_eq_gcdPrimesUpTo]; exact h1⟩, ?_⟩
  rintro b ⟨hb, hb1⟩
  by_contra hlt
  push Not at hlt
  exact hmin b hb.two_le hlt (by rw [gcdUpTo_eq_gcdPrimesUpTo]; exact hb1)

/-- **Basic facts (e).** For `p ≥ 1`: `b_p ≥ 3`, and `b_p = 3 ↔ G(p) = 1`. -/
theorem three_le_bp {p : ℕ} (hp : 2 ≤ p) : 3 ≤ bp p := by
  obtain ⟨h2, h1, hmin⟩ := bp_spec (by omega : 1 ≤ p)
  by_contra hlt
  have e : bp p = 2 := by omega
  rw [e, gcdUpTo_two] at h1
  have : 2 ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  omega

theorem bp_eq_three_iff {p : ℕ} (hp : 2 ≤ p) : bp p = 3 ↔ G p = 1 := by
  obtain ⟨h2, h1, hmin⟩ := bp_spec (by omega : 1 ≤ p)
  have h3 := three_le_bp hp
  constructor
  · intro e; rw [e, gcdUpTo_three] at h1; exact h1
  · intro hG
    by_contra hne
    exact hmin 3 (by norm_num) (by omega) (by rw [gcdUpTo_three]; exact hG)

/-- A *witness of `p` for `r`*: a prime `ℓ` with `q^p ≡ 1 (mod ℓ)` for every prime `q ≤ r`. -/
def IsWitness (p r ℓ : ℕ) : Prop := ℓ.Prime ∧ ∀ q, q.Prime → q ≤ r → ℓ ∣ q ^ p - 1

/-- **Basic facts (b).** For `p ≥ 1`, `r ≥ 2`: `r < b_p ↔ p` has a witness for `r`. -/
theorem lt_bp_iff_witness {p r : ℕ} (hp : 1 ≤ p) (hr : 2 ≤ r) :
    r < bp p ↔ ∃ ℓ, IsWitness p r ℓ := by
  obtain ⟨h2, h1, hmin⟩ := bp_spec hp
  constructor
  · intro hlt
    obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd (hmin r hr hlt)
    rw [gcdUpTo_eq_gcdPrimesUpTo, dvd_gcdPrimesUpTo_iff] at hdvd
    exact ⟨ℓ, hℓ, hdvd⟩
  · rintro ⟨ℓ, hℓ, hw⟩
    by_contra hle
    push Not at hle
    have : ℓ ∣ gcdUpTo p (bp p) := by
      rw [gcdUpTo_eq_gcdPrimesUpTo, dvd_gcdPrimesUpTo_iff]
      exact fun q hq hqb => hw q hq (le_trans hqb hle)
    rw [h1] at this
    exact hℓ.one_lt.ne' (Nat.dvd_one.mp this)

/-- `ℓ ∣ 2^p - 1` with `p` prime ⇒ `ord_ℓ 2 = p`. -/
lemma orderOf_two_of_dvd {ℓ p : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (h : ℓ ∣ 2 ^ p - 1) :
    orderOf (2 : ZMod ℓ) = p := by
  have := Fact.mk hp
  have := Fact.mk hℓ
  rw [pow_sub_one_dvd_iff p (by norm_num)] at h
  push_cast at h
  refine orderOf_eq_prime h ?_
  intro h21
  have : (1 : ZMod ℓ) = 0 := by linear_combination h21
  exact one_ne_zero this

lemma dvd_sub_one_of_dvd_two_pow {ℓ p : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (h : ℓ ∣ 2 ^ p - 1) :
    p ∣ ℓ - 1 := by
  have := Fact.mk hℓ
  have h2 := orderOf_two_of_dvd hp hℓ h
  rw [← h2]
  apply ZMod.orderOf_dvd_card_sub_one
  intro h0; rw [h0, orderOf_eq_zero_iff'.mpr] at h2
  · exact hp.ne_zero h2.symm
  · intro n hn h; rw [zero_pow hn.ne'] at h; exact zero_ne_one h

namespace IsWitness

variable {p r ℓ : ℕ}

theorem dvd_two (hw : IsWitness p r ℓ) (hr : 2 ≤ r) : ℓ ∣ 2 ^ p - 1 :=
  hw.2 2 Nat.prime_two hr

/-- **Basic facts (a).** `ord_ℓ 2 = p`. -/
theorem orderOf_two (hp : p.Prime) (hw : IsWitness p r ℓ) (hr : 2 ≤ r) :
    orderOf (2 : ZMod ℓ) = p := orderOf_two_of_dvd hp hw.1 (hw.dvd_two hr)

/-- **Basic facts (a).** `ℓ > r`. -/
theorem lt (hp : 1 ≤ p) (hw : IsWitness p r ℓ) : r < ℓ := by
  by_contra hle
  exact prime_dvd_self_pow_sub_one hw.1 hp (hw.2 ℓ hw.1 (by omega))

/-- **Basic facts (a).** `ℓ ≡ 1 (mod 2p)` for odd `p`. -/
theorem two_mul_dvd (hp : p.Prime) (hp2 : p ≠ 2) (hw : IsWitness p r ℓ) (hr : 2 ≤ r) :
    2 * p ∣ ℓ - 1 := by
  have h1 := dvd_sub_one_of_dvd_two_pow hp hw.1 (hw.dvd_two hr)
  have hℓ2 : ℓ ≠ 2 := by
    rintro rfl; exact two_pow_sub_one_odd p hp.one_lt.le (hw.dvd_two hr)
  have hodd : 2 ∣ ℓ - 1 := by
    rcases hw.1.eq_two_or_odd with h' | h'
    · exact absurd h' hℓ2
    · omega
  exact ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)).mul_dvd_of_dvd_of_dvd hodd h1

/-- **Basic facts (a).** Every prime `q ≤ r` lies in the subgroup of order `p` generated by `2`. -/
theorem mem_powers_two (hp : p.Prime) (hw : IsWitness p r ℓ) (hr : 2 ≤ r) {q : ℕ}
    (hq : q.Prime) (hqr : q ≤ r) : ∃ k < p, (2 : ZMod ℓ) ^ k = q := by
  have := Fact.mk hw.1
  have h := hw.2 q hq hqr
  rw [pow_sub_one_dvd_iff p hq.one_lt.le] at h
  exact exists_pow_eq_of_pow_eq_one (hw.orderOf_two hp hr) hp.pos h

/-- **Basic facts (a).** Distinct primes have disjoint sets of witnesses. -/
theorem eq_of_witness {p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) (hr : 2 ≤ r) {r' : ℕ}
    (hr' : 2 ≤ r') (hw : IsWitness p r ℓ) (hw' : IsWitness p' r' ℓ) : p = p' :=
  (hw.orderOf_two hp hr).symm.trans (hw'.orderOf_two hp' hr')

end IsWitness

/-- The subgroup `H_ℓ = {x : x^p = 1}` of `(ℤ/ℓ)^×` has order `p` when `p ∣ ℓ - 1`. -/
theorem card_ker_pow {ℓ p : ℕ} [Fact ℓ.Prime] (hp : p ∣ ℓ - 1) :
    Nat.card (powMonoidHom p : (ZMod ℓ)ˣ →* (ZMod ℓ)ˣ).ker = p := by
  rw [IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card, ZMod.card_units,
    Nat.gcd_eq_right hp]

/-- For `n ≢ 0 (mod ℓ)`: `n ∈ H_ℓ ↔ n^p ≡ 1`. -/
theorem mem_ker_pow_iff {ℓ p : ℕ} [Fact ℓ.Prime] (u : (ZMod ℓ)ˣ) :
    u ∈ (powMonoidHom p : (ZMod ℓ)ˣ →* (ZMod ℓ)ˣ).ker ↔ (u : ZMod ℓ) ^ p = 1 := by
  rw [MonoidHom.mem_ker, powMonoidHom_apply, ← Units.val_pow_eq_pow_val, Units.val_eq_one]

lemma exists_not_pow_eq_one {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : 1 ≤ p) :
    ∃ n : ℕ, 1 ≤ n ∧ (n : ZMod ℓ) ^ p ≠ 1 := by
  have := Fact.mk hℓ
  refine ⟨ℓ, hℓ.one_lt.le, ?_⟩
  rw [ZMod.natCast_self, zero_pow (by omega)]
  exact zero_ne_one

open Classical in
/-- `n_ℓ`: the least `n ≥ 1` with `n^p ≢ 1 (mod ℓ)`, i.e. the least positive integer outside
`H_ℓ = ker(x ↦ x^p)` (`0` if `ℓ` is not prime or `p = 0`). -/
noncomputable def nEll (p ℓ : ℕ) : ℕ :=
  if h : ∃ n : ℕ, 1 ≤ n ∧ (n : ZMod ℓ) ^ p ≠ 1 then Nat.find h else 0

theorem nEll_spec {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : 1 ≤ p) :
    1 ≤ nEll p ℓ ∧ ((nEll p ℓ : ℕ) : ZMod ℓ) ^ p ≠ 1 ∧
      ∀ n, 1 ≤ n → n < nEll p ℓ → (n : ZMod ℓ) ^ p = 1 := by
  classical
  have h := exists_not_pow_eq_one hℓ hp
  have e : nEll p ℓ = Nat.find h := by simp only [nEll, h, dite_true]
  rw [e]
  refine ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun n hn hlt => ?_⟩
  by_contra hne
  exact Nat.find_min h hlt ⟨hn, hne⟩

/-- `n_ℓ ≥ 2`, and `n_ℓ` is prime. -/
theorem nEll_prime {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : 1 ≤ p) : (nEll p ℓ).Prime := by
  obtain ⟨h1, hne, hmin⟩ := nEll_spec hℓ hp
  have h2 : 2 ≤ nEll p ℓ := by
    by_contra hlt
    have : nEll p ℓ = 1 := by omega
    rw [this, Nat.cast_one, one_pow] at hne; exact hne rfl
  by_contra hnp
  have hlt' : Nat.minFac (nEll p ℓ) < nEll p ℓ := (Nat.not_prime_iff_minFac_lt h2).mp hnp
  have hlt : 2 ≤ Nat.minFac (nEll p ℓ) := (Nat.minFac_prime (by omega)).two_le
  have ha := Nat.minFac_dvd (nEll p ℓ)
  set a := Nat.minFac (nEll p ℓ)
  obtain ⟨b, hb⟩ := ha
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0, mul_zero] at hb; omega
    · exact h0
  have hblt : b < nEll p ℓ := by rw [hb]; nlinarith
  apply hne
  rw [hb]; push_cast
  rw [mul_pow, hmin a (by omega) hlt', hmin b hb1 hblt, one_mul]

/-- **Basic facts (c), upper bound.** `n_ℓ ≤ b_p` for every prime `ℓ`. -/
theorem nEll_le_bp {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : 1 ≤ p) : nEll p ℓ ≤ bp p := by
  obtain ⟨h1, hne, hmin⟩ := nEll_spec hℓ hp
  obtain ⟨b2, hb1, _⟩ := bp_spec hp
  by_contra hlt
  push Not at hlt
  have : ℓ ∣ gcdUpTo p (bp p) := by
    rw [dvd_gcdUpTo_iff]
    intro a ha hab
    rw [pow_sub_one_dvd_iff p (by omega)]
    exact hmin a (by omega) (by omega)
  rw [hb1] at this
  exact hℓ.one_lt.ne' (Nat.dvd_one.mp this)

/-- **Basic facts (c), attainment.** For a prime `p`, some prime `ℓ ≡ 1 (mod p)` has
`n_ℓ = b_p`. Together with `nEll_le_bp`: `b_p = max{n_ℓ : ℓ prime, ℓ ≡ 1 (mod p)}`. -/
theorem exists_nEll_eq_bp {p : ℕ} (hp : p.Prime) :
    ∃ ℓ, ℓ.Prime ∧ p ∣ ℓ - 1 ∧ nEll p ℓ = bp p := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  obtain ⟨b2, hb1, hmin⟩ := bp_spec hp1
  have h3 := three_le_bp hp.two_le
  obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd (hmin (bp p - 1) (by omega) (by omega))
  have hall := dvd_gcdUpTo_iff.mp hdvd
  refine ⟨ℓ, hℓ, dvd_sub_one_of_dvd_two_pow hp hℓ (hall 2 le_rfl (by omega)), ?_⟩
  apply le_antisymm (nEll_le_bp hℓ hp1)
  obtain ⟨n1, hne, _⟩ := nEll_spec hℓ hp1
  by_contra hlt
  push Not at hlt
  apply hne
  rcases Nat.lt_or_ge (nEll p ℓ) 2 with h | h
  · have : nEll p ℓ = 1 := by omega
    rw [this]; simp
  · rw [← pow_sub_one_dvd_iff p (by omega)]
    exact hall _ h (by omega)

end NonWieferich
