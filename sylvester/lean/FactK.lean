import Mathlib

/-!
# Round 78: Fact K, the `I = 2` case of Proposition 2, and Lemma 4(a)

For a prime `ℓ`, `d_ℓ = |⟨2, 3⟩ ⊆ (ℤ/ℓ)^×|` and `i_ℓ = (ℓ - 1)/d_ℓ`.

* `factK_general`: in a finite cyclic group `G` and a subset `s`, `k ∣ |G| / |⟨s⟩|` iff `k ∣ |G|` and
  every element of `s` is a `k`-th power.
* `factK` (**Fact K**): `k ∣ i_ℓ ↔ k ∣ ℓ - 1 ∧ 2 and 3 are k-th powers mod ℓ`
  (the elementary half of "`k ∣ i_ℓ` iff `ℓ` splits completely in `ℚ(ζ_k, 2^{1/k}, 3^{1/k})`").
* `two_dvd_iEll` (**Prop 2, `I = 2`**): `ℓ ≡ ±1 (mod 24)` ⇒ `2, 3` are squares mod `ℓ` ⇒ `2 ∣ i_ℓ`.
* `lemma4a` (**Lemma 4(a)**): for `ℓ ∤ jk`, `ℓ ∣ Φ_j(2) ∧ ℓ ∣ Φ_k(3) ↔ (ord_ℓ 2, ord_ℓ 3) = (j, k)`.
-/

namespace NonWieferich

open Subgroup Polynomial

section General

variable {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]

/-- In a finite cyclic group of order `N` with `k ∣ N`, the `k`-th powers are exactly the
solutions of `x^(N/k) = 1`. -/
lemma range_pow_eq_ker (k : ℕ) (hk : k ∣ Nat.card G) :
    (powMonoidHom k : G →* G).range = (powMonoidHom (Nat.card G / k) : G →* G).ker := by
  have hle : (powMonoidHom k : G →* G).range ≤ (powMonoidHom (Nat.card G / k) : G →* G).ker := by
    rintro _ ⟨y, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, powMonoidHom_apply, ← pow_mul,
      Nat.mul_div_cancel' hk, pow_card_eq_one']
  apply Subgroup.eq_of_le_of_card_ge hle
  rw [IsCyclic.card_powMonoidHom_ker, IsCyclic.card_powMonoidHom_range, Nat.gcd_eq_right hk,
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd hk)]

/-- **Fact K, group-theoretic form.** -/
theorem factK_general (s : Set G) (k : ℕ) :
    k ∣ Nat.card G / Nat.card (closure s) ↔ k ∣ Nat.card G ∧ ∀ x ∈ s, ∃ y : G, y ^ k = x := by
  set H := closure s
  have hmul := H.card_mul_index
  have hd : 0 < Nat.card H := Nat.card_pos
  have hidx : Nat.card G / Nat.card H = H.index := by
    rw [← hmul, Nat.mul_div_cancel_left _ hd]
  rw [hidx]
  constructor
  · intro hk
    have hkN : k ∣ Nat.card G := hk.trans ⟨Nat.card H, by rw [← hmul, mul_comm]⟩
    refine ⟨hkN, fun x hx => ?_⟩
    have hmem : x ∈ (powMonoidHom (Nat.card G / k) : G →* G).ker := by
      obtain ⟨m, hm⟩ := hk
      have hNk : Nat.card G / k = Nat.card H * m := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp at hm; exact absurd hm (Subgroup.index_ne_zero_of_finite)
        rw [← hmul, hm, show Nat.card H * (k * m) = k * (Nat.card H * m) by ring,
          Nat.mul_div_cancel_left _ hk0]
      rw [MonoidHom.mem_ker, powMonoidHom_apply, hNk, pow_mul]
      have : x ^ Nat.card H = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (Subgroup.orderOf_dvd_natCard H (subset_closure hx))
      rw [this, one_pow]
    rw [← range_pow_eq_ker k hkN] at hmem
    obtain ⟨y, hy⟩ := hmem
    exact ⟨y, hy⟩
  · rintro ⟨hkN, hs⟩
    have hle : H ≤ (powMonoidHom k : G →* G).range := by
      rw [closure_le]
      intro x hx
      obtain ⟨y, hy⟩ := hs x hx
      exact ⟨y, hy⟩
    have hdvd := Subgroup.card_dvd_of_le hle
    rw [IsCyclic.card_powMonoidHom_range, Nat.gcd_eq_right hkN] at hdvd
    obtain ⟨m, hm⟩ := hdvd
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp at hkN; have := Nat.card_pos (α := G); omega
    have hN : Nat.card G = Nat.card H * m * k := by
      rw [← hm, Nat.div_mul_cancel hkN]
    refine ⟨m, ?_⟩
    rw [← hmul, mul_assoc] at hN
    have := Nat.eq_of_mul_eq_mul_left hd hN
    rw [this, mul_comm]

end General

/-- The subgroup `⟨2, 3⟩` of `(ℤ/ℓ)^×`. -/
def H23 (ℓ : ℕ) : Subgroup (ZMod ℓ)ˣ :=
  closure {x : (ZMod ℓ)ˣ | (x : ZMod ℓ) = 2 ∨ (x : ZMod ℓ) = 3}

/-- `d_ℓ = |⟨2, 3⟩ mod ℓ|`. -/
noncomputable def dEll (ℓ : ℕ) : ℕ := Nat.card (H23 ℓ)

/-- `i_ℓ = (ℓ - 1)/d_ℓ`, the index of `⟨2, 3⟩` in `(ℤ/ℓ)^×`. -/
noncomputable def iEll (ℓ : ℕ) : ℕ := (ℓ - 1) / dEll ℓ

lemma natCast_ne_zero_of_lt {ℓ k : ℕ} (hk0 : 0 < k) (hk : k < ℓ) : (k : ZMod ℓ) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h; have := Nat.le_of_dvd hk0 h; omega

lemma two_ne_zero' {ℓ : ℕ} (h5 : 5 ≤ ℓ) : (2 : ZMod ℓ) ≠ 0 := by
  have := natCast_ne_zero_of_lt (ℓ := ℓ) (k := 2) (by norm_num) (by omega)
  simpa using this

lemma three_ne_zero' {ℓ : ℕ} (h5 : 5 ≤ ℓ) : (3 : ZMod ℓ) ≠ 0 := by
  have := natCast_ne_zero_of_lt (ℓ := ℓ) (k := 3) (by norm_num) (by omega)
  simpa using this

lemma card_units_zmod (ℓ : ℕ) [Fact ℓ.Prime] : Nat.card (ZMod ℓ)ˣ = ℓ - 1 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units]

/-- A non-zero `a : ZMod ℓ` is a `k`-th power in `ZMod ℓ` iff it is one in the unit group. -/
lemma unit_pow_iff {ℓ : ℕ} [Fact ℓ.Prime] (k : ℕ) (hk : 1 ≤ k) (x : (ZMod ℓ)ˣ) :
    (∃ y : (ZMod ℓ)ˣ, y ^ k = x) ↔ ∃ z : ZMod ℓ, z ^ k = x := by
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨y, by simp⟩
  · rintro ⟨z, hz⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hz
      exact x.ne_zero hz.symm
    exact ⟨Units.mk0 z hz0, Units.ext (by simp [hz])⟩

/-- **Fact K (round 78).** For a prime `ℓ ≥ 5` and `k ≥ 1`:
`k ∣ i_ℓ ↔ k ∣ ℓ - 1 ∧ 2 is a k-th power mod ℓ ∧ 3 is a k-th power mod ℓ`. -/
theorem factK {ℓ : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (k : ℕ) (hk : 1 ≤ k) :
    k ∣ iEll ℓ ↔ k ∣ ℓ - 1 ∧ (∃ x : ZMod ℓ, x ^ k = 2) ∧ (∃ x : ZMod ℓ, x ^ k = 3) := by
  have := Fact.mk hℓ
  rw [iEll, dEll, H23, ← card_units_zmod ℓ, factK_general]
  apply and_congr Iff.rfl
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy⟩ := h (Units.mk0 2 (two_ne_zero' h5)) (Or.inl rfl)
      exact ⟨y, by rw [← Units.val_pow_eq_pow_val, hy]; rfl⟩
    · obtain ⟨y, hy⟩ := h (Units.mk0 3 (three_ne_zero' h5)) (Or.inr rfl)
      exact ⟨y, by rw [← Units.val_pow_eq_pow_val, hy]; rfl⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ x hx
    rw [unit_pow_iff k hk]
    rcases hx with hx | hx
    · exact ⟨a, by rw [ha, hx]⟩
    · exact ⟨b, by rw [hb, hx]⟩

/-- `ℓ ≡ ±1 (mod 24)` ⇒ `2` is a square mod `ℓ`. -/
lemma isSquare_two_of_mod24 {ℓ : ℕ} [Fact ℓ.Prime] (h : ℓ % 24 = 1 ∨ ℓ % 24 = 23) :
    IsSquare (2 : ZMod ℓ) := by
  have hne : ℓ ≠ 2 := by rintro rfl; omega
  exact (ZMod.exists_sq_eq_two_iff hne).mpr (by omega)

lemma two_ne_sq_zmod3 : ∀ r : ZMod 3, (2 : ZMod 3) ≠ r * r := by decide

/-- `ℓ ≡ ±1 (mod 24)` ⇒ `3` is a square mod `ℓ` (quadratic reciprocity). -/
lemma isSquare_three_of_mod24 {ℓ : ℕ} [Fact ℓ.Prime] (h : ℓ % 24 = 1 ∨ ℓ % 24 = 23) :
    IsSquare (3 : ZMod ℓ) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : ((3 : ℕ) : ZMod ℓ) = 3 := by norm_num
  rw [← h3]
  rcases h with h | h
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega) (by norm_num)]
    have : (ℓ : ZMod 3) = ((ℓ % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod ℓ 3).symm
    rw [this, show ℓ % 3 = 1 by omega]
    simp
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (by omega) (by norm_num)
      (by rintro rfl; omega)]
    have : (ℓ : ZMod 3) = ((ℓ % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod ℓ 3).symm
    rw [this, show ℓ % 3 = 2 by omega]
    simp only [Nat.cast_ofNat]
    exact fun ⟨r, hr⟩ => two_ne_sq_zmod3 r hr

/-- **Proposition 2, the elementary case `I = 2` (round 78).** If `ℓ` is a prime with
`ℓ ≡ ±1 (mod 24)`, then `2` and `3` are quadratic residues mod `ℓ`, and `2 ∣ i_ℓ`. -/
theorem two_dvd_iEll {ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℓ % 24 = 1 ∨ ℓ % 24 = 23) :
    IsSquare (2 : ZMod ℓ) ∧ IsSquare (3 : ZMod ℓ) ∧ 2 ∣ iEll ℓ := by
  have := Fact.mk hℓ
  have h5 : 5 ≤ ℓ := by
    rcases h with h | h
    · have : ℓ ≠ 1 := hℓ.ne_one
      omega
    · omega
  have h2 := isSquare_two_of_mod24 h
  have h3 := isSquare_three_of_mod24 h
  refine ⟨h2, h3, (factK hℓ h5 2 (by norm_num)).mpr ⟨by omega, ?_, ?_⟩⟩
  · obtain ⟨r, hr⟩ := h2; exact ⟨r, by rw [hr]; ring⟩
  · obtain ⟨r, hr⟩ := h3; exact ⟨r, by rw [hr]; ring⟩

/-- For `ℓ ∤ j`: `ℓ ∣ Φ_j(a) ↔ ord_ℓ(a) = j`. -/
theorem dvd_cyclotomic_iff_orderOf {ℓ : ℕ} (hℓ : ℓ.Prime) (j : ℕ) (hj : ¬ ℓ ∣ j) (a : ℤ) :
    (ℓ : ℤ) ∣ (cyclotomic j ℤ).eval a ↔ orderOf (a : ZMod ℓ) = j := by
  have := Fact.mk hℓ
  have : NeZero (j : ZMod ℓ) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
  have key : (((cyclotomic j ℤ).eval a : ℤ) : ZMod ℓ) = (cyclotomic j (ZMod ℓ)).eval (a : ZMod ℓ) := by
    rw [← map_cyclotomic j (Int.castRingHom (ZMod ℓ)), eval_intCast_map]; rfl
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, key, ← IsRoot.def, isRoot_cyclotomic_iff,
    IsPrimitiveRoot.iff_orderOf]

/-- **Lemma 4(a) (round 78).** For a prime `ℓ ∤ jk`:
`ℓ ∣ Φ_j(2) ∧ ℓ ∣ Φ_k(3) ↔ (ord_ℓ 2, ord_ℓ 3) = (j, k)`. -/
theorem lemma4a {ℓ : ℕ} (hℓ : ℓ.Prime) (j k : ℕ) (hjk : ¬ ℓ ∣ j * k) :
    ((ℓ : ℤ) ∣ (cyclotomic j ℤ).eval 2 ∧ (ℓ : ℤ) ∣ (cyclotomic k ℤ).eval 3) ↔
      (orderOf (2 : ZMod ℓ), orderOf (3 : ZMod ℓ)) = (j, k) := by
  have hj : ¬ ℓ ∣ j := fun h => hjk (h.mul_right k)
  have hk : ¬ ℓ ∣ k := fun h => hjk (h.mul_left j)
  have h2 := dvd_cyclotomic_iff_orderOf hℓ j hj 2
  have h3 := dvd_cyclotomic_iff_orderOf hℓ k hk 3
  push_cast at h2 h3
  rw [h2, h3, Prod.mk.injEq]

end NonWieferich
