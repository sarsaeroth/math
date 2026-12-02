import Sylvester

/-!
# Residues and the parity dichotomy: the consequences (ar:thm:residues)

* `mem_of_prime_powers`: if `T ⊆ ℤ/k` is closed under multiplication and contains `1`, and
  `p^{v_p(N)} mod k ∈ T` for every prime `p ∣ N`, then `N mod k ∈ T`.
* `exists_odd_exp_three_mod_four` (i): `s_m` (`m ≥ 2`) has a prime factor `p ≡ 3 (mod 4)` with
  `v_p(s_m)` odd; for `m ≥ 3` it is `≡ 7 (mod 12)`.
* `exists_exp_mod_nine` (ii): `s_m` (`m ≥ 3`) has a prime factor `p ≡ 4, 7 (mod 9)` with
  `3 ∤ v_p(s_m)`.
* `dichotomy_count` (iii, first statement):
  `#{2 ≤ m ≤ M : ∃ p ∥ s_m} + #{2 ≤ m ≤ M : ∃ p ∣ s_m, v_p odd ≥ 3} ≥ M - 1`.
-/

namespace Sylvester

open Finset

lemma mult_pow_mul {p e M : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M) (hM : M ≠ 0) :
    multiplicity p (p ^ e * M) = e := by
  have := Fact.mk hp
  have hN : p ^ e * M ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hM
  have a : e ≤ multiplicity p (p ^ e * M) :=
    (multiplicity_dvd_iff_le hN).mp (dvd_mul_right _ _)
  have b : ¬ e + 1 ≤ multiplicity p (p ^ e * M) := by
    intro h
    have := (multiplicity_dvd_iff_le hN).mpr h
    rw [pow_succ] at this
    exact hpM (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos e) this)
  omega

lemma mult_other {p r e M : ℕ} (hp : p.Prime) (hr : r.Prime) (hrp : r ≠ p) (hM : M ≠ 0) :
    multiplicity r (p ^ e * M) = multiplicity r M := by
  rw [multiplicity_mul (Nat.prime_iff.mp hr)
    (Nat.finiteMultiplicity_iff.mpr ⟨hr.ne_one,
      Nat.pos_of_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hM)⟩),
    multiplicity_eq_zero_of_not_dvd, zero_add]
  intro h
  exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h))

/-- Residue classes of products: if `T ⊆ ℤ/k` is a multiplicative submonoid and every
`p^{v_p(N)}` lies in `T`, then `N ∈ T`. -/
theorem mem_of_prime_powers {k : ℕ} (T : Submonoid (ZMod k)) :
    ∀ N : ℕ, N ≠ 0 → (∀ p, p.Prime → p ∣ N → ((p : ZMod k) ^ multiplicity p N) ∈ T) →
      (N : ZMod k) ∈ T := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN hall
    rcases Nat.lt_or_ge 1 N with h1 | h1
    · set p := N.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      obtain ⟨e, M, hpM, hNe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN p hp.ne_one
      have hM0 : M ≠ 0 := by rintro rfl; simp at hpM
      have he : 1 ≤ e := by
        by_contra h0
        have : e = 0 := by omega
        rw [this, pow_zero, one_mul] at hNe
        exact hpM (hNe ▸ Nat.minFac_dvd N)
      have hMlt : M < N := by
        rw [hNe]
        have : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        nlinarith [Nat.pos_of_ne_zero hM0]
      have hpe : ((p : ZMod k) ^ e) ∈ T := by
        have := hall p hp (Nat.minFac_dvd N)
        rwa [hNe, mult_pow_mul hp hpM hM0] at this
      have hMT : (M : ZMod k) ∈ T := by
        apply ih M hMlt hM0
        intro r hr hrM
        have hrp : r ≠ p := by rintro rfl; exact hpM hrM
        have := hall r hr (hNe ▸ dvd_mul_of_dvd_right hrM _)
        rwa [hNe, mult_other hp hr hrp hM0] at this
      rw [hNe]; push_cast
      exact T.mul_mem hpe hMT
    · have : N = 1 := by omega
      subst this; simpa using T.one_mem

/-- The submonoid `{1}` of `ℤ/4`, and `{±1}` of `ℤ/9`. -/
def T4 : Submonoid (ZMod 4) where
  carrier := {1}
  mul_mem' := by intro a b ha hb; simp_all
  one_mem' := rfl

def T9 : Submonoid (ZMod 9) where
  carrier := {1, 8}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  one_mem' := by simp

lemma toNat_sylv (m : ℕ) : (((sylv m).toNat : ℕ) : ℤ) = sylv m :=
  Int.toNat_of_nonneg (by have := sylv_pos m; omega)

lemma sylv_mod4 {m : ℕ} (hm : 2 ≤ m) : sylv m % 4 = 3 := by
  have h8 := sylv_mod_eight hm
  unfold Int.ModEq at h8
  split_ifs at h8 <;> norm_num at h8 <;> omega

lemma mult_cast_sylv (p m : ℕ) :
    multiplicity (p : ℤ) (sylv m) = multiplicity p (sylv m).toNat := by
  conv_lhs => rw [← toNat_sylv m]
  rw [Int.natCast_multiplicity]

/-- **ar:thm:residues(i), consequence.** For `m ≥ 2`, `s_m` has a prime factor `p ≡ 3 (mod 4)`
with `v_p(s_m)` odd; for `m ≥ 3` every such `p` is `≡ 7 (mod 12)`. -/
theorem exists_odd_exp_three_mod_four {m : ℕ} (hm : 2 ≤ m) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ (p : ℤ) ∣ sylv m ∧ Odd (multiplicity (p : ℤ) (sylv m)) := by
  set N := (sylv m).toNat
  have hNz : (N : ℤ) = sylv m := toNat_sylv m
  have hN0 : N ≠ 0 := by have := sylv_pos m; omega
  have hN4' : N % 4 = 3 := by have := sylv_mod4 hm; omega
  have hN4 : (N : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, hN4']; rfl
  by_contra hcon
  push Not at hcon
  apply (show (N : ZMod 4) ∉ T4 by
    rw [hN4]; intro h; have : (3 : ZMod 4) = 1 := h; exact absurd this (by decide))
  apply mem_of_prime_powers T4 N hN0
  intro p hp hpN
  have hpz : (p : ℤ) ∣ sylv m := by rw [← hNz]; exact_mod_cast hpN
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : 2 ∣ N := hpN
    omega
  show _ = _
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by have := hp.eq_two_or_odd; omega
  rcases hp4 with h1 | h3
  · have : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, h1]; rfl
    rw [this, one_pow]
  · have heven : Even (multiplicity p N) := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      have := hcon p hp h3 hpz
      rw [mult_cast_sylv] at this
      exact absurd this (Nat.not_even_iff_odd.mpr hodd)
    have : (p : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, h3]; rfl
    obtain ⟨j, hj⟩ := heven
    rw [this, hj, ← two_mul, pow_mul]
    have : (3 : ZMod 4) ^ 2 = 1 := by decide
    rw [this, one_pow]; try rfl

theorem mod12_of_three_mod_four {m p : ℕ} (hm : 3 ≤ m) (hp : p.Prime) (h3 : p % 4 = 3)
    (hpz : (p : ℤ) ∣ sylv m) : p % 12 = 7 := by
  have := six_dvd_pred (n := m - 1) hp (by omega) (by rw [show m - 1 + 1 = m by omega]; exact hpz)
  have := hp.two_le
  omega

lemma cube_mod_nine (u : ZMod 9) (hu : u ≠ 0 ∧ u ≠ 3 ∧ u ≠ 6) : u ^ 3 = 1 ∨ u ^ 3 = 8 := by
  revert u; decide

/-- **ar:thm:residues(ii), consequence.** For `m ≥ 3`, `s_m` has a prime factor `p ≡ 4` or
`7 (mod 9)` with `3 ∤ v_p(s_m)`. -/
theorem exists_exp_mod_nine {m : ℕ} (hm : 3 ≤ m) :
    ∃ p : ℕ, p.Prime ∧ (p % 9 = 4 ∨ p % 9 = 7) ∧ (p : ℤ) ∣ sylv m ∧
      ¬ 3 ∣ multiplicity (p : ℤ) (sylv m) := by
  set N := (sylv m).toNat
  have hNz : (N : ℤ) = sylv m := toNat_sylv m
  have hN0 : N ≠ 0 := by have := sylv_pos m; omega
  have hN9' : N % 9 = 7 := by have := sylv_mod_nine hm; unfold Int.ModEq at this; omega
  have hN9 : (N : ZMod 9) = 7 := by rw [← ZMod.natCast_mod, hN9']; rfl
  by_contra hcon
  push Not at hcon
  apply (show (N : ZMod 9) ∉ T9 by
    rw [hN9]; intro h; rcases h with h | h <;> exact absurd h (by decide))
  apply mem_of_prime_powers T9 N hN0
  intro p hp hpN
  have hpz : (p : ℤ) ∣ sylv m := by rw [← hNz]; exact_mod_cast hpN
  have hp1 : p % 3 = 1 := by
    have := six_dvd_pred (n := m - 1) hp (by omega)
      (by rw [show m - 1 + 1 = m by omega]; exact hpz)
    have := hp.two_le; omega
  have hu : (p : ZMod 9) ≠ 0 ∧ (p : ZMod 9) ≠ 3 ∧ (p : ZMod 9) ≠ 6 := by
    rw [← ZMod.natCast_mod]
    have : p % 9 = 1 ∨ p % 9 = 4 ∨ p % 9 = 7 := by omega
    rcases this with h | h | h <;> rw [h] <;> decide
  by_cases h3 : 3 ∣ multiplicity p N
  · obtain ⟨j, hj⟩ := h3
    rw [hj, pow_mul]
    exact T9.pow_mem (cube_mod_nine _ hu) j
  · have h9 : p % 9 = 1 ∨ p % 9 = 8 := by
      have : p % 9 = 1 ∨ p % 9 = 4 ∨ p % 9 = 7 := by omega
      rcases this with h | h | h
      · exact Or.inl h
      · have := hcon p hp (Or.inl h) hpz
        rw [mult_cast_sylv] at this; exact absurd this h3
      · have := hcon p hp (Or.inr h) hpz
        rw [mult_cast_sylv] at this; exact absurd this h3
    have : (p : ZMod 9) ∈ T9 := by
      rw [← ZMod.natCast_mod]
      rcases h9 with h | h <;> rw [h]
      · exact Or.inl (by decide)
      · exact Or.inr (by decide)
    exact T9.pow_mem this _

/-- **ar:thm:residues(iii), first statement.** For `M ≥ 2`, every `2 ≤ m ≤ M` has a prime `p` with
`p ∥ s_m` or with `v_p(s_m)` odd and `≥ 3`; hence the two counts add up to at least `M - 1`. -/
theorem dichotomy_count (M : ℕ) [DecidablePred (fun m : ℕ => ∃ p : ℕ, p.Prime ∧
      (p : ℤ) ∣ sylv m ∧ multiplicity (p : ℤ) (sylv m) = 1)]
    [DecidablePred (fun m : ℕ => ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ sylv m ∧
      Odd (multiplicity (p : ℤ) (sylv m)) ∧ 3 ≤ multiplicity (p : ℤ) (sylv m))] :
    M - 1 ≤ ((Icc 2 M).filter (fun m => ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ sylv m ∧
        multiplicity (p : ℤ) (sylv m) = 1)).card +
      ((Icc 2 M).filter (fun m => ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ sylv m ∧
        Odd (multiplicity (p : ℤ) (sylv m)) ∧ 3 ≤ multiplicity (p : ℤ) (sylv m))).card := by
  have hcover : Icc 2 M ⊆ (Icc 2 M).filter (fun m => ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ sylv m ∧
        multiplicity (p : ℤ) (sylv m) = 1) ∪
      (Icc 2 M).filter (fun m => ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ sylv m ∧
        Odd (multiplicity (p : ℤ) (sylv m)) ∧ 3 ≤ multiplicity (p : ℤ) (sylv m)) := by
    intro m hm
    have hm2 := (Finset.mem_Icc.mp hm).1
    obtain ⟨p, hp, _, hpz, hodd⟩ := exists_odd_exp_three_mod_four hm2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    obtain ⟨j, hj⟩ := hodd
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · left; exact ⟨hm, p, hp, hpz, by omega⟩
    · right; exact ⟨hm, p, hp, hpz, ⟨j, hj⟩, by omega⟩
  have := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  simp only [Nat.card_Icc] at this
  omega

end Sylvester
