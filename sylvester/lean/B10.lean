import FactK
import Prop5

/-!
# Round 77, Proposition B10: the finite-sum (counting) core

For a prime `ℓ ≥ 5`, `d_ℓ = |⟨2,3⟩ mod ℓ|` (`dEll`) and
`w_ℓ = min(v_ℓ(2^{d_ℓ} - 1), v_ℓ(3^{d_ℓ} - 1))` (`wEll`). Put
`M(y) = Σ_{ℓ ≥ 5, d_ℓ ≤ y} w_ℓ log ℓ` and `θ′(y) = Σ_{5 ≤ ℓ ≤ y+1} log ℓ`.

* `mem_M_support`: every prime `ℓ ≥ 5` with `d_ℓ ≤ y` satisfies `ℓ ≤ 2^y`, so the finite sum `M y`
  below is the full sum of the paper.
* `wEll_pos` (`w_ℓ ≥ 1`) and `two_le_wEll_iff` (**Lemma B2(d)**: `w_ℓ ≥ 2 ↔ ℓ` is doubly
  Wieferich; proved with Lemma F).
* `B10_sum_le_M`: `Σ_{5 ≤ ℓ ≤ y+1} w_ℓ log ℓ ≤ M(y)`.
* `B10_two_theta`: if `w_ℓ ≥ 2` for every such `ℓ`, then `M(y) ≥ 2 θ′(y)`.
* `B10b`: `Σ_{5 ≤ ℓ ≤ y+1, ℓ not DW} log ℓ ≥ 2 θ′(y) - M(y)` (**Prop B10(b)**, with `θ′(y)` in place
  of `θ(y+1) - log 6`).

Out of scope: the asymptotic consequences (the prime number theorem / Mertens steps in B10(a)–(c),
the (M-crit) and T-criterion deductions), which are stated in the paper only.
-/

namespace NonWieferich

open Finset

/-- `w_ℓ = min(v_ℓ(2^{d_ℓ} - 1), v_ℓ(3^{d_ℓ} - 1))`. -/
noncomputable def wEll (ℓ : ℕ) : ℕ :=
  min (multiplicity ℓ (2 ^ dEll ℓ - 1)) (multiplicity ℓ (3 ^ dEll ℓ - 1))

lemma dEll_pos (ℓ : ℕ) : 0 < dEll ℓ := Nat.card_pos

lemma dEll_le {ℓ : ℕ} (hℓ : ℓ.Prime) : dEll ℓ ≤ ℓ - 1 := by
  have := Fact.mk hℓ
  have h := Subgroup.card_subgroup_dvd_card (H23 ℓ)
  rw [card_units_zmod] at h
  exact Nat.le_of_dvd (by have := hℓ.two_le; omega) h

lemma pow_dEll_eq_one {ℓ : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (a : ℕ) (ha : a = 2 ∨ a = 3) :
    ((a : ZMod ℓ)) ^ dEll ℓ = 1 := by
  have := Fact.mk hℓ
  have ha0 : (a : ZMod ℓ) ≠ 0 := by
    rcases ha with rfl | rfl
    · simpa using two_ne_zero' h5
    · simpa using three_ne_zero' h5
  set u := Units.mk0 (a : ZMod ℓ) ha0
  have hu : u ∈ H23 ℓ := by
    apply Subgroup.subset_closure
    rcases ha with rfl | rfl
    · left; simp [u]
    · right; simp [u]
  have : u ^ dEll ℓ = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (Subgroup.orderOf_dvd_natCard _ hu)
  have := congrArg Units.val this
  simpa [u] using this

lemma pow_dEll_sub_one_pos (ℓ a : ℕ) (ha : 2 ≤ a) : 0 < a ^ dEll ℓ - 1 := by
  have := Nat.one_lt_pow (dEll_pos ℓ).ne' (by omega : 1 < a)
  omega

lemma dvd_pow_dEll_sub_one {ℓ : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (a : ℕ) (ha : a = 2 ∨ a = 3) :
    ℓ ∣ a ^ dEll ℓ - 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  have h1 : 1 ≤ a ^ dEll ℓ := Nat.one_le_pow _ _ (by rcases ha with rfl | rfl <;> norm_num)
  push_cast [Nat.cast_sub h1]
  rw [pow_dEll_eq_one hℓ h5 a ha, sub_self]

/-- `w_ℓ ≥ 1`. -/
lemma wEll_pos {ℓ : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) : 1 ≤ wEll ℓ := by
  have := Fact.mk hℓ
  have key : ∀ a, (a = 2 ∨ a = 3) → 1 ≤ multiplicity ℓ (a ^ dEll ℓ - 1) := by
    intro a ha
    have hne : a ^ dEll ℓ - 1 ≠ 0 :=
      (pow_dEll_sub_one_pos ℓ a (by rcases ha with rfl | rfl <;> norm_num)).ne'
    exact (multiplicity_dvd_iff_le hne).mp (by simpa using dvd_pow_dEll_sub_one hℓ h5 a ha)
  exact le_min (key 2 (Or.inl rfl)) (key 3 (Or.inr rfl))

/-- Every prime `ℓ ≥ 5` with `d_ℓ ≤ y` satisfies `ℓ ≤ 2^y`. -/
lemma le_two_pow_of_dEll_le {ℓ y : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (hd : dEll ℓ ≤ y) : ℓ ≤ 2 ^ y := by
  have h1 := Nat.le_of_dvd (pow_dEll_sub_one_pos ℓ 2 le_rfl) (dvd_pow_dEll_sub_one hℓ h5 2 (Or.inl rfl))
  have h2 : 2 ^ dEll ℓ ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) hd
  omega

/-- The finite index set of `M(y)`. -/
noncomputable def Msupport (y : ℕ) : Finset ℕ :=
  (range (2 ^ y + 1)).filter (fun ℓ => ℓ.Prime ∧ 5 ≤ ℓ ∧ dEll ℓ ≤ y)

/-- `M(y) = Σ_{ℓ ≥ 5 prime, d_ℓ ≤ y} w_ℓ log ℓ`. -/
noncomputable def M (y : ℕ) : ℝ := ∑ ℓ ∈ Msupport y, (wEll ℓ : ℝ) * Real.log ℓ

/-- `Msupport y` is exactly the set of primes `ℓ ≥ 5` with `d_ℓ ≤ y`. -/
theorem mem_M_support (y ℓ : ℕ) : ℓ ∈ Msupport y ↔ ℓ.Prime ∧ 5 ≤ ℓ ∧ dEll ℓ ≤ y := by
  simp only [Msupport, mem_filter, mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨by have := le_two_pow_of_dEll_le h.1 h.2.1 h.2.2; omega, h⟩

/-- The primes `5 ≤ ℓ ≤ y + 1`. -/
def Lset (y : ℕ) : Finset ℕ := (range (y + 2)).filter (fun ℓ => ℓ.Prime ∧ 5 ≤ ℓ)

/-- `θ′(y) = Σ_{5 ≤ ℓ ≤ y+1} log ℓ`. -/
noncomputable def thetaPrime (y : ℕ) : ℝ := ∑ ℓ ∈ Lset y, Real.log ℓ

lemma Lset_subset (y : ℕ) : Lset y ⊆ Msupport y := by
  intro ℓ hℓ
  simp only [Lset, mem_filter, mem_range] at hℓ
  rw [mem_M_support]
  exact ⟨hℓ.2.1, hℓ.2.2, by have := dEll_le hℓ.2.1; omega⟩

/-- **B10, finite form (i).** `Σ_{5 ≤ ℓ ≤ y+1} w_ℓ log ℓ ≤ M(y)`. -/
theorem B10_sum_le_M (y : ℕ) : ∑ ℓ ∈ Lset y, (wEll ℓ : ℝ) * Real.log ℓ ≤ M y := by
  apply sum_le_sum_of_subset_of_nonneg (Lset_subset y)
  intro ℓ _ _
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg ℓ)

/-- **B10, finite form (ii).** If `w_ℓ ≥ 2` for every prime `5 ≤ ℓ ≤ y+1`, then `M(y) ≥ 2 θ′(y)`. -/
theorem B10_two_theta (y : ℕ) (h : ∀ ℓ ∈ Lset y, 2 ≤ wEll ℓ) : 2 * thetaPrime y ≤ M y := by
  refine le_trans ?_ (B10_sum_le_M y)
  rw [thetaPrime, mul_sum]
  apply sum_le_sum
  intro ℓ hℓ
  have : (2 : ℝ) ≤ wEll ℓ := by exact_mod_cast h ℓ hℓ
  exact mul_le_mul_of_nonneg_right this (Real.log_natCast_nonneg ℓ)

/-- **B10(b), finite form with `w_ℓ = 1`.** `Σ_{5 ≤ ℓ ≤ y+1, w_ℓ < 2} log ℓ ≥ 2 θ′(y) - M(y)`. -/
theorem B10b_w (y : ℕ) :
    2 * thetaPrime y - M y ≤ ∑ ℓ ∈ (Lset y).filter (fun ℓ => wEll ℓ < 2), Real.log ℓ := by
  have hM := B10_sum_le_M y
  rw [sum_filter]
  have key : ∀ ℓ ∈ Lset y,
      2 * Real.log ℓ - (if wEll ℓ < 2 then Real.log ℓ else 0) ≤ (wEll ℓ : ℝ) * Real.log ℓ := by
    intro ℓ hℓ
    simp only [Lset, mem_filter] at hℓ
    have hw := wEll_pos hℓ.2.1 hℓ.2.2
    have hlog := Real.log_natCast_nonneg ℓ
    split_ifs with h
    · have : (1 : ℝ) ≤ wEll ℓ := by exact_mod_cast hw
      nlinarith
    · have : (2 : ℝ) ≤ wEll ℓ := by exact_mod_cast (not_lt.mp h)
      nlinarith
  have := sum_le_sum key
  rw [sum_sub_distrib, ← mul_sum] at this
  rw [thetaPrime]
  linarith

/-- `ℓ² ∣ a^d - 1 ↔ ℓ ∣ q_ℓ(a)` when `ℓ ∣ a^d - 1` and `0 < d < ℓ` (via Lemma F). -/
lemma sq_dvd_iff_dvd_fermatQuotient {ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : Odd ℓ) (a : ℤ)
    (ha : ¬ (ℓ : ℤ) ∣ a) (d : ℕ) (hd0 : 0 < d) (hdℓ : d < ℓ) (h : (ℓ : ℤ) ∣ a ^ d - 1) :
    (ℓ : ℤ) ^ 2 ∣ a ^ d - 1 ↔ (ℓ : ℤ) ∣ fermatQuotient ℓ a := by
  have hpz : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hp0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hc := lemmaF_core hℓ hodd a d 1 le_rfl (by simpa using h)
  have he := pow_eq_one_add_fermatQuotient hℓ ha
  rw [he] at hc
  set q := fermatQuotient ℓ a
  have hd : ¬ (ℓ : ℤ) ∣ (d : ℤ) := by
    intro h'
    have : ℓ ∣ d := by exact_mod_cast h'
    have := Nat.le_of_dvd hd0 this; omega
  have hiff : (ℓ : ℤ) ^ 2 ∣ ℓ * (d * q) ↔ (ℓ : ℤ) ∣ q := by
    rw [pow_two, mul_dvd_mul_iff_left hp0]
    exact ⟨fun h' => (hpz.dvd_or_dvd h').resolve_left hd, fun h' => dvd_mul_of_dvd_right h' _⟩
  rw [← hiff]
  have e : a ^ d - 1 + (d : ℤ) * (1 + ℓ * q - 1) = (a ^ d - 1) + ℓ * (d * q) := by ring
  rw [e] at hc
  constructor
  · intro h'
    have := dvd_sub hc h'
    simpa using this
  · intro h'
    have := dvd_sub hc h'
    simpa using this

/-- **Lemma B2(d) (round 77).** For a prime `ℓ ≥ 5`: `w_ℓ ≥ 2 ↔ ℓ` is doubly Wieferich. -/
theorem two_le_wEll_iff {ℓ : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) :
    2 ≤ wEll ℓ ↔ DoublyWieferich ℓ := by
  have := Fact.mk hℓ
  have hodd : Odd ℓ := hℓ.odd_of_ne_two (by omega)
  have key : ∀ a : ℕ, (a = 2 ∨ a = 3) →
      (2 ≤ multiplicity ℓ (a ^ dEll ℓ - 1) ↔ (ℓ : ℤ) ∣ fermatQuotient ℓ a) := by
    intro a ha
    have ha2 : 2 ≤ a := by rcases ha with rfl | rfl <;> norm_num
    have hne : a ^ dEll ℓ - 1 ≠ 0 := (pow_dEll_sub_one_pos ℓ a ha2).ne'
    have h1 : 1 ≤ a ^ dEll ℓ := by have := pow_dEll_sub_one_pos ℓ a ha2; omega
    have hcast : ((a ^ dEll ℓ - 1 : ℕ) : ℤ) = (a : ℤ) ^ dEll ℓ - 1 := by
      push_cast [Nat.cast_sub h1]; ring
    have hna : ¬ (ℓ : ℤ) ∣ (a : ℤ) := by
      have := not_dvd_of_prime hℓ h5 (k := a) (by omega) (by rcases ha with rfl | rfl <;> norm_num)
      exact this
    have hdiv : (ℓ : ℤ) ∣ (a : ℤ) ^ dEll ℓ - 1 := by
      rw [← hcast]; exact_mod_cast dvd_pow_dEll_sub_one hℓ h5 a ha
    rw [← multiplicity_dvd_iff_le hne, ← Int.natCast_dvd_natCast, Nat.cast_pow, hcast]
    exact sq_dvd_iff_dvd_fermatQuotient hℓ hodd a hna (dEll ℓ) (dEll_pos ℓ)
      (by have := dEll_le hℓ; omega) hdiv
  rw [wEll, le_min_iff, key 2 (Or.inl rfl), key 3 (Or.inr rfl), DoublyWieferich]
  norm_num

open scoped Classical in
/-- **Proposition B10(b) (round 77), finite form.**
`Σ_{5 ≤ ℓ ≤ y+1, ℓ not doubly Wieferich} log ℓ ≥ 2 θ′(y) - M(y)`. -/
theorem B10b (y : ℕ) :
    2 * thetaPrime y - M y ≤
      ∑ ℓ ∈ (Lset y).filter (fun ℓ => ¬ DoublyWieferich ℓ), Real.log ℓ := by
  classical
  have h := B10b_w y
  have hfil : (Lset y).filter (fun ℓ => wEll ℓ < 2)
      = (Lset y).filter (fun ℓ => ¬ DoublyWieferich ℓ) := by
    apply filter_congr
    intro ℓ hℓ
    simp only [Lset, mem_filter] at hℓ
    rw [← two_le_wEll_iff hℓ.2.1 hℓ.2.2, not_le]
  rw [hfil] at h
  exact h

end NonWieferich
