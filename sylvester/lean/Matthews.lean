import Minkowski
import B10

/-!
# Matthews' bound (tb:lem:matthews), in the form `M(y) ≤ (log 6/2) s(s+1)(2s+1)`

`M(y) = Σ_{ℓ ≥ 5, d_ℓ ≤ y} w_ℓ log ℓ` (B10.lean), `s = ⌊√y⌋`, and the half-box
`H = {(a, b) : 1 ≤ a ≤ s, |b| ≤ s} ∪ {(0, b) : 1 ≤ b ≤ s}`.

* `tower`: for a prime `ℓ ≥ 5`, `ℓ ∣ u_e - v_e` implies `ℓ^{w_ℓ} ∣ u_e - v_e` (via lifting the
  exponent; this is the part of tb:lem:tower that the bound uses).
* `exists_mem_Hbox`: if `d_ℓ ≤ y`, some `e ∈ H` has `ℓ ∣ u_e - v_e` (pigeonhole).
* `sum_Hbox`: `Σ_{e ∈ H} (|e₁| log 2 + |e₂| log 3) = (log 6/2) s(s+1)(2s+1)`.
* `matthews`: `M(y) ≤ (log 6/2) s(s+1)(2s+1)`; `matthews_pow`: `M(y) ≤ 3 log 6 · y^{3/2}`.
-/

namespace NonWieferich

open Finset

lemma natCast_pow_sub_one' (a D : ℕ) (ha : 1 ≤ a) : ((a ^ D - 1 : ℕ) : ℤ) = (a : ℤ) ^ D - 1 := by
  push_cast [Nat.one_le_pow D a ha]; ring

/-- `ℓ^{w_ℓ} ∣ a^{d_ℓ} - 1` for `a = 2, 3`. -/
lemma pow_wEll_dvd {ℓ : ℕ} (hℓ : ℓ.Prime) (a : ℕ) (ha : a = 2 ∨ a = 3) :
    (ℓ : ℤ) ^ wEll ℓ ∣ (a : ℤ) ^ dEll ℓ - 1 := by
  have h1 : ℓ ^ wEll ℓ ∣ a ^ dEll ℓ - 1 := by
    refine (pow_dvd_pow ℓ ?_).trans (pow_multiplicity_dvd ℓ (a ^ dEll ℓ - 1))
    rcases ha with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  rw [← natCast_pow_sub_one' a _ (by rcases ha with rfl | rfl <;> norm_num)]
  exact_mod_cast h1

lemma not_dvd_uE {ℓ : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (a b : ℤ) : ¬ (ℓ : ℤ) ∣ uE a b := by
  have hpz := Nat.prime_iff_prime_int.mp hℓ
  intro h
  rcases hpz.dvd_or_dvd h with h' | h'
  · have : (ℓ : ℤ) ∣ 2 := hpz.dvd_of_dvd_pow h'
    have := Int.le_of_dvd (by norm_num) this; omega
  · have : (ℓ : ℤ) ∣ 3 := hpz.dvd_of_dvd_pow h'
    have := Int.le_of_dvd (by norm_num) this; omega

/-- **The tower step.** For a prime `ℓ ≥ 5`: `ℓ ∣ u_e - v_e ⇒ ℓ^{w_ℓ} ∣ u_e - v_e`. -/
theorem tower {ℓ : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (a b : ℤ)
    (h : (ℓ : ℤ) ∣ uE a b - vE a b) : (ℓ : ℤ) ^ wEll ℓ ∣ uE a b - vE a b := by
  set D := dEll ℓ
  set w := wEll ℓ
  have m2 : (2 : ℤ) ^ D ≡ 1 [ZMOD (ℓ : ℤ) ^ w] :=
    (Int.modEq_iff_dvd.mpr (by exact_mod_cast pow_wEll_dvd hℓ 2 (Or.inl rfl))).symm
  have m3 : (3 : ℤ) ^ D ≡ 1 [ZMOD (ℓ : ℤ) ^ w] :=
    (Int.modEq_iff_dvd.mpr (by exact_mod_cast pow_wEll_dvd hℓ 3 (Or.inr rfl))).symm
  have key : ∀ x y : ℕ, ((2 : ℤ) ^ x * 3 ^ y) ^ D ≡ 1 [ZMOD (ℓ : ℤ) ^ w] := by
    intro x y
    have := (m2.pow x).mul (m3.pow y)
    rw [one_pow, one_pow, one_mul] at this
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm x D, mul_comm y D, pow_mul, pow_mul]
    exact this
  have hD : (ℓ : ℤ) ^ w ∣ uE a b ^ D - vE a b ^ D := by
    have := (key a.toNat b.toNat).trans (key (-a).toNat (-b).toNat).symm
    have h' := Int.ModEq.dvd this.symm
    simp only [uE, vE]
    exact h'
  have hodd : Odd ℓ := hℓ.odd_of_ne_two (by omega)
  have hlte := Int.emultiplicity_pow_sub_pow hℓ hodd h (not_dvd_uE hℓ h5 a b) D
  have hD0 : emultiplicity ℓ D = 0 := by
    rw [emultiplicity_eq_zero]
    intro hd
    have h1 := Nat.le_of_dvd (dEll_pos ℓ) hd
    have h2 := dEll_le hℓ
    omega
  rw [hD0, add_zero] at hlte
  rw [pow_dvd_iff_le_emultiplicity, ← hlte, ← pow_dvd_iff_le_emultiplicity]
  exact hD

/-- First part of the half-box: `1 ≤ a ≤ s`, `|b| ≤ s`. -/
def H1 (s : ℕ) : Finset (ℤ × ℤ) :=
  (range s ×ˢ range (2 * s + 1)).image (fun p => ((p.1 : ℤ) + 1, (p.2 : ℤ) - s))

/-- Second part: `a = 0`, `1 ≤ b ≤ s`. -/
def H2 (s : ℕ) : Finset (ℤ × ℤ) := (range s).image (fun i : ℕ => ((0 : ℤ), (i : ℤ) + 1))

/-- The half-box `H` of `[-s, s]² \ {0}`. -/
def Hbox (s : ℕ) : Finset (ℤ × ℤ) := H1 s ∪ H2 s

lemma H1_inj (s : ℕ) : Set.InjOn (fun p : ℕ × ℕ => ((p.1 : ℤ) + 1, (p.2 : ℤ) - s))
    (range s ×ˢ range (2 * s + 1) : Finset (ℕ × ℕ)) := by
  intro p _ q _ h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

lemma H2_inj (s : ℕ) : Set.InjOn (fun i : ℕ => ((0 : ℤ), (i : ℤ) + 1)) (range s : Finset ℕ) := by
  intro p _ q _ h
  simp only [Prod.mk.injEq] at h
  omega

lemma disjoint_H (s : ℕ) : Disjoint (H1 s) (H2 s) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  simp only [H1, H2, mem_image] at h1 h2
  obtain ⟨p, _, rfl⟩ := h1
  obtain ⟨i, _, hi⟩ := h2
  simp only [Prod.mk.injEq] at hi
  omega

/-- Every non-zero `e` with `|e₁|, |e₂| ≤ s` has `e ∈ H` or `-e ∈ H`. -/
lemma mem_Hbox_or_neg {s : ℕ} {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) (ha : |a| ≤ s) (hb : |b| ≤ s) :
    (a, b) ∈ Hbox s ∨ (-a, -b) ∈ Hbox s := by
  rw [abs_le] at ha hb
  simp only [Hbox, mem_union, H1, H2, mem_image, mem_product, mem_range, Prod.mk.injEq]
  rcases lt_trichotomy a 0 with h | h | h
  · right; left
    exact ⟨((-a - 1).toNat, (-b + s).toNat), ⟨by omega, by omega⟩, by omega, by omega⟩
  · subst h
    rcases lt_trichotomy b 0 with hb' | hb' | hb'
    · right; right; exact ⟨(-b - 1).toNat, by omega, by omega, by omega⟩
    · omega
    · left; right; exact ⟨(b - 1).toNat, by omega, by omega, by omega⟩
  · left; left
    exact ⟨((a - 1).toNat, (b + s).toNat), ⟨by omega, by omega⟩, by omega, by omega⟩

lemma uE_neg (a b : ℤ) : uE (-a) (-b) - vE (-a) (-b) = -(uE a b - vE a b) := by
  simp only [uE, vE, neg_neg]; ring

lemma Hbox_ne {s : ℕ} {e : ℤ × ℤ} (he : e ∈ Hbox s) : e.1 ≠ 0 ∨ e.2 ≠ 0 := by
  simp only [Hbox, mem_union, H1, H2, mem_image] at he
  rcases he with ⟨p, _, rfl⟩ | ⟨i, _, rfl⟩
  · left; show (p.1 : ℤ) + 1 ≠ 0; omega
  · right; show (i : ℤ) + 1 ≠ 0; omega

lemma Hbox_bound {s : ℕ} {e : ℤ × ℤ} (he : e ∈ Hbox s) : |e.1| ≤ s ∧ |e.2| ≤ s := by
  simp only [Hbox, mem_union, H1, H2, mem_image, mem_product, mem_range] at he
  rcases he with ⟨p, ⟨h1, h2⟩, rfl⟩ | ⟨i, hi, rfl⟩
  · exact ⟨abs_le.mpr ⟨by simp only; omega, by simp only; omega⟩,
      abs_le.mpr ⟨by simp only; omega, by simp only; omega⟩⟩
  · exact ⟨abs_le.mpr ⟨by simp only; omega, by simp only; omega⟩,
      abs_le.mpr ⟨by simp only; omega, by simp only; omega⟩⟩

/-- **Pigeonhole.** If `ℓ ≥ 5` is prime with `d_ℓ ≤ y`, then `ℓ ∣ u_e - v_e` for some `e ∈ H`,
`s = ⌊√y⌋`. -/
theorem exists_mem_Hbox {ℓ y : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (hd : dEll ℓ ≤ y) :
    ∃ e ∈ Hbox (Nat.sqrt y), (ℓ : ℤ) ∣ uE e.1 e.2 - vE e.1 e.2 := by
  classical
  have := Fact.mk hℓ
  set s := Nat.sqrt y
  have h20 := two_ne_zero' (ℓ := ℓ) h5
  have h30 := three_ne_zero' (ℓ := ℓ) h5
  set u2 := Units.mk0 (2 : ZMod ℓ) h20
  set u3 := Units.mk0 (3 : ZMod ℓ) h30
  have hu2 : u2 ∈ H23 ℓ := Subgroup.subset_closure (Or.inl rfl)
  have hu3 : u3 ∈ H23 ℓ := Subgroup.subset_closure (Or.inr rfl)
  set B := (range (s + 1)) ×ˢ (range (s + 1))
  set T : Finset (ZMod ℓ) :=
    (Finset.univ.filter (fun u : (ZMod ℓ)ˣ => u ∈ H23 ℓ)).map ⟨Units.val, fun _ _ h => Units.ext h⟩
  have hT : T.card = dEll ℓ := by
    rw [Finset.card_map, dEll, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hB : T.card < B.card := by
    rw [hT, card_product, card_range, ← pow_two]
    exact lt_of_le_of_lt hd (Nat.lt_succ_sqrt' y)
  have hmap : Set.MapsTo (fun ij : ℕ × ℕ => (2 : ZMod ℓ) ^ ij.1 * 3 ^ ij.2) B T := by
    intro ij _
    simp only [T, mem_coe, mem_map, mem_filter, mem_univ, true_and]
    exact ⟨u2 ^ ij.1 * u3 ^ ij.2, (H23 ℓ).mul_mem ((H23 ℓ).pow_mem hu2 _) ((H23 ℓ).pow_mem hu3 _),
      by show ((u2 ^ ij.1 * u3 ^ ij.2 : (ZMod ℓ)ˣ) : ZMod ℓ) = _
         rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]; rfl⟩
  obtain ⟨⟨i, j⟩, hij, ⟨i', j'⟩, hij', hne, heq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hB hmap
  simp only [B, mem_product, mem_range] at hij hij'
  simp only at heq
  -- `ℓ ∣ u_e - v_e` for `e = (i - i', j - j')`
  set a : ℤ := (i : ℤ) - i' with ha
  set b : ℤ := (j : ℤ) - j' with hb
  have hdiv : (ℓ : ℤ) ∣ uE a b - vE a b := by
    have ea : a.toNat = i - i' := by omega
    have ea' : (-a).toNat = i' - i := by omega
    have eb : b.toNat = j - j' := by omega
    have eb' : (-b).toNat = j' - j := by omega
    rw [uE, vE, ea, ea', eb, eb', ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hc : (2 : ZMod ℓ) ^ min i i' * 3 ^ min j j' ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ h20) (pow_ne_zero _ h30)
    have key : (2 : ZMod ℓ) ^ min i i' * 3 ^ min j j' *
        (2 ^ (i - i') * 3 ^ (j - j') - 2 ^ (i' - i) * 3 ^ (j' - j)) =
        2 ^ i * 3 ^ j - 2 ^ i' * 3 ^ j' := by
      have ei : (2 : ZMod ℓ) ^ i = 2 ^ min i i' * 2 ^ (i - i') := by
        rw [← pow_add]; congr 1; omega
      have ei' : (2 : ZMod ℓ) ^ i' = 2 ^ min i i' * 2 ^ (i' - i) := by
        rw [← pow_add]; congr 1; omega
      have ej : (3 : ZMod ℓ) ^ j = 3 ^ min j j' * 3 ^ (j - j') := by
        rw [← pow_add]; congr 1; omega
      have ej' : (3 : ZMod ℓ) ^ j' = 3 ^ min j j' * 3 ^ (j' - j) := by
        rw [← pow_add]; congr 1; omega
      rw [ei, ei', ej, ej']; ring
    rw [heq, sub_self] at key
    exact (mul_eq_zero.mp key).resolve_left hc
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h; push Not at h
    exact hne (Prod.ext (by simp only; omega) (by simp only; omega))
  rcases mem_Hbox_or_neg (s := s) hab (by rw [abs_le]; constructor <;> omega)
      (by rw [abs_le]; constructor <;> omega) with h | h
  · exact ⟨(a, b), h, hdiv⟩
  · exact ⟨(-a, -b), h, by simp only; rw [uE_neg]; exact (dvd_neg).mpr hdiv⟩

lemma sum_S1 (s : ℕ) : ∑ a ∈ range s, ((a : ℝ) + 1) = s * (s + 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_S2 (s : ℕ) : ∑ c ∈ range (2 * s + 1), |(c : ℤ) - s| = s * (s + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 1 + 1 by ring, sum_range_succ', sum_range_succ]
    have e1 : ∀ c ∈ range (2 * s + 1), |((c + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ)| = |(c : ℤ) - s| := by
      intro c _; push_cast; ring_nf
    rw [sum_congr rfl e1, ih]
    push_cast
    rw [show (2 * (s : ℤ) + 1 + 1 - ((s : ℤ) + 1)) = (s : ℤ) + 1 by ring,
      show (0 : ℤ) - ((s : ℤ) + 1) = -((s : ℤ) + 1) by ring, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ (s : ℤ) + 1)]
    ring

/-- `Σ_{e ∈ H} (|e₁| log 2 + |e₂| log 3) = (log 6/2) s(s+1)(2s+1)`. -/
theorem sum_Hbox (s : ℕ) :
    ∑ e ∈ Hbox s, (((|e.1| : ℤ) : ℝ) * Real.log 2 + ((|e.2| : ℤ) : ℝ) * Real.log 3) =
      Real.log 6 / 2 * (s * (s + 1) * (2 * s + 1)) := by
  rw [Hbox, sum_union (disjoint_H s), H1, H2, sum_image (H1_inj s), sum_image (H2_inj s),
    sum_product]
  simp only
  have hA : ∀ a : ℕ, ((|((a : ℤ) + 1)| : ℤ) : ℝ) = (a : ℝ) + 1 := by
    intro a; rw [abs_of_nonneg (by positivity)]; push_cast; ring
  simp only [hA, abs_zero, Int.cast_zero, zero_mul, zero_add, sum_add_distrib, sum_const,
    card_range, nsmul_eq_mul]
  rw [← mul_sum, ← sum_mul, sum_S1]
  have h2 : ∑ c ∈ range (2 * s + 1), (((|(c : ℤ) - s|) : ℤ) : ℝ) = (s : ℝ) * (s + 1) := by
    rw [← Int.cast_sum, sum_S2]; push_cast; ring
  rw [← sum_mul, h2, ← sum_mul, sum_S1]
  have hl : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [hl]; push_cast; ring

lemma height_le_abs (a b : ℤ) :
    height a b ≤ ((|a| : ℤ) : ℝ) * Real.log 2 + ((|b| : ℤ) : ℝ) * Real.log 3 := by
  have l2 := log2_pos
  have l3 := log3_pos
  push_cast
  unfold height
  apply max_le
  · have h1 : max (a : ℝ) 0 ≤ |(a : ℝ)| := max_le (le_abs_self _) (abs_nonneg _)
    have h2 : max (b : ℝ) 0 ≤ |(b : ℝ)| := max_le (le_abs_self _) (abs_nonneg _)
    nlinarith
  · have h1 : max (-(a : ℝ)) 0 ≤ |(a : ℝ)| := max_le (neg_le_abs _) (abs_nonneg _)
    have h2 : max (-(b : ℝ)) 0 ≤ |(b : ℝ)| := max_le (neg_le_abs _) (abs_nonneg _)
    nlinarith

/-- `log |u_e - v_e| < |e₁| log 2 + |e₂| log 3` for `e ≠ 0`. -/
lemma log_uv_lt {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) :
    Real.log (|uE a b - vE a b| : ℤ) < ((|a| : ℤ) : ℝ) * Real.log 2 + ((|b| : ℤ) : ℝ) * Real.log 3 := by
  have huv := uE_ne_vE hab
  have hu1 : 1 ≤ uE a b :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2))
      (one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 3))
  have hv1 : 1 ≤ vE a b :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2))
      (one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 3))
  have hlt : |uE a b - vE a b| < max (uE a b) (vE a b) := by
    rw [abs_lt]; constructor
    · have := le_max_right (uE a b) (vE a b); linarith
    · have := le_max_left (uE a b) (vE a b); linarith
  have hpos : (0 : ℝ) < ((|uE a b - vE a b| : ℤ) : ℝ) := by
    exact_mod_cast abs_pos.mpr (sub_ne_zero.mpr huv)
  have hlt' : ((|uE a b - vE a b| : ℤ) : ℝ) < max (uE a b : ℝ) (vE a b : ℝ) := by
    have : ((|uE a b - vE a b| : ℤ) : ℝ) < ((max (uE a b) (vE a b) : ℤ) : ℝ) := by
      exact_mod_cast hlt
    push_cast at this ⊢; exact this
  have := Real.log_lt_log hpos hlt'
  rw [log_max_uE_vE] at this
  exact lt_of_lt_of_le this (height_le_abs a b)

/-- **tb:lem:matthews** (for `M(y)`). With `s = ⌊√y⌋`:
`M(y) = Σ_{ℓ ≥ 5, d_ℓ ≤ y} w_ℓ log ℓ ≤ (log 6/2) s(s+1)(2s+1)`. -/
theorem matthews (y : ℕ) :
    M y ≤ Real.log 6 / 2 * ((Nat.sqrt y : ℝ) * (Nat.sqrt y + 1) * (2 * Nat.sqrt y + 1)) := by
  classical
  set s := Nat.sqrt y
  have hex : ∀ ℓ ∈ Msupport y, ∃ e ∈ Hbox s, (ℓ : ℤ) ∣ uE e.1 e.2 - vE e.1 e.2 := by
    intro ℓ hℓ
    obtain ⟨hp, h5, hd⟩ := (mem_M_support y ℓ).mp hℓ
    exact exists_mem_Hbox hp h5 hd
  let g : ℕ → ℤ × ℤ := fun ℓ => if h : ℓ ∈ Msupport y then (hex ℓ h).choose else 0
  have hg : ∀ ℓ ∈ Msupport y, g ℓ ∈ Hbox s ∧ (ℓ : ℤ) ∣ uE (g ℓ).1 (g ℓ).2 - vE (g ℓ).1 (g ℓ).2 := by
    intro ℓ hℓ
    simp only [g, hℓ, dite_true]
    exact (hex ℓ hℓ).choose_spec
  rw [M, ← sum_fiberwise_of_maps_to (fun ℓ hℓ => (hg ℓ hℓ).1), ← sum_Hbox]
  apply sum_le_sum
  intro e he
  set F := (Msupport y).filter (fun ℓ => g ℓ = e)
  have hFmem : ∀ ℓ ∈ F, ℓ.Prime ∧ 5 ≤ ℓ ∧ (ℓ : ℤ) ∣ uE e.1 e.2 - vE e.1 e.2 := by
    intro ℓ hℓ
    rw [mem_filter] at hℓ
    obtain ⟨hp, h5, _⟩ := (mem_M_support y ℓ).mp hℓ.1
    exact ⟨hp, h5, hℓ.2 ▸ (hg ℓ hℓ.1).2⟩
  have hne := Hbox_ne he
  have hD : ∏ ℓ ∈ F, (ℓ : ℤ) ^ wEll ℓ ∣ uE e.1 e.2 - vE e.1 e.2 := by
    apply Finset.prod_dvd_of_coprime
    · intro ℓ hℓ ℓ' hℓ' hne'
      obtain ⟨hp, _, _⟩ := hFmem ℓ hℓ
      obtain ⟨hp', _, _⟩ := hFmem ℓ' hℓ'
      apply IsCoprime.pow
      rw [Int.isCoprime_iff_gcd_eq_one]
      have : Nat.Coprime ℓ ℓ' := (Nat.coprime_primes hp hp').mpr hne'
      exact_mod_cast this
    · intro ℓ hℓ
      obtain ⟨hp, h5, hdv⟩ := hFmem ℓ hℓ
      exact tower hp h5 _ _ hdv
  have hprod_pos : (0 : ℤ) < ∏ ℓ ∈ F, (ℓ : ℤ) ^ wEll ℓ :=
    prod_pos fun ℓ hℓ => pow_pos (by exact_mod_cast (hFmem ℓ hℓ).1.pos) _
  have hle : ∏ ℓ ∈ F, (ℓ : ℤ) ^ wEll ℓ ≤ |uE e.1 e.2 - vE e.1 e.2| :=
    Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr (uE_ne_vE hne))) ((dvd_abs _ _).mpr hD)
  have hlog : ∑ ℓ ∈ F, (wEll ℓ : ℝ) * Real.log ℓ = Real.log ((∏ ℓ ∈ F, (ℓ : ℤ) ^ wEll ℓ : ℤ) : ℝ) := by
    push_cast
    rw [Real.log_prod]
    · apply sum_congr rfl; intro ℓ _; rw [Real.log_pow]
    · intro ℓ hℓ; exact pow_ne_zero _ (by exact_mod_cast (hFmem ℓ hℓ).1.ne_zero)
  rw [hlog]
  refine le_trans (Real.log_le_log (by exact_mod_cast hprod_pos) (by exact_mod_cast hle))
    (log_uv_lt hne).le

/-- **tb:lem:matthews, second bound.** `M(y) ≤ 3 log 6 · y√y` for `y ≥ 1`. -/
theorem matthews_pow (y : ℕ) (hy : 1 ≤ y) : M y ≤ 3 * Real.log 6 * (y * Real.sqrt y) := by
  refine (matthews y).trans ?_
  set s := Nat.sqrt y
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs : (s : ℝ) ≤ Real.sqrt y := Real.nat_sqrt_le_real_sqrt
  have hs2 : ((s : ℝ)) ^ 2 ≤ y := by exact_mod_cast Nat.sqrt_le' y
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have h6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have key : (s : ℝ) * (s + 1) * (2 * s + 1) ≤ 6 * (y * Real.sqrt y) := by
    have a1 : (s : ℝ) * (s + 1) * (2 * s + 1) ≤ 6 * (s : ℝ) ^ 2 * s := by nlinarith
    have a2 : (s : ℝ) ^ 2 * s ≤ y * Real.sqrt y :=
      mul_le_mul hs2 hs (by positivity) (by positivity)
    nlinarith
  nlinarith

end NonWieferich
