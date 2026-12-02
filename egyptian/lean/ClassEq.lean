import Mathlib

/-!
# The class equation as an Egyptian fraction

Paper statement (preprint, Part I, introduction: the class equation in Egyptian-fraction form): for a finite group `G` with conjugacy-class representatives
`x₁, …, x_k`,
  `1 = ∑ᵢ 1 / |C_G(xᵢ)|`.

We also record the identity `|x^G| · |C_G(x)| = |G|` (orbit–stabiliser for conjugation)
and the definition of `N_p` in the preliminaries:
  `N_p / |G| = ∑_{i : |G|_p ∣ cᵢ} 1/cᵢ`, where `cᵢ = |C_G(xᵢ)|` and
  `N_p = #{x ∈ G : p ∤ |x^G|}`
(in the form: summing `1/|C_G(c)|` over the classes `c` with `p ∤ |c|` gives `N_p/|G|`;
for `p ∤ |c|` is equivalent to `|G|_p ∣ |C_G(c)|`, see `not_dvd_classSize_iff`).

Main results:
* `Egyptian.ClassEq.classSize_mul_card_centralizer` : `|x^G| * |C_G(x)| = |G|`.
* `Egyptian.ClassEq.sum_inv_card_centralizer` : `∑_{c ∈ ConjClasses G} 1/|C_G(c)| = 1` in `ℚ`.
* `Egyptian.ClassEq.sum_inv_card_centralizer_filter` : the restricted sum equals `N_p/|G|`.
* `Egyptian.ClassEq.not_dvd_classSize_iff` : `p ∤ |x^G| ↔ |G|_p ∣ |C_G(x)|`.
-/

namespace Egyptian.ClassEq

open Subgroup

variable {G : Type*} [Group G]

/-- The size `|x^G|` of the conjugacy class of `x`. -/
noncomputable def classSize (x : G) : ℕ := Nat.card (ConjClasses.mk x).carrier

lemma carrier_mk_eq_conjugatesOf (x : G) : (ConjClasses.mk x).carrier = conjugatesOf x := by
  ext y
  simp only [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
  exact ⟨fun h => h.symm, fun h => IsConj.symm h⟩

/-- `|x^G|` is the index of the centraliser of `x`. -/
lemma classSize_eq_index (x : G) : classSize x = (centralizer {x}).index := by
  rw [index_centralizer_eq_ncard, classSize, carrier_mk_eq_conjugatesOf]
  rfl

/-- Orbit–stabiliser for the conjugation action: `|x^G| · |C_G(x)| = |G|`. -/
theorem classSize_mul_card_centralizer (x : G) :
    classSize x * Nat.card (centralizer {x}) = Nat.card G := by
  rw [classSize_eq_index, mul_comm, card_mul_index]

/-- The class size depends only on the class. -/
lemma classSize_eq_of_isConj {x y : G} (h : IsConj x y) : classSize x = classSize y := by
  simp [classSize, ConjClasses.mk_eq_mk_iff_isConj.mpr h]

variable [Finite G]

lemma classSize_pos (x : G) : 0 < classSize x := by
  rw [classSize_eq_index]; exact Nat.pos_of_ne_zero index_ne_zero_of_finite

lemma card_centralizer_eq_of_isConj {x y : G} (h : IsConj x y) :
    Nat.card (centralizer {x}) = Nat.card (centralizer {y}) := by
  have hx := classSize_mul_card_centralizer x
  have hy := classSize_mul_card_centralizer y
  rw [classSize_eq_of_isConj h] at hx
  exact Nat.eq_of_mul_eq_mul_left (classSize_pos y) (hx.trans hy.symm)

/-- For a conjugacy class `c`, the order `|C_G(x)|` of the centraliser of any representative. -/
noncomputable def centralizerCard (c : ConjClasses G) : ℕ :=
  Nat.card (centralizer {c.exists_rep.choose})

lemma centralizerCard_mk (x : G) :
    centralizerCard (ConjClasses.mk x) = Nat.card (centralizer {x}) := by
  have h := (ConjClasses.mk x).exists_rep.choose_spec
  rw [ConjClasses.mk_eq_mk_iff_isConj] at h
  exact card_centralizer_eq_of_isConj h

omit [Finite G] in
lemma card_filter_mk_eq [Fintype G] [DecidableEq (ConjClasses G)] (x : G) :
    (Finset.univ.filter (fun y : G => ConjClasses.mk y = ConjClasses.mk x)).card
      = classSize x := by
  classical
  have : (ConjClasses.mk x).carrier = {y | ConjClasses.mk y = ConjClasses.mk x} := by
    ext; simp [ConjClasses.mem_carrier_iff_mk_eq]
  rw [classSize, this, Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_ofPred]

/-- A generalised class equation: summing `1/|C_G(c)|` over the classes `c` satisfying `P`
gives `|S|/|G|`, where `S` is the union of these classes. -/
theorem sum_inv_card_centralizer_filter [Fintype G] [Fintype (ConjClasses G)]
    (P : ConjClasses G → Prop) [DecidablePred P] :
    ∑ c ∈ Finset.univ.filter P, (1 : ℚ) / centralizerCard c =
      ((Finset.univ.filter (fun x : G => P (ConjClasses.mk x))).card : ℚ) / Nat.card G := by
  classical
  have hG : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have key : ∀ c : ConjClasses G,
      ∑ x ∈ Finset.univ.filter (fun x : G => ConjClasses.mk x = c),
          (if P (ConjClasses.mk x) then (1 : ℚ) / Nat.card G else 0)
        = if P c then (1 : ℚ) / centralizerCard c else 0 := by
    intro c
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
    rw [Finset.sum_congr rfl (g := fun _ => if P (ConjClasses.mk x) then (1 : ℚ) / Nat.card G
      else 0) (fun y hy => by rw [(Finset.mem_filter.mp hy).2])]
    rw [Finset.sum_const, nsmul_eq_mul, card_filter_mk_eq, centralizerCard_mk]
    split_ifs
    · have h := classSize_mul_card_centralizer x
      have hc : (Nat.card (centralizer {x}) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
      rw [← h]; push_cast
      have hs : (classSize x : ℚ) ≠ 0 := by exact_mod_cast (classSize_pos x).ne'
      field_simp
    · simp
  rw [Finset.sum_filter, Finset.sum_congr rfl (fun c _ => (key c).symm),
    Finset.sum_fiberwise Finset.univ (fun x : G => ConjClasses.mk x), ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- **The class equation in Egyptian-fraction form**: `∑_{c ∈ Cl(G)} 1/|C_G(x_c)| = 1`. -/
theorem sum_inv_card_centralizer [Fintype G] [Fintype (ConjClasses G)] :
    ∑ c : ConjClasses G, (1 : ℚ) / centralizerCard c = 1 := by
  classical
  have h := sum_inv_card_centralizer_filter (G := G) (fun _ => True)
  simp only [Finset.filter_true] at h
  rw [h, Finset.card_univ, ← Nat.card_eq_fintype_card]
  have hG : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  exact div_self hG

/-- The same statement for an arbitrary choice `rep` of class representatives. -/
theorem sum_inv_card_centralizer_reps [Fintype G] [Fintype (ConjClasses G)]
    (rep : ConjClasses G → G) (hrep : ∀ c, ConjClasses.mk (rep c) = c) :
    ∑ c : ConjClasses G, (1 : ℚ) / Nat.card (centralizer {rep c}) = 1 := by
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (sum_inv_card_centralizer (G := G))
  rw [← centralizerCard_mk, hrep]

/-- `p ∤ |x^G|` iff the `p`-part of `|G|` divides `|C_G(x)|`. -/
theorem not_dvd_classSize_iff {p : ℕ} [hp : Fact p.Prime] (x : G) :
    ¬ p ∣ classSize x ↔ p ^ (Nat.card G).factorization p ∣ Nat.card (centralizer {x}) := by
  have h := classSize_mul_card_centralizer x
  have hc : Nat.card (centralizer {x}) ≠ 0 := Nat.card_pos.ne'
  have hs : classSize x ≠ 0 := (classSize_pos x).ne'
  rw [← h, Nat.factorization_mul hs hc, Finsupp.add_apply,
    hp.out.pow_dvd_iff_le_factorization hc]
  rw [hp.out.dvd_iff_one_le_factorization hs]
  omega

open Classical in
/-- The Definition in §2 of the tex: `N_p/|G| = ∑_{c : p ∤ |c|} 1/|C_G(c)|`, where
`N_p = #{x : p ∤ |x^G|}`. -/
theorem sum_inv_card_centralizer_not_dvd [Fintype G] [Fintype (ConjClasses G)] (p : ℕ) :
    ∑ c ∈ Finset.univ.filter (fun c : ConjClasses G => ¬ p ∣ Nat.card c.carrier),
        (1 : ℚ) / centralizerCard c =
      ((Finset.univ.filter (fun x : G => ¬ p ∣ classSize x)).card : ℚ) / Nat.card G := by
  rw [sum_inv_card_centralizer_filter]
  rfl

end Egyptian.ClassEq
