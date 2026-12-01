import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The bijection lemma of `fable_review.md` §A1

For any `f : ℕ` and `r : ℤ`, the map `y ↦ r f ȳ² - ȳ` is a bijection of the units of
`ZMod (f^2)`, and its value `a` at `y` is characterized by `a · (y + f r) = -1`.
(The notes assume `f ≥ 2` squarefree; the proof only uses `f² = 0` in `ZMod (f^2)`.)
-/

namespace MathFormal.AgohGiuga

lemma f_sq_eq_zero (f : ℕ) : ((f : ZMod (f ^ 2))) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

/-- `y ↦ r f ȳ² - ȳ` on the units of `ZMod (f^2)`; its inverse unit is `-y - f r`. -/
def bijFun (f : ℕ) (r : ℤ) (y : (ZMod (f ^ 2))ˣ) : (ZMod (f ^ 2))ˣ where
  val := r * f * ((y⁻¹ : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2)) ^ 2 - ((y⁻¹ : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2))
  inv := -(y : ZMod (f ^ 2)) - f * r
  val_inv := by
    have h1 : ((y⁻¹ : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2)) * y = 1 := Units.inv_mul y
    linear_combination (1 - r * f * ((y⁻¹ : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2))) * h1
      - (r ^ 2 * ((y⁻¹ : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2)) ^ 2) * f_sq_eq_zero f
  inv_val := by
    have h1 : ((y⁻¹ : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2)) * y = 1 := Units.inv_mul y
    linear_combination (1 - r * f * ((y⁻¹ : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2))) * h1
      - (r ^ 2 * ((y⁻¹ : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2)) ^ 2) * f_sq_eq_zero f

/-- The inverse map `a ↦ -ā - f r`. -/
def bijInv (f : ℕ) (r : ℤ) (a : (ZMod (f ^ 2))ˣ) : (ZMod (f ^ 2))ˣ where
  val := -((a⁻¹ : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2)) - f * r
  inv := -(a : ZMod (f ^ 2)) + f * r * (a : ZMod (f ^ 2)) ^ 2
  val_inv := by
    have h1 : ((a⁻¹ : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2)) * a = 1 := Units.inv_mul a
    linear_combination (1 - f * r * (a : ZMod (f ^ 2))) * h1
      - (r ^ 2 * (a : ZMod (f ^ 2)) ^ 2) * f_sq_eq_zero f
  inv_val := by
    have h1 : ((a⁻¹ : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2)) * a = 1 := Units.inv_mul a
    linear_combination (1 - f * r * (a : ZMod (f ^ 2))) * h1
      - (r ^ 2 * (a : ZMod (f ^ 2)) ^ 2) * f_sq_eq_zero f

/-- The bijection `y ↦ r f ȳ² - ȳ` of `(ZMod (f^2))ˣ`. -/
def bijEquiv (f : ℕ) (r : ℤ) : (ZMod (f ^ 2))ˣ ≃ (ZMod (f ^ 2))ˣ where
  toFun := bijFun f r
  invFun := bijInv f r
  left_inv y := by
    apply Units.ext
    show -((-(y : ZMod (f ^ 2)) - f * r)) - f * r = y
    ring
  right_inv a := by
    apply Units.ext
    show r * f * (-(a : ZMod (f ^ 2)) + f * r * (a : ZMod (f ^ 2)) ^ 2) ^ 2
      - (-(a : ZMod (f ^ 2)) + f * r * (a : ZMod (f ^ 2)) ^ 2) = a
    linear_combination (-2 * r ^ 2 * (a : ZMod (f ^ 2)) ^ 3
      + r ^ 3 * f * (a : ZMod (f ^ 2)) ^ 4) * f_sq_eq_zero f

/-- The formula `r f ȳ² - ȳ` for a unit `y` of `ZMod (f^2)`. -/
def bijFormula (f : ℕ) (r : ℤ) (y : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2) :=
  r * f * ((y⁻¹ : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2)) ^ 2 - ((y⁻¹ : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2))

lemma bijEquiv_val (f : ℕ) (r : ℤ) (y : (ZMod (f ^ 2))ˣ) :
    ((bijEquiv f r y : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2)) = bijFormula f r y := rfl

lemma bijEquiv_eq_iff (f : ℕ) (r : ℤ) (y a : (ZMod (f ^ 2))ˣ) :
    bijEquiv f r y = a ↔ (a : ZMod (f ^ 2)) * ((y : ZMod (f ^ 2)) + f * r) = -1 := by
  have hP : ((bijEquiv f r y : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2)) * (-(y : ZMod (f ^ 2)) - f * r) = 1 :=
    Units.mul_inv (bijEquiv f r y)
  constructor
  · rintro rfl
    linear_combination -hP
  · intro ha
    apply Units.ext
    linear_combination (a : ZMod (f ^ 2)) * hP
      + ((bijEquiv f r y : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2)) * ha

/-- **Bijection lemma** (`fable_review.md` §A1, claim F1). For `f : ℕ` and `r : ℤ`, in `ZMod (f^2)`:
1. `r f ȳ² - ȳ` is a unit for every unit `y`;
2. every unit `a` equals `r f ȳ² - ȳ` for exactly one unit `y` (so `y ↦ r f ȳ² - ȳ` is a
   bijection of the units);
3. `a = r f ȳ² - ȳ` iff `a (y + f r) = -1`. -/
theorem bijection_units_sq (f : ℕ) (r : ℤ) :
    (∀ y : (ZMod (f ^ 2))ˣ, IsUnit
        (r * f * ((y⁻¹ : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2)) ^ 2 - ((y⁻¹ : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2)))) ∧
    (∀ a : (ZMod (f ^ 2))ˣ, ∃! y : (ZMod (f ^ 2))ˣ, (a : ZMod (f ^ 2)) =
        r * f * ((y⁻¹ : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2)) ^ 2 - ((y⁻¹ : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2))) ∧
    (∀ y a : (ZMod (f ^ 2))ˣ, (a : ZMod (f ^ 2)) =
        r * f * ((y⁻¹ : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2)) ^ 2 - ((y⁻¹ : (ZMod (f ^ 2))ˣ) : ZMod (f ^ 2))
      ↔ (a : ZMod (f ^ 2)) * ((y : ZMod (f ^ 2)) + f * r) = -1) := by
  have key : ∀ y a : (ZMod (f ^ 2))ˣ, (a : ZMod (f ^ 2)) = bijFormula f r y ↔ bijEquiv f r y = a := by
    intro y a
    rw [← bijEquiv_val]
    exact ⟨fun h => Units.ext h.symm, fun h => by rw [h]⟩
  refine ⟨fun y => ⟨bijEquiv f r y, rfl⟩, fun a => ?_, fun y a => ?_⟩
  · refine ⟨(bijEquiv f r).symm a, ?_, fun y hy => ?_⟩
    · exact (key _ a).mpr ((bijEquiv f r).apply_symm_apply a)
    · exact (Equiv.eq_symm_apply _).mpr ((key y a).mp hy)
  · exact (key y a).trans (bijEquiv_eq_iff f r y a)

end MathFormal.AgohGiuga
