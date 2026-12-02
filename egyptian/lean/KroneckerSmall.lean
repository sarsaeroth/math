/-
Copyright (c) 2026. All rights reserved.
-/
import Mathlib

/-!
# Small exact rational identities

Paper statements covered (exact arithmetic checks only, no group theory):

* Brown's formula / Kronecker–Hurwitz at `n = 1` for `SL₂(ℤ)`:
  `1 = −1/12 − 1/12 + 1/3 + 1/3 + 1/2` (`brown_SL2Z`).
* Brown's formula for `PSL₂(ℤ)`: `1 = −1/6 + 1/2 + 1/3 + 1/3` (`brown_PSL2Z`).
* The `p6` wallpaper decomposition `1 = 2/6 + 1/8 + 2/9 + 2/18 + 1/24 + 1/6` (`p6_decomposition`).
* The order-192 class equation `1 = 4/192 + 6/96 + 8/48 + 6/24 + 4/16 + 2/8`
  (`class_equation_192`), together with the consistency of the class sizes
  `1⁴ 2⁶ 4⁸ 8⁶ 12⁴ 24²` with the centraliser orders `192, 96, 48, 24, 16, 8`
  (`class_sizes_192`, `centralizers_192`).
-/

namespace Egyptian.KroneckerSmall

/-- Kronecker–Hurwitz at `n = 1` / Brown's formula for `SL₂(ℤ)`. -/
theorem brown_SL2Z : (1 : ℚ) = -1/12 - 1/12 + 1/3 + 1/3 + 1/2 := by norm_num

/-- Brown's formula for `PSL₂(ℤ)`. -/
theorem brown_PSL2Z : (1 : ℚ) = -1/6 + 1/2 + 1/3 + 1/3 := by norm_num

/-- The `p6` wallpaper-group decomposition. -/
theorem p6_decomposition : (1 : ℚ) = 2/6 + 1/8 + 2/9 + 2/18 + 1/24 + 1/6 := by norm_num

/-- The class equation `Σ 1/|C(x)|` over classes for the order-192 example. -/
theorem class_equation_192 :
    (1 : ℚ) = 4/192 + 6/96 + 8/48 + 6/24 + 4/16 + 2/8 := by norm_num

/-- Class sizes `1⁴ 2⁶ 4⁸ 8⁶ 12⁴ 24²` add up to the group order 192. -/
theorem class_sizes_192 : 4 * 1 + 6 * 2 + 8 * 4 + 6 * 8 + 4 * 12 + 2 * 24 = 192 := by decide

/-- Class size times centraliser order equals 192 for each of the six class types. -/
theorem centralizers_192 :
    (List.zip [1, 2, 4, 8, 12, 24] [192, 96, 48, 24, 16, 8]).all (fun p => p.1 * p.2 = 192)
      = true := by decide

/-- The class equation written over the class sizes: `Σ (multiplicity · size) / 192 = 1`. -/
theorem class_equation_192_sizes :
    ((4 * 1 + 6 * 2 + 8 * 4 + 6 * 8 + 4 * 12 + 2 * 24 : ℕ) : ℚ) / 192 = 1 := by norm_num

end Egyptian.KroneckerSmall
