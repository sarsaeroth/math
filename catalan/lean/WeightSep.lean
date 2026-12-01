/-
Copyright (c) 2026. Released under Apache 2.0 license.

# Weight separation for additive polynomials (Theorem B, Lemma "weight separation")

Setting: coordinates `ι` are grouped into blocks `blk : ι → B`; block `b` has weight `d b`, and
`a ∈ Kˣ` acts by `(a • h) i = a ^ d (blk i) * h i`. An additive polynomial is
`F(h) = ∑ i, ∑ e < E, c i e * h i ^ (p ^ e)`.

If the weights satisfy `d b * p^e = d b' * p^e' → b = b' ∧ e = e'` (no two weights differ by a
power of `p`), and `F` vanishes on a set `H` of points that is stable under the action and maps
onto every block, then `F = 0` (all coefficients vanish).

In the proof of Theorem B this is applied to the `K̄`-points of the unipotent radical of the
motivic Galois group: a proper closed subgroup of a vector group is contained in the kernel of a
nonzero additive polynomial, which is a standard algebraic-group fact and is not formalized here.
-/
import Mathlib

namespace CatalanFF

open Polynomial Finset

variable {K ι B : Type*} [Field K] [Infinite K] [Fintype ι] [DecidableEq ι] [DecidableEq B]

/-- The additive polynomial `∑ i, ∑ e < E, c i e * h i ^ (p ^ e)` evaluated at `h`. -/
def addPolyEval (p E : ℕ) (c : ι → ℕ → K) (h : ι → K) : K :=
  ∑ i, ∑ e ∈ range E, c i e * h i ^ (p ^ e)

/-- The weighted scaling action. -/
def wscale (blk : ι → B) (d : B → ℕ) (a : K) (h : ι → K) : ι → K :=
  fun i => a ^ d (blk i) * h i

/-- **Weight separation.** -/
theorem addPoly_eq_zero_of_vanish (p E : ℕ) (hp : 0 < p) (c : ι → ℕ → K) (blk : ι → B) (d : B → ℕ)
    (hsep : ∀ b b' e e', d b * p ^ e = d b' * p ^ e' → b = b' ∧ e = e')
    (H : Set (ι → K)) (hscale : ∀ a : K, a ≠ 0 → ∀ h ∈ H, wscale blk d a h ∈ H)
    (hsurj : ∀ b (v : ι → K), ∃ h ∈ H, ∀ i, blk i = b → h i = v i)
    (hF : ∀ h ∈ H, addPolyEval p E c h = 0) :
    ∀ i e, e < E → c i e = 0 := by
  intro i0 e0 he0
  -- the polynomial in `a` obtained by scaling `h`
  let Q : (ι → K) → K[X] := fun h =>
    ∑ i, ∑ e ∈ range E, C (c i e * h i ^ (p ^ e)) * X ^ (d (blk i) * p ^ e)
  have hQeval : ∀ h a, (Q h).eval a = addPolyEval p E c (wscale blk d a h) := by
    intro h a
    simp only [Q, addPolyEval, wscale, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
    rw [mul_pow, ← pow_mul]
    ring
  have hQzero : ∀ h ∈ H, Q h = 0 := by
    intro h hh
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := {a : K | a ≠ 0})
    · intro a ha
      simp only [Set.mem_setOf_eq, IsRoot.def]
      rw [hQeval]
      exact hF _ (hscale a ha h hh)
    · exact Set.infinite_univ.diff (Set.finite_singleton 0) |>.mono (by intro a ha; simpa using ha)
  -- coefficient of `X ^ w`, `w = d (blk i0) * p ^ e0`
  set w := d (blk i0) * p ^ e0 with hw
  have hcoeff : ∀ h ∈ H, ∑ i ∈ univ.filter (fun i => blk i = blk i0), c i e0 * h i ^ (p ^ e0) = 0 := by
    intro h hh
    have h0 := congrArg (fun q => q.coeff w) (hQzero h hh)
    simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at h0
    rw [← h0, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hb : blk i = blk i0
    · rw [if_pos hb, Finset.sum_eq_single e0]
      · simp [hw, hb]
      · intro e _ hne
        rw [if_neg]
        intro heq
        exact hne (hsep _ _ _ _ (heq.symm.trans hw)).2
      · intro h'
        exact absurd (Finset.mem_range.mpr he0) h'
    · rw [if_neg hb]
      symm
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [if_neg]
      intro heq
      exact hb (hsep _ _ _ _ (heq.symm.trans hw)).1
  -- test point: the unit vector at `i0` on the block of `i0`
  obtain ⟨h, hh, hhv⟩ := hsurj (blk i0) (Pi.single i0 1)
  have := hcoeff h hh
  rw [Finset.sum_eq_single i0] at this
  · rw [hhv i0 rfl] at this
    simpa using this
  · intro i hi hne
    rw [hhv i (Finset.mem_filter.mp hi).2, Pi.single_eq_of_ne hne]
    simp [zero_pow (pow_pos hp e0).ne']
  · intro hi
    simp at hi

end CatalanFF
