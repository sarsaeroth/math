import TripleProduct

/-!
# Terminating very-well-poised `₆φ₅` sums and the base Bailey pairs

Everything is finite. The base `t` is an arbitrary power series with zero constant term (later
`t = X` or `t = -X`), so all the denominators `1 - (·) t^{i+1}` are units.

* `qpo t a n = (a;t)_n = ∏_{i<n} (1 - a t^i)`, `pn t c k = ∏_{i<k} (c - t^i)`.
* **(I1)** (`sixPhiFive_one`): the terminating very-well-poised `₆φ₅` sum with `a = 1`, one
  parameter `→ 0`, terminating parameter `t^{-N}` and free parameter `b = 1/c`:
  `∑_{r=0}^{N} w_r (c - 1)(c - t)⋯(c - t^{r-1}) / ((t;t)_{N-r}(t;t)_{N+r}(tc;t)_r) = c^N/((t;t)_N(tc;t)_N)`,
  `w_0 = 1`, `w_r = 1 + t^r`. Proof: a first-order WZ recurrence in `N` (certificate found with
  sympy, `work/lean_scratch/p2gos.py`, `p2wz.py`), checked by `ring`.
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

/-- `(a;t)_n`. -/
noncomputable def qpo (t a : ℤ⟦X⟧) (n : ℕ) : ℤ⟦X⟧ := ∏ i ∈ range n, (1 - a * t ^ i)

/-- `∏_{i<k} (c - t^i)`. -/
noncomputable def pn (t c : ℤ⟦X⟧) (k : ℕ) : ℤ⟦X⟧ := ∏ i ∈ range k, (c - t ^ i)

@[simp] lemma qpo_zero (t a : ℤ⟦X⟧) : qpo t a 0 = 1 := by simp [qpo]
lemma qpo_succ (t a : ℤ⟦X⟧) (n : ℕ) : qpo t a (n + 1) = qpo t a n * (1 - a * t ^ n) :=
  prod_range_succ _ _
@[simp] lemma pn_zero (t c : ℤ⟦X⟧) : pn t c 0 = 1 := by simp [pn]
lemma pn_succ (t c : ℤ⟦X⟧) (n : ℕ) : pn t c (n + 1) = pn t c n * (c - t ^ n) :=
  prod_range_succ _ _

lemma isUnit_qpo {t a : ℤ⟦X⟧} (ha : constantCoeff a = 0) (n : ℕ) : IsUnit (qpo t a n) := by
  rw [isUnit_iff_constantCoeff]
  unfold qpo
  rw [map_prod]
  have : ∀ i ∈ range n, constantCoeff (1 - a * t ^ i) = 1 := by
    intro i _; simp [ha]
  rw [prod_congr rfl this, prod_const_one]
  exact isUnit_one

lemma isUnit_one_sub {a : ℤ⟦X⟧} (ha : constantCoeff a = 0) : IsUnit (1 - a) := by
  rw [isUnit_iff_constantCoeff]; simp [ha]

section I1

variable {t : ℤ⟦X⟧} (ht : constantCoeff t = 0) (c : ℤ⟦X⟧)
include ht

/-- weight `w_0 = 1`, `w_r = 1 + t^r`. -/
noncomputable def wt (t : ℤ⟦X⟧) (r : ℕ) : ℤ⟦X⟧ := if r = 0 then 1 else 1 + t ^ r

/-- The summand of (I1). -/
noncomputable def fI1 (t c : ℤ⟦X⟧) (N r : ℕ) : ℤ⟦X⟧ :=
  wt t r * pn t c r * Ring.inverse (qpo t t (N - r) * qpo t t (N + r) * qpo t (t * c) r)

/-- The WZ certificate of (I1) (`G_N(0) = 0`). -/
noncomputable def gI1 (t c : ℤ⟦X⟧) (N r : ℕ) : ℤ⟦X⟧ :=
  if r = 0 then 0 else
    -((1 - c * t ^ r) * pn t c r) * Ring.inverse ((1 - t * t ^ N) * (1 - t * c * t ^ N) *
      qpo t t (N + 1 - r) * qpo t t (N + r) * qpo t (t * c) r)

omit ht in
lemma cc_t (ht : constantCoeff t = 0) : constantCoeff (t * c) = 0 := by simp [ht]

lemma unitA (N : ℕ) : IsUnit ((1 - t * t ^ N) * (1 - t * c * t ^ N)) :=
  (isUnit_one_sub (by simp [ht])).mul (isUnit_one_sub (by simp [ht]))

/-- WZ relation, `r = 0`. -/
lemma wzI1_zero (N : ℕ) :
    fI1 t c (N + 1) 0 = c * Ring.inverse ((1 - t * t ^ N) * (1 - t * c * t ^ N)) * fI1 t c N 0 +
      gI1 t c N 1 := by
  unfold fI1 gI1 wt
  simp only [ite_true, one_ne_zero, ite_false, Nat.sub_zero, add_zero, Nat.add_sub_cancel]
  simp only [pn_succ, pn_zero, qpo_zero, qpo_succ, mul_one, one_mul, pow_zero]
  set A := (1 - t * t ^ N) * (1 - t * c * t ^ N) with hAdef
  have hP : IsUnit (qpo t t N) := isUnit_qpo ht _
  have hU1 : IsUnit (1 - t * t ^ N : ℤ⟦X⟧) := isUnit_one_sub (by simp [ht])
  have hU2 : IsUnit (1 - t * c : ℤ⟦X⟧) := isUnit_one_sub (by simp [ht])
  set D := A * qpo t t N * qpo t t N * (1 - t * t ^ N) * (1 - t * t ^ N) * (1 - t * c) with hDdef
  have hD : IsUnit D := (((((unitA ht c N).mul hP).mul hP).mul hU1).mul hU1).mul hU2
  have i1 : Ring.inverse (qpo t t N * (1 - t * t ^ N) * (qpo t t N * (1 - t * t ^ N))) =
      (A * (1 - t * c)) * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
  have i2 : Ring.inverse (qpo t t N * qpo t t N) =
      (A * (1 - t * t ^ N) * (1 - t * t ^ N) * (1 - t * c)) * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
  have i3 : Ring.inverse (A * qpo t t N * (qpo t t N * (1 - t * t ^ N)) * (1 - t * c)) =
      (1 - t * t ^ N) * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
  have hA : A * Ring.inverse A = 1 := Ring.mul_inverse_cancel _ (unitA ht c N)
  rw [i1, i2, i3]
  linear_combination (-(c * ((1 - t * t ^ N) * (1 - t * t ^ N) * (1 - t * c)) *
    Ring.inverse D)) * hA

/-- WZ relation, `1 ≤ r ≤ N` (`r = s + 1`, `N = s + 1 + m`), in explicit form. -/
lemma wzI1_mid_core (s m : ℕ) :
    wt t (s + 1) * pn t c (s + 1) *
        Ring.inverse (qpo t t (m + 1) * qpo t t (2 * s + m + 3) * qpo t (t * c) (s + 1)) =
      c * Ring.inverse ((1 - t * t ^ (s + 1 + m)) * (1 - t * c * t ^ (s + 1 + m))) *
          (wt t (s + 1) * pn t c (s + 1) *
            Ring.inverse (qpo t t m * qpo t t (2 * s + m + 2) * qpo t (t * c) (s + 1))) +
        -((1 - c * t ^ (s + 2)) * pn t c (s + 2)) *
          Ring.inverse ((1 - t * t ^ (s + 1 + m)) * (1 - t * c * t ^ (s + 1 + m)) *
            qpo t t m * qpo t t (2 * s + m + 3) * qpo t (t * c) (s + 2)) -
        -((1 - c * t ^ (s + 1)) * pn t c (s + 1)) *
          Ring.inverse ((1 - t * t ^ (s + 1 + m)) * (1 - t * c * t ^ (s + 1 + m)) *
            qpo t t (m + 1) * qpo t t (2 * s + m + 2) * qpo t (t * c) (s + 1)) := by
  have hw : wt t (s + 1) = 1 + t ^ (s + 1) := by simp [wt]
  rw [hw, show 2 * s + m + 3 = (2 * s + m + 2) + 1 by ring, show s + 2 = (s + 1) + 1 by ring,
    qpo_succ t t m, qpo_succ t t (2 * s + m + 2), qpo_succ t (t * c) (s + 1), pn_succ t c (s + 1)]
  set A := (1 - t * t ^ (s + 1 + m)) * (1 - t * c * t ^ (s + 1 + m)) with hAdef
  set P1 := qpo t t m
  set P2 := qpo t t (2 * s + m + 2)
  set Q := qpo t (t * c) (s + 1)
  set u1 := (1 - t * t ^ m)
  set u2 := (1 - t * t ^ (2 * s + m + 2))
  set u3 := (1 - t * c * t ^ (s + 1))
  have hu1 : IsUnit u1 := isUnit_one_sub (by simp [ht])
  have hu2 : IsUnit u2 := isUnit_one_sub (by simp [ht])
  have hu3 : IsUnit u3 := isUnit_one_sub (by simp [ht])
  set D := A * P1 * P2 * u1 * u2 * Q * u3 with hDdef
  have hD : IsUnit D := ((((((unitA ht c (s + 1 + m)).mul (isUnit_qpo ht _)).mul
    (isUnit_qpo ht _)).mul hu1).mul hu2).mul (isUnit_qpo (cc_t c ht) _)).mul hu3
  have i1 : Ring.inverse (P1 * u1 * (P2 * u2) * Q) = (A * u3) * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
  have i2 : Ring.inverse (P1 * P2 * Q) = (A * u1 * u2 * u3) * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
  have i3 : Ring.inverse (A * P1 * (P2 * u2) * (Q * u3)) = u1 * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
  have i4 : Ring.inverse (A * (P1 * u1) * P2 * Q) = (u2 * u3) * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
  have hA : A * Ring.inverse A = 1 := Ring.mul_inverse_cancel _ (unitA ht c _)
  rw [i1, i2, i3, i4]
  linear_combination (-(c * ((1 + t ^ (s + 1)) * pn t c (s + 1)) * (u1 * u2 * u3) *
    Ring.inverse D)) * hA

/-- WZ relation, `r = N + 1`. -/
lemma wzI1_top (N : ℕ) : fI1 t c (N + 1) (N + 1) = -gI1 t c N (N + 1) := by
  unfold fI1 gI1
  have hw : wt t (N + 1) = 1 + t ^ (N + 1) := by simp [wt]
  rw [hw, if_neg (by omega), Nat.sub_self, qpo_zero, one_mul,
    mul_one, show N + 1 + (N + 1) = (N + N + 1) + 1 by ring, qpo_succ t t (N + N + 1)]
  set A := (1 - t * t ^ N) * (1 - t * c * t ^ N) with hAdef
  set P := qpo t t (N + N + 1)
  set Q := qpo t (t * c) (N + 1)
  set u := (1 - t * t ^ (N + N + 1))
  have hu : IsUnit u := isUnit_one_sub (by simp [ht])
  set D := A * P * Q * u with hDdef
  have hD : IsUnit D := (((unitA ht c N).mul (isUnit_qpo ht _)).mul (isUnit_qpo (cc_t c ht) _)).mul hu
  have i1 : Ring.inverse (P * u * Q) = A * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
  have i2 : Ring.inverse (A * qpo t t (N + (N + 1)) * Q) = u * Ring.inverse D := by
    apply inverse_eq_mul_inverse hD
    rw [hDdef, show N + (N + 1) = N + N + 1 by ring]
  rw [i1, i2]
  ring

/-- **(I1)**: the terminating very-well-poised `₆φ₅` sum with `a = 1` and one parameter `→ 0`. -/
theorem sixPhiFive_one (N : ℕ) :
    ∑ r ∈ range (N + 1), fI1 t c N r = c ^ N * Ring.inverse (qpo t t N * qpo t (t * c) N) := by
  induction N with
  | zero => simp [fI1, wt, Ring.inverse_one]
  | succ N ih =>
    set κ := c * Ring.inverse ((1 - t * t ^ N) * (1 - t * c * t ^ N)) with hκ
    have hrel : ∀ r ∈ range (N + 1),
        fI1 t c (N + 1) r = κ * fI1 t c N r + (gI1 t c N (r + 1) - gI1 t c N r) := by
      intro r hr
      rw [mem_range] at hr
      rcases r with _ | s
      · have g0 : gI1 t c N 0 = 0 := by simp [gI1]
        show fI1 t c (N + 1) 0 = κ * fI1 t c N 0 + (gI1 t c N 1 - gI1 t c N 0)
        rw [g0, sub_zero, wzI1_zero ht c N]
      · obtain ⟨m, rfl⟩ : ∃ m, N = s + 1 + m := ⟨N - (s + 1), by omega⟩
        have := wzI1_mid_core ht c s m
        unfold fI1 gI1
        rw [if_neg (by omega), if_neg (by omega),
          show s + 1 + m + 1 - (s + 1) = m + 1 by omega,
          show s + 1 + m + 1 + (s + 1) = 2 * s + m + 3 by ring,
          show s + 1 + m - (s + 1) = m by omega,
          show s + 1 + m + (s + 1) = 2 * s + m + 2 by ring,
          show s + 1 + m + 1 - (s + 1 + 1) = m by omega,
          show s + 1 + m + (s + 1 + 1) = 2 * s + m + 3 by ring,
          show s + 1 + 1 = s + 2 by ring]
        rw [this]
        ring
    rw [sum_range_succ, sum_congr rfl hrel, sum_add_distrib, ← mul_sum, sum_range_sub,
      wzI1_top ht c N, ih]
    have g0 : gI1 t c N 0 = 0 := by simp [gI1]
    rw [g0]
    have hP : IsUnit (qpo t t N) := isUnit_qpo ht _
    have hQ : IsUnit (qpo t (t * c) N) := isUnit_qpo (cc_t c ht) _
    have hD : IsUnit (qpo t t N * qpo t (t * c) N * ((1 - t * t ^ N) * (1 - t * c * t ^ N))) :=
      (hP.mul hQ).mul (unitA ht c N)
    rw [qpo_succ, qpo_succ, hκ]
    have e : qpo t t N * (1 - t * t ^ N) * (qpo t (t * c) N * (1 - t * c * t ^ N)) =
        qpo t t N * qpo t (t * c) N * ((1 - t * t ^ N) * (1 - t * c * t ^ N)) := by ring
    rw [e, Ring.mul_inverse_rev (qpo t t N * qpo t (t * c) N), pow_succ]
    ring

end I1

end QSeries
end Ramanujan
