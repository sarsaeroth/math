import TadpoleB3

/-!
# The q-Chu–Vandermonde sum (finite)

For `t, a` with zero constant term and `n ≤ m`:
`∑_{k ≤ n} a^k t^{k²-k} / ((t;t)_k (a;t)_k (t;t)_{m-k} (t;t)_{n-k}) = (a;t)_{m+n}/((a;t)_m(a;t)_n(t;t)_m(t;t)_n)`
(`qChuVandermonde`), proved by a first-order WZ recurrence in `n` (certificate: `work/lean_scratch/qcv.py`).
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

section QCV

variable {t a : ℤ⟦X⟧} (ht : constantCoeff t = 0) (ha : constantCoeff a = 0)
include ht ha

noncomputable def cvT (t a : ℤ⟦X⟧) (m n k : ℕ) : ℤ⟦X⟧ :=
  a ^ k * t ^ (2 * tri k) *
    Ring.inverse (qpo t t k * qpo t a k * qpo t t (m - k) * qpo t t (n - k))

noncomputable def cvG (t a : ℤ⟦X⟧) (m n k : ℕ) : ℤ⟦X⟧ :=
  -(t ^ (n + 1 - k) * (1 - t ^ k) * (1 - a * t ^ (k - 1)) * a ^ k * t ^ (2 * tri k)) *
    Ring.inverse (qpo t t k * qpo t a k * qpo t t (m - k) * qpo t t (n + 1 - k) *
      ((1 - a * t ^ n) * (1 - t * t ^ n)))

lemma cv_mid (s l r : ℕ) :
    cvT t a (s + l + r + 2) (s + 1 + l + 1) (s + 1) =
      (1 - a * t ^ (s + l + r + 2 + (s + 1 + l))) *
          Ring.inverse ((1 - a * t ^ (s + 1 + l)) * (1 - t * t ^ (s + 1 + l))) *
          cvT t a (s + l + r + 2) (s + 1 + l) (s + 1) +
        (cvG t a (s + l + r + 2) (s + 1 + l) (s + 1 + 1) - cvG t a (s + l + r + 2) (s + 1 + l) (s + 1)) := by
  unfold cvT cvG
  rw [show s + l + r + 2 - (s + 1) = (l + r) + 1 by omega, show s + 1 + l + 1 - (s + 1) = l + 1 by omega,
    show s + 1 + l - (s + 1) = l by omega, show s + l + r + 2 - (s + 1 + 1) = l + r by omega,
    show s + 1 + l + 1 - (s + 1 + 1) = l by omega, show s + 1 + 1 - 1 = s + 1 by omega,
    show s + 1 - 1 = s by omega, qpo_succ t t (l + r), qpo_succ t t l, qpo_succ t t (s + 1),
    qpo_succ t a (s + 1), tri_succ (s + 1)]
  set A := (1 - a * t ^ (s + 1 + l)) * (1 - t * t ^ (s + 1 + l)) with hAdef
  set P1 := qpo t t (s + 1)
  set Pa := qpo t a (s + 1)
  set P2 := qpo t t (l + r)
  set P3 := qpo t t l
  set u1 := 1 - t * t ^ (l + r)
  set u2 := 1 - t * t ^ l
  have hA : IsUnit A := (isUnit_one_sub (by simp [ha])).mul (isUnit_one_sub (by simp [ht]))
  have h1 : IsUnit P1 := isUnit_qpo ht _
  have h2 : IsUnit Pa := isUnit_qpo ha _
  have h3 : IsUnit P2 := isUnit_qpo ht _
  have h4 : IsUnit P3 := isUnit_qpo ht _
  have hu1 : IsUnit u1 := isUnit_one_sub (by simp [ht])
  have hu2 : IsUnit u2 := isUnit_one_sub (by simp [ht])
  set D := P1 * Pa * P2 * u1 * P3 * u2 * A with hDdef
  have hD : IsUnit D := (((((h1.mul h2).mul h3).mul hu1).mul h4).mul hu2).mul hA
  have i1 : Ring.inverse (P1 * Pa * (P2 * u1) * (P3 * u2)) = A * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
  have i2 : Ring.inverse (P1 * Pa * (P2 * u1) * P3) = (u2 * A) * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
  have i3 : Ring.inverse (P1 * (1 - t * t ^ (s + 1)) * (Pa * (1 - a * t ^ (s + 1))) * P2 * P3 * A) =
      (u1 * u2) * Ring.inverse ((1 - t * t ^ (s + 1)) * (1 - a * t ^ (s + 1)) * D) := by
    apply inverse_eq_mul_inverse (((isUnit_one_sub (by simp [ht])).mul
      (isUnit_one_sub (by simp [ha]))).mul hD)
    rw [hDdef]; ring
  have i4 : Ring.inverse (P1 * Pa * (P2 * u1) * (P3 * u2) * A) = Ring.inverse D := by
    congr 1; rw [hDdef]; ring
  have hv : IsUnit ((1 - t * t ^ (s + 1)) * (1 - a * t ^ (s + 1))) :=
    (isUnit_one_sub (by simp [ht])).mul (isUnit_one_sub (by simp [ha]))
  have i5 : Ring.inverse ((1 - t * t ^ (s + 1)) * (1 - a * t ^ (s + 1)) * D) =
      Ring.inverse ((1 - t * t ^ (s + 1)) * (1 - a * t ^ (s + 1))) * Ring.inverse D := by
    rw [Ring.mul_inverse_rev]; ring
  have hvi : (1 - t * t ^ (s + 1)) * (1 - a * t ^ (s + 1)) *
      Ring.inverse ((1 - t * t ^ (s + 1)) * (1 - a * t ^ (s + 1))) = 1 :=
    Ring.mul_inverse_cancel _ hv
  have hAi : A * Ring.inverse A = 1 := Ring.mul_inverse_cancel _ hA
  rw [i1, i2, i3, i4, i5]
  linear_combination (-(a ^ (s + 1) * t ^ (2 * tri (s + 1)) * Ring.inverse D *
      (1 - a * t ^ (s + l + r + 2 + (s + 1 + l))) * u2)) * hAi +
    (a ^ (s + 1) * t ^ (2 * tri (s + 1)) * Ring.inverse D * a * t ^ (2 * s + 2) * t ^ l * u1 * u2) * hvi

omit ht ha in
lemma cv_G0 (m n : ℕ) : cvG t a m n 0 = 0 := by simp [cvG]

lemma cv_zero (l r : ℕ) :
    cvT t a (l + r + 1) (l + 1) 0 =
      (1 - a * t ^ (l + r + 1 + l)) * Ring.inverse ((1 - a * t ^ l) * (1 - t * t ^ l)) *
          cvT t a (l + r + 1) l 0 +
        (cvG t a (l + r + 1) l (0 + 1) - cvG t a (l + r + 1) l 0) := by
  rw [cv_G0]
  unfold cvT cvG
  simp only [Nat.sub_zero, zero_add, pow_zero, mul_one, one_mul, qpo_zero, tri, range_zero,
    sum_empty, Nat.add_sub_cancel, sub_zero, pow_one, sum_range_one]
  rw [qpo_succ t t (l + r), qpo_succ t t l]
  simp only [qpo, range_one, prod_singleton, pow_zero, mul_one]
  set A := (1 - a * t ^ l) * (1 - t * t ^ l) with hAdef
  set P2 := ∏ i ∈ range (l + r), (1 - t * t ^ i)
  set P3 := ∏ i ∈ range l, (1 - t * t ^ i)
  set um := 1 - t * t ^ (l + r)
  set un := 1 - t * t ^ l
  have hA : IsUnit A := (isUnit_one_sub (by simp [ha])).mul (isUnit_one_sub (by simp [ht]))
  have h3 : IsUnit P2 := isUnit_qpo (a := t) ht _
  have h4 : IsUnit P3 := isUnit_qpo (a := t) ht _
  have hum : IsUnit um := isUnit_one_sub (by simp [ht])
  have hun : IsUnit un := isUnit_one_sub (by simp [ht])
  have ht1 : IsUnit (1 - t) := isUnit_one_sub ht
  have ha1 : IsUnit (1 - a) := isUnit_one_sub ha
  set D := P2 * um * P3 * un * A * ((1 - t) * (1 - a)) with hDdef
  have hD : IsUnit D := (((((h3.mul hum).mul h4).mul hun).mul hA).mul (ht1.mul ha1))
  have i1 : Ring.inverse (P2 * um * (P3 * un)) = (A * ((1 - t) * (1 - a))) * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
  have i2 : Ring.inverse (P2 * um * P3) = (un * A * ((1 - t) * (1 - a))) * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
  have i3 : Ring.inverse ((1 - t) * (1 - a) * P2 * P3 * A) = (um * un) * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
  have hAi : A * Ring.inverse A = 1 := Ring.mul_inverse_cancel _ hA
  rw [i1, i2, i3]
  linear_combination (-((1 - a * t ^ (l + r + 1 + l)) * un * ((1 - t) * (1 - a)) * Ring.inverse D)) * hAi

lemma cv_top (n r : ℕ) : cvT t a (n + 1 + r) (n + 1) (n + 1) = -cvG t a (n + 1 + r) n (n + 1) := by
  unfold cvT cvG
  rw [Nat.sub_self, Nat.add_sub_cancel, pow_zero, one_mul,
    qpo_zero, mul_one]
  set A := (1 - a * t ^ n) * (1 - t * t ^ n) with hAdef
  set P1 := qpo t t (n + 1)
  set Pa := qpo t a (n + 1)
  set P2 := qpo t t (n + 1 + r - (n + 1))
  have h1 : IsUnit P1 := isUnit_qpo ht _
  have h2 : IsUnit Pa := isUnit_qpo ha _
  have h3 : IsUnit P2 := isUnit_qpo ht _
  have hA : IsUnit A := (isUnit_one_sub (by simp [ha])).mul (isUnit_one_sub (by simp [ht]))
  set D := P1 * Pa * P2 * A with hDdef
  have hD : IsUnit D := ((h1.mul h2).mul h3).mul hA
  have i1 : Ring.inverse (P1 * Pa * P2) = A * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef])
  have i2 : Ring.inverse (P1 * Pa * P2 * A) = Ring.inverse D := by rw [hDdef]
  rw [i1, i2, hAdef]
  ring

/-- **q-Chu–Vandermonde** (finite), for `n ≤ m`. -/
theorem qChuVandermonde (m : ℕ) : ∀ n, n ≤ m →
    ∑ k ∈ range (n + 1), cvT t a m n k =
      qpo t a (m + n) * Ring.inverse (qpo t a m * qpo t a n * qpo t t m * qpo t t n) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [zero_add, range_one, sum_singleton, cvT, pow_zero, mul_one, one_mul, qpo_zero,
      Nat.sub_zero, add_zero, tri]
    simp only [range_zero, sum_empty, mul_zero, pow_zero, one_mul, mul_one]
    have hP : IsUnit (qpo t a m) := isUnit_qpo ha _
    rw [Ring.mul_inverse_rev]
    linear_combination (-Ring.inverse (qpo t t m)) * Ring.mul_inverse_cancel _ hP
  | succ n ih =>
    intro hn
    obtain ⟨r, rfl⟩ : ∃ r, m = n + 1 + r := ⟨m - (n + 1), by omega⟩
    set κ := (1 - a * t ^ (n + 1 + r + n)) * Ring.inverse ((1 - a * t ^ n) * (1 - t * t ^ n)) with hκ
    have hrel : ∀ k ∈ range (n + 1), cvT t a (n + 1 + r) (n + 1) k =
        κ * cvT t a (n + 1 + r) n k + (cvG t a (n + 1 + r) n (k + 1) - cvG t a (n + 1 + r) n k) := by
      intro k hk
      rw [mem_range] at hk
      rcases k with _ | s
      · have := cv_zero ht ha n r
        rw [show n + r + 1 = n + 1 + r by ring] at this
        exact this
      · obtain ⟨l, rfl⟩ : ∃ l, n = s + 1 + l := ⟨n - (s + 1), by omega⟩
        have := cv_mid ht ha s l r
        rw [show s + l + r + 2 = s + 1 + l + 1 + r by ring] at this
        exact this
    rw [sum_range_succ, sum_congr rfl hrel, sum_add_distrib, ← mul_sum, sum_range_sub,
      ih (by omega), cv_G0, cv_top ht ha n r, hκ]
    have hA1 : IsUnit (qpo t a (n + 1 + r)) := isUnit_qpo ha _
    have hA2 : IsUnit (qpo t a n) := isUnit_qpo ha _
    have hT1 : IsUnit (qpo t t (n + 1 + r)) := isUnit_qpo ht _
    have hT2 : IsUnit (qpo t t n) := isUnit_qpo ht _
    have hB : IsUnit ((1 - a * t ^ n) * (1 - t * t ^ n)) :=
      (isUnit_one_sub (by simp [ha])).mul (isUnit_one_sub (by simp [ht]))
    rw [show n + 1 + r + (n + 1) = (n + 1 + r + n) + 1 by ring, qpo_succ t a (n + 1 + r + n),
      qpo_succ t a n, qpo_succ t t n]
    have e : qpo t a (n + 1 + r) * (qpo t a n * (1 - a * t ^ n)) * qpo t t (n + 1 + r) *
        (qpo t t n * (1 - t * t ^ n)) = (qpo t a (n + 1 + r) * qpo t a n * qpo t t (n + 1 + r) *
          qpo t t n) * ((1 - a * t ^ n) * (1 - t * t ^ n)) := by ring
    rw [e, Ring.mul_inverse_rev (qpo t a (n + 1 + r) * qpo t a n * qpo t t (n + 1 + r) * qpo t t n)]
    ring

end QCV

end QSeries
end Ramanujan
