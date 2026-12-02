import PairP2

/-!
# The terminating very-well-poised `₆φ₅` sum with `a = t`, and the base pair (P3)

* **(I3)** (`sixPhiFive_t`): `∑_{k=0}^{N} (1 - t^{2k+1}) ∏_{i<k}(c - t^i) / ((t;t)_{N-k}(t;t)_{N+k+1}(t²c;t)_k)
  = c^N/((t;t)_N(t²c;t)_N)`. WZ certificate found with sympy (`work/lean_scratch/p3gos.py`).
* **(P3)** (`pairP3`): relative to `a = x = t²`, `β_n = (-1)^n t^{n²}/((x²;x²)_n(-t³;x)_n)`,
  `α_n = (-1)^n t^{n(n-1)/2}(1 - t^{2n+1})/(1 - t)`.
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

section I3

variable {t : ℤ⟦X⟧} (ht : constantCoeff t = 0) (c : ℤ⟦X⟧)
include ht

noncomputable def fI3 (t c : ℤ⟦X⟧) (N k : ℕ) : ℤ⟦X⟧ :=
  (1 - t * t ^ (2 * k)) * pn t c k *
    Ring.inverse (qpo t t (N - k) * qpo t t (N + k + 1) * qpo t (t ^ 2 * c) k)

noncomputable def gI3 (t c : ℤ⟦X⟧) (N k : ℕ) : ℤ⟦X⟧ :=
  -((1 - t ^ k) * (1 - c * t ^ (k + 1)) * pn t c k) *
    Ring.inverse ((1 - t * t ^ N) * (1 - t ^ 2 * c * t ^ N) *
      qpo t t (N + 1 - k) * qpo t t (N + k + 1) * qpo t (t ^ 2 * c) k)

omit ht in
lemma cc_t2 (ht : constantCoeff t = 0) : constantCoeff (t ^ 2 * c) = 0 := by simp [ht]

lemma unitA3 (N : ℕ) : IsUnit ((1 - t * t ^ N) * (1 - t ^ 2 * c * t ^ N)) :=
  (isUnit_one_sub (by simp [ht])).mul (isUnit_one_sub (by simp [ht]))

lemma wzI3_core (k m : ℕ) :
    (1 - t * t ^ (2 * k)) * pn t c k *
        Ring.inverse (qpo t t (m + 1) * qpo t t (2 * k + m + 2) * qpo t (t ^ 2 * c) k) =
      c * Ring.inverse ((1 - t * t ^ (k + m)) * (1 - t ^ 2 * c * t ^ (k + m))) *
          ((1 - t * t ^ (2 * k)) * pn t c k *
            Ring.inverse (qpo t t m * qpo t t (2 * k + m + 1) * qpo t (t ^ 2 * c) k)) +
        (-((1 - t ^ (k + 1)) * (1 - c * t ^ (k + 1 + 1)) * pn t c (k + 1)) *
          Ring.inverse ((1 - t * t ^ (k + m)) * (1 - t ^ 2 * c * t ^ (k + m)) *
            qpo t t m * qpo t t (2 * k + m + 2) * qpo t (t ^ 2 * c) (k + 1)) -
        -((1 - t ^ k) * (1 - c * t ^ (k + 1)) * pn t c k) *
          Ring.inverse ((1 - t * t ^ (k + m)) * (1 - t ^ 2 * c * t ^ (k + m)) *
            qpo t t (m + 1) * qpo t t (2 * k + m + 1) * qpo t (t ^ 2 * c) k)) := by
  rw [show 2 * k + m + 2 = (2 * k + m + 1) + 1 by ring, qpo_succ t t m,
    qpo_succ t t (2 * k + m + 1), qpo_succ t (t ^ 2 * c) k, pn_succ t c k]
  set A := (1 - t * t ^ (k + m)) * (1 - t ^ 2 * c * t ^ (k + m)) with hAdef
  set P1 := qpo t t m
  set P2 := qpo t t (2 * k + m + 1)
  set Q := qpo t (t ^ 2 * c) k
  set u1 := (1 - t * t ^ m)
  set u2 := (1 - t * t ^ (2 * k + m + 1))
  set u3 := (1 - t ^ 2 * c * t ^ k)
  have hu1 : IsUnit u1 := isUnit_one_sub (by simp [ht])
  have hu2 : IsUnit u2 := isUnit_one_sub (by simp [ht])
  have hu3 : IsUnit u3 := isUnit_one_sub (by simp [ht])
  set D := A * P1 * P2 * u1 * u2 * Q * u3 with hDdef
  have hD : IsUnit D := ((((((unitA3 ht c (k + m)).mul (isUnit_qpo ht _)).mul
    (isUnit_qpo ht _)).mul hu1).mul hu2).mul (isUnit_qpo (cc_t2 c ht) _)).mul hu3
  have i1 : Ring.inverse (P1 * u1 * (P2 * u2) * Q) = (A * u3) * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
  have i2 : Ring.inverse (P1 * P2 * Q) = (A * u1 * u2 * u3) * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
  have i3 : Ring.inverse (A * P1 * (P2 * u2) * (Q * u3)) = u1 * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
  have i4 : Ring.inverse (A * (P1 * u1) * P2 * Q) = (u2 * u3) * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
  have hA : A * Ring.inverse A = 1 := Ring.mul_inverse_cancel _ (unitA3 ht c _)
  rw [i1, i2, i3, i4]
  linear_combination (-(c * ((1 - t * t ^ (2 * k)) * pn t c k) * (u1 * u2 * u3) *
    Ring.inverse D)) * hA

lemma wzI3_top (N : ℕ) : fI3 t c (N + 1) (N + 1) = -gI3 t c N (N + 1) := by
  unfold fI3 gI3
  rw [Nat.sub_self, qpo_zero, one_mul, mul_one,
    show N + 1 + (N + 1) + 1 = (N + (N + 1) + 1) + 1 by ring, qpo_succ t t (N + (N + 1) + 1)]
  set A := (1 - t * t ^ N) * (1 - t ^ 2 * c * t ^ N) with hAdef
  set P := qpo t t (N + (N + 1) + 1)
  set Q := qpo t (t ^ 2 * c) (N + 1)
  set u := (1 - t * t ^ (N + (N + 1) + 1)) with hudef
  have hu : IsUnit u := isUnit_one_sub (by simp [ht])
  set D := A * P * Q * u with hDdef
  have hD : IsUnit D :=
    (((unitA3 ht c N).mul (isUnit_qpo ht _)).mul (isUnit_qpo (cc_t2 c ht) _)).mul hu
  have i1 : Ring.inverse (P * u * Q) = A * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
  have i2 : Ring.inverse (A * P * Q) = u * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef])
  rw [i1, i2, hAdef, hudef]
  ring

/-- **(I3)**: the terminating very-well-poised `₆φ₅` sum with `a = t` and one parameter `→ 0`. -/
theorem sixPhiFive_t (N : ℕ) :
    ∑ k ∈ range (N + 1), fI3 t c N k = c ^ N * Ring.inverse (qpo t t N * qpo t (t ^ 2 * c) N) := by
  induction N with
  | zero =>
    simp [fI3, qpo, Ring.inverse_one]
    exact Ring.mul_inverse_cancel _ (isUnit_one_sub ht)
  | succ N ih =>
    set κ := c * Ring.inverse ((1 - t * t ^ N) * (1 - t ^ 2 * c * t ^ N)) with hκ
    have hrel : ∀ k ∈ range (N + 1),
        fI3 t c (N + 1) k = κ * fI3 t c N k + (gI3 t c N (k + 1) - gI3 t c N k) := by
      intro k hk
      rw [mem_range] at hk
      obtain ⟨m, rfl⟩ : ∃ m, N = k + m := ⟨N - k, by omega⟩
      have := wzI3_core ht c k m
      unfold fI3 gI3
      rw [show k + m + 1 - k = m + 1 by omega, show k + m + 1 + k + 1 = 2 * k + m + 2 by ring,
        show k + m - k = m by omega, show k + m + k + 1 = 2 * k + m + 1 by ring,
        show k + m + 1 - (k + 1) = m by omega, show k + m + (k + 1) + 1 = 2 * k + m + 2 by ring]
      rw [this]
    have g0 : gI3 t c N 0 = 0 := by simp [gI3]
    rw [sum_range_succ, sum_congr rfl hrel, sum_add_distrib, ← mul_sum, sum_range_sub,
      wzI3_top ht c N, ih, g0]
    have hP : IsUnit (qpo t t N) := isUnit_qpo ht _
    have hQ : IsUnit (qpo t (t ^ 2 * c) N) := isUnit_qpo (cc_t2 c ht) _
    rw [qpo_succ, qpo_succ, hκ]
    have e : qpo t t N * (1 - t * t ^ N) * (qpo t (t ^ 2 * c) N * (1 - t ^ 2 * c * t ^ N)) =
        qpo t t N * qpo t (t ^ 2 * c) N * ((1 - t * t ^ N) * (1 - t ^ 2 * c * t ^ N)) := by ring
    rw [e, Ring.mul_inverse_rev (qpo t t N * qpo t (t ^ 2 * c) N), pow_succ]
    ring

end I3

/-- `(-t;t)_{2n+1} = (1 + t)(-t³;x)_n(-x;x)_n`. -/
lemma qpo_neg_odd {t : ℤ⟦X⟧} (ht2 : t ^ 2 = X ^ 2) (n : ℕ) :
    qpo t (-t) (2 * n + 1) = (1 + t) * qpo (t ^ 2) (-t ^ 3) n * fp 1 2 2 n := by
  induction n with
  | zero => simp [qpo]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, qpo_succ, qpo_succ, ih, qpo_succ, fp_succ]
    have h : t ^ (2 * n + 1) * t = X ^ (2 + 2 * n) := by
      rw [show 2 + 2 * n = 2 * (n + 1) by ring, pow_mul, ← ht2, ← pow_mul]; ring
    have h2 : (t ^ 2) ^ n = t ^ (2 * n) := by rw [← pow_mul]
    rw [h2]
    linear_combination ((1 + t) * qpo (t ^ 2) (-t ^ 3) n * fp 1 2 2 n * (1 + t * t ^ (2 * n + 1 + 1))) * h

/-- `α^{(3)}_n = (-1)^n t^{n(n-1)/2}(1 - t^{2n+1})/(1 - t)`. -/
noncomputable def alphaP3 (t : ℤ⟦X⟧) (n : ℕ) : ℤ⟦X⟧ :=
  (-1) ^ n * t ^ tri n * (1 - t * t ^ (2 * n)) * Ring.inverse (1 - t)

/-- `β^{(3)}_n = (-1)^n t^{n²}/((x²;x²)_n(-t³;x)_n)`. -/
noncomputable def betaP3 (t : ℤ⟦X⟧) (n : ℕ) : ℤ⟦X⟧ :=
  (-1) ^ n * t ^ (n ^ 2) * Ring.inverse (fp (-1) 4 4 n * qpo (t ^ 2) (-t ^ 3) n)

/-- **Base pair (P3)**, relative to `x = X²` in base `x`, for `t = ±X`. -/
theorem pairP3 {t : ℤ⟦X⟧} (ht2 : t ^ 2 = X ^ 2) : IsBaileyPair 2 2 (alphaP3 t) (betaP3 t) := by
  have ht : constantCoeff t = 0 := by
    have := congrArg constantCoeff ht2
    simp at this
    exact this
  intro n
  have hI := sixPhiFive_t ht (-t ^ n) n
  set M := qpo t (-t) n with hM
  set M1 := qpo t (-t) (n + 1) with hM1
  have hMu : IsUnit M := isUnit_qpo (by simp [ht]) _
  have hM1u : IsUnit M1 := isUnit_qpo (by simp [ht]) _
  have hX : IsUnit (1 + -1 * X ^ 2 : ℤ⟦X⟧) := isUnit_one_add_X_pow (-1) (by norm_num)
  have ht1 : IsUnit (1 - t) := isUnit_one_sub ht
  set K := (1 - t) * M * M1 * Ring.inverse (1 + -1 * X ^ 2) with hK
  have hKu : IsUnit K := ((ht1.mul hMu).mul hM1u).mul hX.ringInverse
  have hu2 : (1 + -1 * X ^ 2 : ℤ⟦X⟧) = (1 - t) * (1 + t) := by rw [← ht2]; ring
  have huinv : (1 + -1 * X ^ 2 : ℤ⟦X⟧) * Ring.inverse (1 + -1 * X ^ 2) = 1 :=
    Ring.mul_inverse_cancel _ hX
  have h1t : Ring.inverse (1 - t) * (1 - t) = 1 := Ring.inverse_mul_cancel _ ht1
  have hterm : ∀ k ∈ range (n + 1), fI3 t (-t ^ n) n k = alphaP3 t k * bKer 2 2 n k * K := by
    intro k hk
    rw [mem_range] at hk
    obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
    unfold fI3 alphaP3 bKer
    rw [show m + k - k = m by omega, fp22_eq ht2 m]
    have hQ : qpo t (t ^ 2 * -t ^ (m + k)) k = qpo t (-t * t ^ (m + k + 1)) k := by
      congr 1; ring
    rw [hQ]
    have hpn := pn_neg t m k
    have h1 := fp_succ' (-1) 2 2 (m + k + k)
    rw [fp22_eq ht2, show m + k + k + 1 = (m + k + 1) + k by ring, qpo_add t (-t) (m + k + 1) k,
      ← hM1] at h1
    set A := qpo t t m
    set B := qpo t (-t) m
    set C := qpo t t (m + k + 1 + k)
    set E := qpo t (-t * t ^ (m + k + 1)) k
    set Fq := fp (-1) (2 + 2) 2 (m + k + k)
    set u := (1 + -1 * X ^ 2 : ℤ⟦X⟧)
    have hA : IsUnit A := isUnit_qpo ht _
    have hB : IsUnit B := isUnit_qpo (by simp [ht]) _
    have hC : IsUnit C := isUnit_qpo ht _
    have hE : IsUnit E := isUnit_qpo (by simp [ht]) _
    set D := A * B * C * M1 * E * (1 - t) with hDdef
    have hD : IsUnit D := ((((hA.mul hB).mul hC).mul hM1u).mul hE).mul ht1
    have i1 : Ring.inverse (A * qpo t t (m + k + k + 1) * E) = (B * M1 * (1 - t)) * Ring.inverse D := by
      rw [show m + k + k + 1 = m + k + 1 + k by ring]
      exact inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
    have i2 : Ring.inverse (A * B * Fq) = (u * (1 - t)) * Ring.inverse D := by
      apply inverse_eq_mul_inverse hD
      rw [hDdef]
      linear_combination (A * B * (1 - t)) * h1
    rw [i1, i2, hK]
    linear_combination ((1 - t * t ^ (2 * k)) * M1 * (1 - t) * Ring.inverse D) * hpn -
      ((-1) ^ k * t ^ tri k * (1 - t * t ^ (2 * k)) * (1 - t) * M * M1 * Ring.inverse D) * h1t -
      ((-1) ^ k * t ^ tri k * (1 - t * t ^ (2 * k)) * (1 - t) * M * M1 * Ring.inverse D *
        (Ring.inverse (1 - t) * (1 - t))) * huinv
  have hβ : betaP3 t n * K = (-t ^ n) ^ n * Ring.inverse (qpo t t n * qpo t (t ^ 2 * -t ^ n) n) := by
    unfold betaP3
    have hQ : qpo t (t ^ 2 * -t ^ n) n = qpo t (-t * t ^ (n + 1)) n := by congr 1; ring
    rw [hQ]
    have h44 : fp (-1) 2 2 n * fp 1 2 2 n = fp (-1) 4 4 n := by
      unfold fp; rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ ↦ by ring
    have hodd := qpo_neg_odd ht2 n
    rw [show 2 * n + 1 = (n + 1) + n by ring, qpo_add, ← hM1] at hodd
    have h22 := fp22_eq ht2 n
    rw [← hM] at h22
    set P := qpo t t n
    set E := qpo t (-t * t ^ (n + 1)) n
    set F := qpo (t ^ 2) (-t ^ 3) n
    set G := fp 1 2 2 n
    set u := (1 + -1 * X ^ 2 : ℤ⟦X⟧)
    have hP : IsUnit P := isUnit_qpo ht _
    have hE : IsUnit E := isUnit_qpo (by simp [ht]) _
    have hF : IsUnit F := isUnit_qpo (by simp [ht]) _
    have hG : IsUnit G := isUnit_fp _ (by norm_num) _ _
    set D := P * M * G * F * u * E with hDdef
    have hD : IsUnit D := (((((hP.mul hMu).mul hG).mul hF).mul hX).mul hE)
    have i1 : Ring.inverse (fp (-1) 4 4 n * F) = (u * E) * Ring.inverse D := by
      apply inverse_eq_mul_inverse hD
      rw [← h44, h22, hDdef]; ring
    have i2 : Ring.inverse (P * E) = (M * G * F * u) * Ring.inverse D :=
      inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
    have hn : (-t ^ n) ^ n = (-1) ^ n * t ^ (n * n) := by rw [neg_pow, ← pow_mul]
    rw [i1, i2, hn, sq n, hK]
    linear_combination ((-1) ^ n * t ^ (n * n) * M * Ring.inverse D * (1 - t) * E * M1) * huinv +
      ((-1) ^ n * t ^ (n * n) * M * Ring.inverse D * (1 - t)) * hodd -
      ((-1) ^ n * t ^ (n * n) * M * Ring.inverse D * G * F) * hu2
  have hsum : (∑ k ∈ range (n + 1), alphaP3 t k * bKer 2 2 n k) * K = betaP3 t n * K := by
    rw [sum_mul, ← sum_congr rfl hterm, hI, hβ]
  have hKinv : K * Ring.inverse K = 1 := Ring.mul_inverse_cancel _ hKu
  linear_combination (-Ring.inverse K) * hsum + (-(betaP3 t n - ∑ k ∈ range (n + 1),
    alphaP3 t k * bKer 2 2 n k)) * hKinv

end QSeries
end Ramanujan
