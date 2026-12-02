import BasePairs

/-!
# The base Bailey pair (P2)

For `t` with `t² = X²` (so `t = ±X`), base `x = t² = X²`, relative to `a = 1`:
`β_n = (-1)^n t^{n²}/((x²;x²)_n (-t;x)_n)`, `α_0 = 1`, `α_r = (-1)^r t^{r(r-1)/2}(1 + t^r)`
(`pairP2`). It is (I1) at `c = -t^n`, `N = n`.
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

lemma qpo_add (t a : ℤ⟦X⟧) (m n : ℕ) : qpo t a (m + n) = qpo t a m * qpo t (a * t ^ m) n := by
  unfold qpo
  rw [prod_range_add]
  congr 1
  exact prod_congr rfl fun i _ ↦ by ring

lemma pn_shift (t c : ℤ⟦X⟧) (r : ℕ) :
    ∏ i ∈ range r, (t * c - t ^ (i + 1)) = t ^ r * pn t c r := by
  induction r with
  | zero => simp
  | succ r ih => rw [prod_range_succ, ih, pn_succ]; ring

lemma pn_neg (t : ℤ⟦X⟧) (m r : ℕ) :
    pn t (-t ^ (m + r)) r * qpo t (-t) m = (-1) ^ r * t ^ tri r * qpo t (-t) (m + r) := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    have hs : pn t (-t ^ (m + (r + 1))) (r + 1) =
        (-t ^ (m + (r + 1)) - 1) * (t ^ r * pn t (-t ^ (m + r)) r) := by
      show ∏ i ∈ range (r + 1), (-t ^ (m + (r + 1)) - t ^ i) = _
      rw [prod_range_succ', show (∏ k ∈ range r, (-t ^ (m + (r + 1)) - t ^ (k + 1))) =
        ∏ k ∈ range r, (t * (-t ^ (m + r)) - t ^ (k + 1)) from
          prod_congr rfl (fun i _ ↦ by ring), pn_shift]
      ring
    rw [hs, show (-1 : ℤ⟦X⟧) ^ (r + 1) * t ^ tri (r + 1) * qpo t (-t) (m + (r + 1)) =
      (-1) ^ (r + 1) * t ^ (tri r + r) * (qpo t (-t) (m + r) * (1 - -t * t ^ (m + r))) by
        rw [tri_succ, show m + (r + 1) = m + r + 1 by ring, qpo_succ]]
    linear_combination (-(1 + t ^ (m + r + 1)) * t ^ r) * ih m

/-- `(x;x)_m = (t;t)_m (-t;t)_m` for `x = t² = X²`. -/
lemma fp22_eq {t : ℤ⟦X⟧} (ht2 : t ^ 2 = X ^ 2) (m : ℕ) :
    fp (-1) 2 2 m = qpo t t m * qpo t (-t) m := by
  unfold fp qpo
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [show (X : ℤ⟦X⟧) ^ (2 + 2 * i) = (X ^ 2) ^ (i + 1) by ring, ← ht2]
  ring

/-- `(-t;t)_{2n} = (-t;x)_n (-x;x)_n`. -/
lemma qpo_neg_two {t : ℤ⟦X⟧} (ht2 : t ^ 2 = X ^ 2) (n : ℕ) :
    qpo t (-t) (2 * n) = qpo (t ^ 2) (-t) n * fp 1 2 2 n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, qpo_succ, qpo_succ, ih, qpo_succ, fp_succ]
    have h : t ^ (2 * n + 1) * t = X ^ (2 + 2 * n) := by
      rw [show 2 + 2 * n = 2 * (n + 1) by ring, pow_mul, ← ht2, ← pow_mul]; ring
    have h2 : (t ^ 2) ^ n = t ^ (2 * n) := by rw [← pow_mul]
    rw [h2]
    linear_combination (qpo (t ^ 2) (-t) n * fp 1 2 2 n * (1 + t * t ^ (2 * n))) * h

/-- The weight `α^{(2)}_r = w_r (-1)^r t^{r(r-1)/2}`. -/
noncomputable def alphaP2 (t : ℤ⟦X⟧) (r : ℕ) : ℤ⟦X⟧ := wt t r * ((-1) ^ r * t ^ tri r)

/-- `β^{(2)}_n = (-1)^n t^{n²}/((x²;x²)_n(-t;x)_n)`. -/
noncomputable def betaP2 (t : ℤ⟦X⟧) (n : ℕ) : ℤ⟦X⟧ :=
  (-1) ^ n * t ^ (n ^ 2) * Ring.inverse (fp (-1) 4 4 n * qpo (t ^ 2) (-t) n)

/-- **Base pair (P2)**, relative to `1` in base `x = X²`, for `t = ±X`. -/
theorem pairP2 {t : ℤ⟦X⟧} (ht2 : t ^ 2 = X ^ 2) : IsBaileyPair 0 2 (alphaP2 t) (betaP2 t) := by
  have ht : constantCoeff t = 0 := by
    have := congrArg constantCoeff ht2
    simp at this
    exact this
  intro n
  have hI := sixPhiFive_one ht (-t ^ n) n
  set M := qpo t (-t) n with hM
  have hMu : IsUnit M := isUnit_qpo (by simp [ht]) _
  -- termwise comparison
  have hterm : ∀ r ∈ range (n + 1), fI1 t (-t ^ n) n r = alphaP2 t r * bKer 0 2 n r * M ^ 2 := by
    intro r hr
    rw [mem_range] at hr
    obtain ⟨m, rfl⟩ : ∃ m, n = m + r := ⟨n - r, by omega⟩
    unfold fI1 alphaP2 bKer
    rw [show m + r - r = m by omega, fp22_eq ht2, fp22_eq ht2,
      show m + r + r = (m + r) + r by ring]
    have hQ : qpo t (t * -t ^ (m + r)) r = qpo t (-t * t ^ (m + r)) r := by
      congr 1; ring
    have hadd := qpo_add t (-t) (m + r) r
    have hpn := pn_neg t m r
    rw [hQ]
    set A := qpo t t m
    set B := qpo t (-t) m
    set C := qpo t t (m + r + r)
    set E := qpo t (-t * t ^ (m + r)) r
    have hA : IsUnit A := isUnit_qpo ht _
    have hB : IsUnit B := isUnit_qpo (by simp [ht]) _
    have hC : IsUnit C := isUnit_qpo ht _
    have hE : IsUnit E := isUnit_qpo (by simp [ht]) _
    set D := A * B * C * E * M with hDdef
    have hD : IsUnit D := (((hA.mul hB).mul hC).mul hE).mul hMu
    have i1 : Ring.inverse (A * C * E) = (B * M) * Ring.inverse D :=
      inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
    have i2 : Ring.inverse (A * B * (C * qpo t (-t) (m + r + r))) = Ring.inverse D := by
      rw [hadd, ← hM]
      congr 1; rw [hDdef]; ring
    rw [i1, i2]
    linear_combination (wt t r * Ring.inverse D * M) * hpn
  have hβ : betaP2 t n * M ^ 2 = (-t ^ n) ^ n * Ring.inverse (qpo t t n * qpo t (t * -t ^ n) n) := by
    unfold betaP2
    have hQ : qpo t (t * -t ^ n) n = qpo t (-t * t ^ n) n := by congr 1; ring
    rw [hQ]
    have h44 : fp (-1) 2 2 n * fp 1 2 2 n = fp (-1) 4 4 n := by
      unfold fp; rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ ↦ by ring
    have h2n := qpo_neg_two ht2 n
    rw [two_mul, qpo_add] at h2n
    have h22 := fp22_eq ht2 n
    set P := qpo t t n
    set E := qpo t (-t * t ^ n) n
    set F := qpo (t ^ 2) (-t) n
    set G := fp 1 2 2 n
    have hP : IsUnit P := isUnit_qpo ht _
    have hE : IsUnit E := isUnit_qpo (by simp [ht]) _
    have hF : IsUnit F := isUnit_qpo (by simp [ht]) _
    have hG : IsUnit G := isUnit_fp _ (by norm_num) _ _
    set D := P * E * F * G * M with hDdef
    have hD : IsUnit D := ((((hP.mul hE).mul hF).mul hG).mul hMu)
    rw [← hM] at h2n h22
    have i1 : Ring.inverse (fp (-1) 4 4 n * F) = E * Ring.inverse D := by
      apply inverse_eq_mul_inverse hD
      rw [← h44, h22, hDdef]; ring
    have i2 : Ring.inverse (P * E) = (F * G * M) * Ring.inverse D :=
      inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
    have hn : (-t ^ n) ^ n = (-1) ^ n * t ^ (n * n) := by rw [neg_pow, ← pow_mul]
    rw [i1, i2, hn, sq n]
    linear_combination ((-1) ^ n * t ^ (n * n) * Ring.inverse D * M) * h2n
  have hsum : ∑ r ∈ range (n + 1), alphaP2 t r * bKer 0 2 n r * M ^ 2 =
      betaP2 t n * M ^ 2 := by
    rw [← sum_congr rfl hterm, hI, hβ]
  have hMinv : M * Ring.inverse M = 1 := Ring.mul_inverse_cancel _ hMu
  rw [← sum_mul] at hsum
  linear_combination (-(Ring.inverse M) ^ 2) * hsum + (-(betaP2 t n - (∑ r ∈ range (n + 1),
    alphaP2 t r * bKer 0 2 n r)) * (1 + M * Ring.inverse M)) * hMinv
end QSeries
end Ramanujan
