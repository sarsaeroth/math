import TripleProduct

/-!
# Lemmas B and C, and the chain step for twisted pairs

A **twisted Bailey pair** `(γ, β)` relative to `a = X^s` in base `x = X^d`
(`IsBaileyPairTw s d γ β`) means `β_n = ∑_{r ≤ n} x^{n-r} γ_r /((x;x)_{n-r}(ax;x)_{n+r})`, i.e.
`(x^{-r}γ_r, x^{-n}β_n)` is a Bailey pair relative to `a` (the negative powers are kept out of `ℤ⟦X⟧`).

* **Lemma B** (`baileyPair_B`, `a → ax`): a pair `(α, β)` relative to `a` gives the twisted pair
  `(γ, β)` relative to `ax` with `γ_r = (1 - a x^{2r+1})/(1 - a x) · ∑_{j ≤ r} α_j`; i.e.
  `β'_n = x^{-n}β_n`, `α'_n = (1-ax^{2n+1})/(1-ax) x^{-n} ∑_{j≤n} α_j`.
* **Lemma C** (`baileyPairTw_C`, `x → 1`, same `β`), for twisted pairs.
* **Twisted chain step** (`baileyPairTw_chain`): a twisted pair `(γ, β)` relative to `a` gives the
  (untwisted) pair `(a^n x^{n²-n} γ_n, ∑_{k ≤ n} a^k x^{k²-k} β_k/(x;x)_{n-k})` relative to `a`.
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

/-- Twisted Bailey pair. -/
def IsBaileyPairTw (s d : ℕ) (γ β : ℕ → ℤ⟦X⟧) : Prop :=
  ∀ n, β n = ∑ r ∈ range (n + 1), X ^ (d * (n - r)) * γ r * bKer s d n r

/-! ### Lemma B -/

lemma lemB_mid {s d : ℕ} (hd : 0 < d) (r m : ℕ) :
    (1 - X ^ (s + d)) * (bKer s d (r + 1 + m) r - bKer s d (r + 1 + m) (r + 1)) =
      X ^ (d * (r + 1 + m - r)) * (1 - X ^ (s + d + 2 * d * r)) * bKer (s + d) d (r + 1 + m) r := by
  unfold bKer
  rw [show r + 1 + m - r = m + 1 by omega, show r + 1 + m - (r + 1) = m by omega,
    show r + 1 + m + r = 2 * r + m + 1 by ring, show r + 1 + m + (r + 1) = (2 * r + m + 1) + 1 by ring,
    fp_succ (-1) d d m, fp_succ (-1) (s + d) d (2 * r + m + 1)]
  have h' : fp (-1) (s + d) d (2 * r + m + 1 + 1) = (1 + -1 * X ^ (s + d)) *
      fp (-1) (s + d + d) d (2 * r + m + 1) := fp_succ' _ _ _ _
  rw [fp_succ (-1) (s + d) d (2 * r + m + 1)] at h'
  set A := fp (-1) d d m
  set B := fp (-1) (s + d) d (2 * r + m + 1)
  set C := fp (-1) (s + d + d) d (2 * r + m + 1)
  set u1 := (1 + -1 * X ^ (d + d * m) : ℤ⟦X⟧)
  set u2 := (1 + -1 * X ^ (s + d + d * (2 * r + m + 1)) : ℤ⟦X⟧)
  have hA : IsUnit A := isUnit_fp _ hd _ _
  have hB : IsUnit B := isUnit_fp _ (by omega) _ _
  have hC : IsUnit C := isUnit_fp _ (by omega) _ _
  have hu1 : IsUnit u1 := isUnit_one_add_X_pow (-1) (by positivity)
  have hu2 : IsUnit u2 := isUnit_one_add_X_pow (-1) (by omega)
  set D := A * u1 * B * u2 with hDdef
  have hD : IsUnit D := (((hA.mul hu1).mul hB).mul hu2)
  have i1 : Ring.inverse (A * u1 * B) = u2 * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef])
  have i2 : Ring.inverse (A * (B * u2)) = u1 * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
  have i3 : Ring.inverse (A * u1 * C) = (1 + -1 * X ^ (s + d)) * Ring.inverse D := by
    apply inverse_eq_mul_inverse hD
    rw [hDdef]; linear_combination (A * u1) * h'
  rw [i1, i2, i3]
  ring

lemma lemB_top {s d : ℕ} (hd : 0 < d) (n : ℕ) :
    (1 - X ^ (s + d)) * bKer s d n n =
      X ^ (d * (n - n)) * (1 - X ^ (s + d + 2 * d * n)) * bKer (s + d) d n n := by
  unfold bKer
  rw [Nat.sub_self, fp_zero, one_mul, one_mul, mul_zero, pow_zero, one_mul]
  have h' : fp (-1) (s + d) d (n + n + 1) = (1 + -1 * X ^ (s + d)) *
      fp (-1) (s + d + d) d (n + n) := fp_succ' _ _ _ _
  rw [fp_succ] at h'
  have hB : IsUnit (fp (-1) (s + d) d (n + n)) := isUnit_fp _ (by omega) _ _
  have hC : IsUnit (fp (-1) (s + d + d) d (n + n)) := isUnit_fp _ (by omega) _ _
  have hu : IsUnit (1 + -1 * X ^ (s + d + d * (n + n)) : ℤ⟦X⟧) := isUnit_one_add_X_pow (-1) (by omega)
  set D := fp (-1) (s + d) d (n + n) * (1 + -1 * X ^ (s + d + d * (n + n))) with hDdef
  have hD : IsUnit D := hB.mul hu
  have i1 : Ring.inverse (fp (-1) (s + d) d (n + n)) = (1 + -1 * X ^ (s + d + d * (n + n))) *
      Ring.inverse D := inverse_eq_mul_inverse hD (by rw [hDdef])
  have i2 : Ring.inverse (fp (-1) (s + d + d) d (n + n)) = (1 + -1 * X ^ (s + d)) *
      Ring.inverse D := inverse_eq_mul_inverse hD (by rw [h']; ring)
  rw [i1, i2]
  ring

/-- The kernel identity behind Lemma B:
`(1 - ax) K_a(n,j) = ∑_{r=j}^{n} x^{n-r}(1 - a x^{2r+1}) K_{ax}(n,r)`. -/
lemma lemB_kernel {s d : ℕ} (hd : 0 < d) (n : ℕ) : ∀ i j, j + i = n →
    ∑ r ∈ Ico j (n + 1), X ^ (d * (n - r)) * (1 - X ^ (s + d + 2 * d * r)) * bKer (s + d) d n r =
      (1 - X ^ (s + d)) * bKer s d n j := by
  intro i
  induction i with
  | zero =>
    intro j hj
    subst hj
    rw [add_zero, Nat.Ico_succ_singleton, sum_singleton, lemB_top hd]
  | succ i ih =>
    intro j hj
    rw [sum_eq_sum_Ico_succ_bot (by omega), ih (j + 1) (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + m := ⟨i, by omega⟩
    have := lemB_mid (s := s) hd j m
    linear_combination -this

/-- **Lemma B** (`a → ax`). -/
theorem baileyPair_B {s d : ℕ} (hd : 0 < d) {α β : ℕ → ℤ⟦X⟧} (h : IsBaileyPair s d α β) :
    IsBaileyPairTw (s + d) d
      (fun r ↦ (1 - X ^ (s + d + 2 * d * r)) * Ring.inverse (1 - X ^ (s + d)) *
        ∑ j ∈ range (r + 1), α j) β := by
  intro n
  have hu : (1 - X ^ (s + d) : ℤ⟦X⟧) * Ring.inverse (1 - X ^ (s + d)) = 1 := by
    apply Ring.mul_inverse_cancel
    simpa [sub_eq_add_neg] using isUnit_one_add_X_pow (-1 : ℤ⟦X⟧) (a := s + d) (by omega)
  rw [h n]
  have step : ∀ j ∈ range (n + 1), α j * bKer s d n j =
      ∑ r ∈ Ico j (n + 1), Ring.inverse (1 - X ^ (s + d)) * α j *
        (X ^ (d * (n - r)) * (1 - X ^ (s + d + 2 * d * r)) * bKer (s + d) d n r) := by
    intro j hj
    rw [mem_range] at hj
    rw [← mul_sum, lemB_kernel hd n (n - j) j (by omega)]
    linear_combination (-(α j * bKer s d n j)) * hu
  rw [sum_congr rfl step, sum_comm' (t' := range (n + 1)) (s' := fun r ↦ range (r + 1)) (by
    intro j r
    simp only [mem_range, mem_Ico]
    omega)]
  apply sum_congr rfl
  intro r _
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  ring

/-! ### Twisted chain step -/

/-- **Bailey chain step for twisted pairs.** -/
theorem baileyPairTw_chain {s d : ℕ} (hd : 0 < d) {γ β : ℕ → ℤ⟦X⟧} (h : IsBaileyPairTw s d γ β) :
    IsBaileyPair s d (fun n ↦ X ^ (s * n + 2 * d * tri n) * γ n)
      (fun n ↦ ∑ k ∈ range (n + 1), X ^ (s * k + 2 * d * tri k) * β k *
        Ring.inverse (fp (-1) d d (n - k))) := by
  intro n
  have h' : ∀ m, β m = ∑ r ∈ range (m + 1), X ^ (d * (m - r)) * γ r * bKer s d m r := h
  simp only [h', mul_sum, sum_mul]
  rw [sum_comm' (t' := range (n + 1)) (s' := fun r ↦ Ico r (n + 1)) (by
    intro k r
    simp only [mem_range, mem_Ico]
    omega)]
  apply sum_congr rfl
  intro r hr
  rw [mem_range] at hr
  obtain ⟨N, rfl⟩ : ∃ N, n = r + N := ⟨n - r, by omega⟩
  rw [sum_Ico_eq_sum_range, show r + N + 1 - r = N + 1 by omega]
  have hfc := finiteCauchy hd N (s + 2 * d * r)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j l ↦ fcTerm d (s + 2 * d * r) j l)] at hfc
  have hK : bKer s d (r + N) r = Ring.inverse (fp (-1) (s + d) d (r + N + r)) *
      Ring.inverse (fp (-1) d d N) := by
    unfold bKer
    rw [show r + N - r = N by omega, Ring.mul_inverse_rev]
  rw [hK, ← hfc]
  simp only [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  obtain ⟨l, rfl⟩ : ∃ l, N = j + l := ⟨N - j, by omega⟩
  rw [show j + l - j = l by omega, show r + (j + l) - (r + j) = l by omega,
    show r + j - r = j by omega, bKer_split]
  have hu : IsUnit (fp (-1) d d j * fp (-1) (s + d) d (r + (j + l) + r)) :=
    (isUnit_fp _ hd _ _).mul (isUnit_fp _ (by omega) _ _)
  have i1 : Ring.inverse (fp (-1) (s + d) d (2 * r) * (fp (-1) d d j *
      fp (-1) (s + 2 * d * r + d) d j)) = fp (-1) (s + 2 * d * r + d * (j + 1)) d l *
      Ring.inverse (fp (-1) d d j * fp (-1) (s + d) d (r + (j + l) + r)) := by
    apply inverse_eq_mul_inverse hu
    rw [show r + (j + l) + r = (2 * r + j) + l by ring, fp_add, fp_add,
      show s + d + d * (2 * r) = s + 2 * d * r + d by ring,
      show s + d + d * (2 * r + j) = s + 2 * d * r + d * (j + 1) by ring]
    ring
  have i2 : Ring.inverse (fp (-1) (s + d) d (2 * r)) *
      Ring.inverse (fp (-1) d d j * fp (-1) (s + 2 * d * r + d) d j) =
      Ring.inverse (fp (-1) (s + d) d (2 * r) * (fp (-1) d d j *
        fp (-1) (s + 2 * d * r + d) d j)) := by
    rw [Ring.mul_inverse_rev (fp (-1) (s + d) d (2 * r))]; ring
  rw [i2, i1]
  unfold fcTerm
  simp only [Ring.mul_inverse_rev]
  have e : s * (r + j) + 2 * d * tri (r + j) + d * j =
      s * r + 2 * d * tri r + ((s + 2 * d * r) * j + d * j ^ 2) := by
    rw [tri_add]
    have := two_mul_tri_add j
    rw [sq]
    nlinarith
  have : (X : ℤ⟦X⟧) ^ (s * (r + j) + 2 * d * tri (r + j)) * X ^ (d * j) =
      X ^ (s * r + 2 * d * tri r) * X ^ ((s + 2 * d * r) * j + d * j ^ 2) := by
    rw [← pow_add, ← pow_add, e]
  linear_combination (γ r *
    Ring.inverse (fp (-1) d d j) * Ring.inverse (fp (-1) d d l) *
    fp (-1) (s + 2 * d * r + d * (j + 1)) d l *
    Ring.inverse (fp (-1) (s + d) d (r + (j + l) + r))) * this

/-! ### Lemma C -/

/-- `c̃_r = (1-x)γ_r/(1 - x^{2r+1})`. -/
noncomputable def cTil (d : ℕ) (γ : ℕ → ℤ⟦X⟧) (r : ℕ) : ℤ⟦X⟧ :=
  (1 - X ^ d) * γ r * Ring.inverse (1 - X ^ (d + 2 * d * r))

/-- Lemma C output: `δ_0 = c̃_0`, `δ_s = c̃_s - x^{2s} c̃_{s-1}`. -/
noncomputable def deltaC (d : ℕ) (γ : ℕ → ℤ⟦X⟧) (s : ℕ) : ℤ⟦X⟧ :=
  cTil d γ s - if s = 0 then 0 else X ^ (2 * d * s) * cTil d γ (s - 1)

lemma isUnit_one_sub_X_pow {e : ℕ} (he : 0 < e) : IsUnit (1 - X ^ e : ℤ⟦X⟧) := by
  simpa [sub_eq_add_neg] using isUnit_one_add_X_pow (-1 : ℤ⟦X⟧) he

lemma lemC_mid {d : ℕ} (hd : 0 < d) (γ : ℕ → ℤ⟦X⟧) (r m : ℕ) :
    X ^ (d * (r + 1 + m - r)) * γ r * bKer d d (r + 1 + m) r =
      X ^ (d * (r + 1 + m - r)) * cTil d γ r * bKer 0 d (r + 1 + m) r -
        X ^ (d * (r + 1 + m - (r + 1))) * (X ^ (2 * d * (r + 1)) * cTil d γ r) *
          bKer 0 d (r + 1 + m) (r + 1) := by
  unfold bKer cTil
  rw [show r + 1 + m - r = m + 1 by omega, show r + 1 + m - (r + 1) = m by omega, zero_add,
    show r + 1 + m + r = 2 * r + m + 1 by ring, show r + 1 + m + (r + 1) = (2 * r + m + 1) + 1 by ring,
    fp_succ (-1) d d m, fp_succ (-1) d d (2 * r + m + 1)]
  have h' : fp (-1) d d (2 * r + m + 1 + 1) = (1 + -1 * X ^ d) * fp (-1) (d + d) d (2 * r + m + 1) :=
    fp_succ' _ _ _ _
  rw [fp_succ (-1) d d (2 * r + m + 1)] at h'
  set A := fp (-1) d d m
  set B := fp (-1) d d (2 * r + m + 1)
  set C := fp (-1) (d + d) d (2 * r + m + 1)
  set u := (1 - X ^ (d + 2 * d * r) : ℤ⟦X⟧)
  set u1 := (1 + -1 * X ^ (d + d * m) : ℤ⟦X⟧)
  set u2 := (1 + -1 * X ^ (d + d * (2 * r + m + 1)) : ℤ⟦X⟧)
  have hA : IsUnit A := isUnit_fp _ hd _ _
  have hB : IsUnit B := isUnit_fp _ hd _ _
  have hu : IsUnit u := isUnit_one_sub_X_pow (by positivity)
  have hu1 : IsUnit u1 := isUnit_one_add_X_pow (-1) (by positivity)
  have hu2 : IsUnit u2 := isUnit_one_add_X_pow (-1) (by positivity)
  set D := A * u1 * B * u2 * u with hDdef
  have hD : IsUnit D := ((((hA.mul hu1).mul hB).mul hu2).mul hu)
  have i1 : Ring.inverse (A * u1 * C) = ((1 + -1 * X ^ d) * u) * Ring.inverse D := by
    apply inverse_eq_mul_inverse hD
    rw [hDdef]; linear_combination (A * u1 * u) * h'
  have i2 : Ring.inverse (A * u1 * B) = (u2 * u) * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
  have i3 : Ring.inverse (A * (B * u2)) = (u1 * u) * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
  have hui : u * Ring.inverse u = 1 := Ring.mul_inverse_cancel _ hu
  rw [i1, i2, i3]
  linear_combination (-((1 - X ^ d) * γ r * Ring.inverse D * X ^ (d * (m + 1)) * u)) * hui

lemma lemC_top {d : ℕ} (hd : 0 < d) (γ : ℕ → ℤ⟦X⟧) (n : ℕ) :
    X ^ (d * (n - n)) * γ n * bKer d d n n = X ^ (d * (n - n)) * cTil d γ n * bKer 0 d n n := by
  unfold bKer cTil
  rw [Nat.sub_self, fp_zero, one_mul, one_mul, zero_add]
  have h' : fp (-1) d d (n + n + 1) = (1 + -1 * X ^ d) * fp (-1) (d + d) d (n + n) :=
    fp_succ' _ _ _ _
  rw [fp_succ] at h'
  set B := fp (-1) d d (n + n)
  set u := (1 - X ^ (d + 2 * d * n) : ℤ⟦X⟧) with hudef
  have hB : IsUnit B := isUnit_fp _ hd _ _
  have hu : IsUnit u := isUnit_one_sub_X_pow (by positivity)
  set D := B * u with hDdef
  have hD : IsUnit D := hB.mul hu
  have i1 : Ring.inverse (fp (-1) (d + d) d (n + n)) = (1 + -1 * X ^ d) * Ring.inverse D := by
    apply inverse_eq_mul_inverse hD
    rw [hDdef]
    have e : (1 + -1 * X ^ (d + d * (n + n)) : ℤ⟦X⟧) = u := by rw [hudef]; ring
    rw [e] at h'
    linear_combination h'
  have i2 : Ring.inverse B = u * Ring.inverse D := inverse_eq_mul_inverse hD (by rw [hDdef])
  have hui : Ring.inverse u * u = 1 := Ring.inverse_mul_cancel _ hu
  rw [i1, i2]
  linear_combination (-(X ^ (d * 0) * (1 - X ^ d) * γ n * Ring.inverse D)) * hui

/-- **Lemma C** (`x → 1`, same `β`) for twisted pairs. -/
theorem baileyPairTw_C {d : ℕ} (hd : 0 < d) {γ β : ℕ → ℤ⟦X⟧} (h : IsBaileyPairTw d d γ β) :
    IsBaileyPairTw 0 d (deltaC d γ) β := by
  intro n
  rw [h n]
  set A : ℕ → ℤ⟦X⟧ := fun r ↦ X ^ (d * (n - r)) * cTil d γ r * bKer 0 d n r with hA
  set B : ℕ → ℤ⟦X⟧ := fun s ↦
    X ^ (d * (n - s)) * (X ^ (2 * d * s) * cTil d γ (s - 1)) * bKer 0 d n s with hB
  have hT : ∀ r ∈ range n, X ^ (d * (n - r)) * γ r * bKer d d n r = A r - B (r + 1) := by
    intro r hr
    rw [mem_range] at hr
    obtain ⟨m, rfl⟩ : ∃ m, n = r + 1 + m := ⟨n - (r + 1), by omega⟩
    simp only [hA, hB, Nat.add_sub_cancel]
    exact lemC_mid hd γ r m
  have hR : ∀ s ∈ range (n + 1), X ^ (d * (n - s)) * deltaC d γ s * bKer 0 d n s =
      A s - (if s = 0 then 0 else B s) := by
    intro s _
    simp only [hA, hB, deltaC]
    split_ifs <;> ring
  have L : ∑ r ∈ range (n + 1), X ^ (d * (n - r)) * γ r * bKer d d n r =
      ∑ r ∈ range n, A r - ∑ r ∈ range n, B (r + 1) + A n := by
    rw [sum_range_succ, sum_congr rfl hT, sum_sub_distrib, lemC_top hd γ n]
  have Rr : ∑ s ∈ range (n + 1), X ^ (d * (n - s)) * deltaC d γ s * bKer 0 d n s =
      ∑ r ∈ range n, A r + A n - ∑ r ∈ range n, B (r + 1) := by
    rw [sum_congr rfl hR, sum_sub_distrib, sum_range_succ A n,
      sum_range_succ' (fun s ↦ if s = 0 then 0 else B s)]
    simp only [Nat.succ_ne_zero, ite_false, ite_true, add_zero]
  rw [L, Rr]
  ring

end QSeries
end Ramanujan
