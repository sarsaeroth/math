import PairP3

/-!
# The base Bailey pair (P1)

Base `x = X²`, relative to `1`: `β_n = x^{n(n-1)/2}/((x;x)_n(x;x²)_n)`, `α_0 = 1`,
`α_{2m} = (-1)^m (x^{m²-m} + x^{m²+m})`, `α_{2m+1} = 0` (`pairP1`).
It is (I1) in base `T = x² = X⁴` with `c = x^{2M+1}`, `N = ⌊n/2⌋`, where `n = M + 1 + N`.
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

lemma fp22_split (a b : ℕ) (h : a = b ∨ a = b + 1) :
    fp (-1) 2 2 (a + b) = fp (-1) 2 4 a * fp (-1) 4 4 b := by
  have even : ∀ j, fp (-1) 2 2 (j + j) = fp (-1) 2 4 j * fp (-1) 4 4 j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show j + 1 + (j + 1) = j + j + 1 + 1 by ring, fp_succ, fp_succ, ih, fp_succ, fp_succ]
      ring_nf
  rcases h with rfl | rfl
  · exact even _
  · rw [show b + 1 + b = b + b + 1 by ring, fp_succ, even, fp_succ]; ring_nf

lemma qpoTT (j : ℕ) : qpo (X ^ 4) (X ^ 4) j = fp (-1) 4 4 j := by
  unfold qpo fp; exact prod_congr rfl fun i _ ↦ by ring

lemma qpoTc (M k : ℕ) : qpo (X ^ 4) (X ^ 4 * X ^ (4 * M + 2)) k = fp (-1) (2 + 4 * (M + 1)) 4 k := by
  unfold qpo fp; exact prod_congr rfl fun i _ ↦ by ring

lemma pnP1 (M k : ℕ) (hk : k ≤ M + 1) :
    pn (X ^ 4) (X ^ (4 * M + 2)) k * fp (-1) 2 4 (M + 1 - k) =
      (-1) ^ k * (X ^ 4) ^ tri k * fp (-1) 2 4 (M + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨j, hj⟩ : ∃ j, M = k + j := ⟨M - k, by omega⟩
    have ih' := ih (by omega)
    rw [show M + 1 - k = (M + 1 - (k + 1)) + 1 by omega, fp_succ] at ih'
    have hu : IsUnit (1 + -1 * X ^ (2 + 4 * (M + 1 - (k + 1))) : ℤ⟦X⟧) :=
      isUnit_one_add_X_pow (-1) (by omega)
    have hne := hu.ne_zero
    apply mul_right_cancel₀ hne
    rw [pn_succ, tri_succ]
    have e : (X : ℤ⟦X⟧) ^ (4 * M + 2) - (X ^ 4) ^ k =
        -(X ^ 4) ^ k * (1 + -1 * X ^ (2 + 4 * (M + 1 - (k + 1)))) := by
      rw [show M + 1 - (k + 1) = j by omega, hj]; ring
    rw [e]
    linear_combination (-(X ^ 4 : ℤ⟦X⟧) ^ k * (1 + -1 * X ^ (2 + 4 * (M + 1 - (k + 1))))) * ih'

/-- `α^{(1)}_r`: `alphaP2 (X⁴) (r/2)` for even `r`, `0` for odd `r`. -/
noncomputable def alphaP1 (r : ℕ) : ℤ⟦X⟧ := if r % 2 = 0 then alphaP2 (X ^ 4) (r / 2) else 0

/-- `β^{(1)}_n = x^{n(n-1)/2}/((x;x)_n(x;x²)_n)`, `x = X²`. -/
noncomputable def betaP1 (n : ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * tri n) * Ring.inverse (fp (-1) 2 2 n * fp (-1) 2 4 n)

lemma sum_range_even_odd (f : ℕ → ℤ⟦X⟧) (hf : ∀ j, f (2 * j + 1) = 0) (N : ℕ) :
    ∑ r ∈ range (2 * N + 1), f r = ∑ k ∈ range (N + 1), f (2 * k) ∧
      ∑ r ∈ range (2 * N + 2), f r = ∑ k ∈ range (N + 1), f (2 * k) := by
  induction N with
  | zero => simp [sum_range_succ, show f 1 = 0 from hf 0]
  | succ N ih =>
    have h1 : ∑ r ∈ range (2 * (N + 1) + 1), f r = ∑ k ∈ range (N + 1 + 1), f (2 * k) := by
      rw [show 2 * (N + 1) + 1 = 2 * N + 2 + 1 by ring, sum_range_succ, ih.2,
        sum_range_succ (fun k ↦ f (2 * k)) (N + 1), show 2 * (N + 1) = 2 * N + 2 by ring]
    refine ⟨h1, ?_⟩
    rw [show 2 * (N + 1) + 2 = 2 * (N + 1) + 1 + 1 by ring, sum_range_succ, h1,
      show 2 * (N + 1) + 1 = 2 * (N + 1) + 1 by rfl, hf, add_zero]

lemma pairP1_core (M N : ℕ) (h : N = M ∨ N = M + 1) :
    betaP1 (M + 1 + N) = ∑ k ∈ range (N + 1), alphaP2 (X ^ 4) k * bKer 0 2 (M + 1 + N) (2 * k) := by
  have hT : constantCoeff (X ^ 4 : ℤ⟦X⟧) = 0 := by simp
  have hI := sixPhiFive_one hT (X ^ (4 * M + 2)) N
  set R := fp (-1) 2 4 (M + 1) with hR
  have hRu : IsUnit R := isUnit_fp _ (by norm_num) _ _
  have hterm : ∀ k ∈ range (N + 1), fI1 (X ^ 4) (X ^ (4 * M + 2)) N k =
      alphaP2 (X ^ 4) k * bKer 0 2 (M + 1 + N) (2 * k) * R ^ 2 := by
    intro k hk
    rw [mem_range] at hk
    have hpn := pnP1 M k (by omega)
    unfold fI1 alphaP2 bKer
    rw [qpoTT, qpoTT, qpoTc, zero_add,
      show M + 1 + N - 2 * k = (M + 1 - k) + (N - k) by omega,
      fp22_split _ _ (by omega),
      show M + 1 + N + 2 * k = (M + 1 + k) + (N + k) by omega,
      fp22_split _ _ (by omega), fp_add (-1) 2 4 (M + 1) k, ← hR]
    set a := fp (-1) 2 4 (M + 1 - k)
    set A := fp (-1) 4 4 (N - k)
    set B := fp (-1) 4 4 (N + k)
    set E := fp (-1) (2 + 4 * (M + 1)) 4 k
    have ha : IsUnit a := isUnit_fp _ (by norm_num) _ _
    have hA : IsUnit A := isUnit_fp _ (by norm_num) _ _
    have hB : IsUnit B := isUnit_fp _ (by norm_num) _ _
    have hE : IsUnit E := isUnit_fp _ (by omega) _ _
    set D := a * A * B * E * R with hDdef
    have hD : IsUnit D := ((((ha.mul hA).mul hB).mul hE).mul hRu)
    have i1 : Ring.inverse (A * B * E) = (a * R) * Ring.inverse D :=
      inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
    have i2 : Ring.inverse (a * A * (R * E * B)) = Ring.inverse D := by
      congr 1; rw [hDdef]; ring
    rw [i1, i2]
    linear_combination (wt (X ^ 4) k * R * Ring.inverse D) * hpn
  have hβ : betaP1 (M + 1 + N) * R ^ 2 =
      (X ^ (4 * M + 2)) ^ N * Ring.inverse (qpo (X ^ 4) (X ^ 4) N *
        qpo (X ^ 4) (X ^ 4 * X ^ (4 * M + 2)) N) := by
    unfold betaP1
    rw [qpoTT, qpoTc, fp22_split _ _ (by omega), fp_add (-1) 2 4 (M + 1) N, ← hR, ← pow_mul]
    have he : 2 * tri (M + 1 + N) = (4 * M + 2) * N := by
      have := two_tri_add (M + 1 + N)
      rcases h with rfl | rfl <;> nlinarith
    rw [he]
    set A := fp (-1) 4 4 N
    set E := fp (-1) (2 + 4 * (M + 1)) 4 N
    have hA : IsUnit A := isUnit_fp _ (by norm_num) _ _
    have hE : IsUnit E := isUnit_fp _ (by omega) _ _
    set D := R * A * E * R with hDdef
    have hD : IsUnit D := ((hRu.mul hA).mul hE).mul hRu
    have i1 : Ring.inverse (R * A * (R * E)) = Ring.inverse D := by
      congr 1; rw [hDdef]; ring
    have i2 : Ring.inverse (A * E) = (R * R) * Ring.inverse D :=
      inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
    rw [i1, i2]
    ring
  have hsum : (∑ k ∈ range (N + 1), alphaP2 (X ^ 4) k * bKer 0 2 (M + 1 + N) (2 * k)) * R ^ 2 =
      betaP1 (M + 1 + N) * R ^ 2 := by
    rw [sum_mul, ← sum_congr rfl hterm, hI, hβ]
  have hRinv : R ^ 2 * Ring.inverse (R ^ 2) = 1 := Ring.mul_inverse_cancel _ (hRu.pow 2)
  linear_combination (-Ring.inverse (R ^ 2)) * hsum + (-(betaP1 (M + 1 + N) -
    ∑ k ∈ range (N + 1), alphaP2 (X ^ 4) k * bKer 0 2 (M + 1 + N) (2 * k))) * hRinv

/-- **Base pair (P1)**, relative to `1` in base `x = X²`. -/
theorem pairP1 : IsBaileyPair 0 2 alphaP1 betaP1 := by
  intro n
  have hodd : ∀ j, alphaP1 (2 * j + 1) * bKer 0 2 n (2 * j + 1) = 0 := by
    intro j; simp [alphaP1, Nat.add_mod]
  have hev : ∀ k, alphaP1 (2 * k) = alphaP2 (X ^ 4) k := by
    intro k; simp [alphaP1]
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · rcases j with _ | M
    · simp [betaP1, alphaP1, alphaP2, wt, bKer, Ring.inverse_one]
    · have := pairP1_core M (M + 1) (Or.inr rfl)
      rw [show M + 1 + (M + 1) = 2 * (M + 1) by ring] at this
      rw [this, (sum_range_even_odd _ hodd (M + 1)).1]
      simp only [hev]
  · have := pairP1_core j j (Or.inl rfl)
    rw [show j + 1 + j = 2 * j + 1 by ring] at this
    rw [this, (sum_range_even_odd _ hodd j).2]
    simp only [hev]

end QSeries
end Ramanujan
