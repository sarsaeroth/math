import Sylvester

/-!
# Signed-residue exclusion (ar:thm:sse(a))

`sse_core`: let `F ≥ 1807` be odd, `A = f(F)`, `N = f(A)`. If `d > 1` and `d² ∣ N`, then
`d ≢ ±1 (mod F)`. `sse_a`: for `n ≥ 4`, `d > 1`, `d² ∣ s_n` ⇒ `d ≢ ±1 (mod s_{n-2})`
(for `n = 4, 5, 6` the terms are squarefree).
-/

namespace Sylvester

theorem sse_core (F d : ℤ) (hF : 1807 ≤ F) (hFodd : F % 2 = 1) (hd : 1 < d)
    (hdvd : d ^ 2 ∣ f (f F)) (hmod : d ≡ 1 [ZMOD F] ∨ d ≡ -1 [ZMOD F]) : False := by
  set A := f F with hA
  set N := f A with hN
  have hAe : A = F ^ 2 - F + 1 := rfl
  have hNe : N = A ^ 2 - A + 1 := rfl
  -- `d` is odd
  have hNodd : N % 2 = 1 := by
    have : N = A * (A - 1) + 1 := by rw [hNe]; ring
    rw [this]
    rcases Int.emod_two_eq_zero_or_one A with h | h <;>
      simp [Int.add_emod, Int.mul_emod, Int.sub_emod, h]
  have hdN : d ∣ N := (dvd_pow_self d two_ne_zero).trans hdvd
  have hdodd : d % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one d with h | h
    · exfalso
      have : (2 : ℤ) ∣ N := (Int.dvd_of_emod_eq_zero h).trans hdN
      omega
    · exact h
  -- `d = 2Fk + ε`
  obtain ⟨ε, hε, j, hj⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ j, d - ε = F * j := by
    rcases hmod with h | h
    · exact ⟨1, Or.inl rfl, (Int.ModEq.dvd h.symm)⟩
    · exact ⟨-1, Or.inr rfl, (Int.ModEq.dvd h.symm)⟩
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hjeven : j % 2 = 0 := by
    have h1 : (d - ε) % 2 = 0 := by rcases hε with rfl | rfl <;> omega
    rw [hj] at h1
    rcases Int.emod_two_eq_zero_or_one j with h | h
    · exact h
    · exfalso; rw [Int.mul_emod, hFodd, h] at h1; norm_num at h1
  obtain ⟨k, hk⟩ : ∃ k, j = 2 * k := ⟨j / 2, by omega⟩
  have hdk : d = 2 * F * k + ε := by rw [hk] at hj; linear_combination hj
  have hk1 : 1 ≤ k := by
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_left (show k ≤ 0 by omega) (show (0 : ℤ) ≤ 2 * F by omega)
    rcases hε with rfl | rfl <;> nlinarith
  -- `d ∣ R`
  set y := 2 * k
  set R := 1 + 2 * ε * y + 2 * y ^ 2 + ε * y ^ 3 + y ^ 4
  have hcong : y ^ 4 * N ≡ R [ZMOD d] := by
    have hz : F * y ≡ -ε [ZMOD d] := by
      rw [Int.modEq_iff_dvd]; exact ⟨-1, by rw [hdk]; ring⟩
    have e : y ^ 4 * N = (F * y) ^ 4 - 2 * (F * y) ^ 3 * y + 2 * (F * y) ^ 2 * y ^ 2 -
        (F * y) * y ^ 3 + y ^ 4 := by rw [hNe, hAe]; ring
    have e2 : R = (-ε) ^ 4 - 2 * (-ε) ^ 3 * y + 2 * (-ε) ^ 2 * y ^ 2 - (-ε) * y ^ 3 + y ^ 4 := by
      simp only [R]
      have : ε ^ 3 = ε := by rw [pow_succ, hε2, one_mul]
      have : ε ^ 4 = 1 := by rw [show ε ^ 4 = (ε ^ 2) ^ 2 by ring, hε2]; norm_num
      ring_nf; rw [hε2]; nlinarith [hε2]
    rw [e, e2]
    exact ((((hz.pow 4).sub ((hz.pow 3).mul_left 2 |>.mul_right y)).add
      ((hz.pow 2).mul_left 2 |>.mul_right (y ^ 2))).sub (hz.mul_right (y ^ 3))).add_right _
  have hdR : d ∣ R := by
    have h1 := Int.ModEq.dvd hcong
    have h2 : d ∣ y ^ 4 * N := dvd_mul_of_dvd_right hdN _
    have := dvd_add h2 h1
    rwa [add_sub_cancel] at this
  have hRpos : 0 < R := by
    have hy : 2 ≤ y := by omega
    have a1 : 0 ≤ y ^ 3 * (y - 1) := mul_nonneg (by positivity) (by omega)
    have a2 : 0 ≤ y * (y - 1) := mul_nonneg (by omega) (by omega)
    have a3 : 0 ≤ y ^ 3 := by positivity
    simp only [R]; rcases hε with rfl | rfl <;> nlinarith
  have hdleR := Int.le_of_dvd hRpos hdR
  -- `k ≥ 2`
  have hk2 : 2 ≤ k := by
    by_contra h
    have : k = 1 := by omega
    simp only [R, y, this] at hdleR
    rw [hdk, this] at hdleR
    rcases hε with rfl | rfl <;> nlinarith
  -- `N` is not a square
  have hNF : N < F ^ 4 := by rw [hNe, hAe]; nlinarith
  have hNlow : (A - 1) ^ 2 < N := by rw [hNe]; nlinarith
  have hNhigh : N < A ^ 2 := by rw [hNe]; nlinarith
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ1 : Q ≠ 1 := by
    rintro rfl
    rw [mul_one] at hQ
    have hA1 : 0 < A - 1 := by rw [hAe]; nlinarith
    have h1 : A - 1 < d := by nlinarith
    have h2 : d < A := by nlinarith
    omega
  have hQpos : 0 < Q := by
    have hN0 : 0 < N := by rw [hNe]; nlinarith
    rw [hQ] at hN0
    exact pos_of_mul_pos_right hN0 (sq_nonneg d)
  -- `Q ≡ 1 (mod F)`
  have hNmod : N ≡ 1 [ZMOD F] := by
    have h1 : A ≡ 1 [ZMOD F] := by
      rw [Int.modEq_iff_dvd]; exact ⟨-(F - 1), by rw [hAe]; ring⟩
    have := f_modEq h1
    have e : f 1 = 1 := by simp [f]
    rw [e] at this; exact this
  have hd2 : d ^ 2 ≡ 1 [ZMOD F] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-(4 * F * k ^ 2 + 4 * k * ε), ?_⟩
    rw [hdk]; linear_combination (-1 : ℤ) * hε2
  have hQmod : Q ≡ 1 [ZMOD F] := by
    have h3 : 1 * Q ≡ 1 [ZMOD F] := (hd2.mul_right Q).symm.trans (hQ ▸ hNmod)
    rwa [one_mul] at h3
  obtain ⟨t, ht⟩ := (Int.ModEq.dvd hQmod.symm)
  have hQt : Q = F * t + 1 := by linarith
  have ht1 : 1 ≤ t := by
    by_contra h; push Not at h
    rcases lt_or_eq_of_le (show t ≤ 0 by omega) with h' | h'
    · nlinarith [mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) (show (0 : ℤ) ≤ F by omega)]
    · rw [h'] at hQt; simp at hQt; exact hQ1 hQt
  -- size bounds
  have hdbig : 4 * F - 1 ≤ d := by rw [hdk]; rcases hε with rfl | rfl <;> nlinarith
  have hd0 : 0 ≤ d := by omega
  have hdsq : 15 * F ^ 2 ≤ d ^ 2 := by
    have : (4 * F - 1) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by omega) hdbig 2
    nlinarith
  have hdQ : d ^ 2 * Q < F ^ 4 := by rw [← hQ]; exact hNF
  have hFt : 0 ≤ F * t := by positivity
  have ht4 : 4 * t < F := by
    have h1 : d ^ 2 * (F * t) ≤ d ^ 2 * Q := mul_le_mul_of_nonneg_left (by rw [hQt]; omega)
      (sq_nonneg d)
    have h2 : 15 * F ^ 2 * (F * t) ≤ d ^ 2 * (F * t) := mul_le_mul_of_nonneg_right hdsq hFt
    have h3 : F ^ 3 * (15 * t) < F ^ 3 * F := by
      have := lt_of_le_of_lt (h2.trans h1) hdQ
      ring_nf; ring_nf at this; linarith
    have := lt_of_mul_lt_mul_left h3 (by positivity)
    omega
  have hk16 : 16 * k < F := by
    have h1 : d ^ 2 * (F + 1) ≤ d ^ 2 * Q :=
      mul_le_mul_of_nonneg_left (by rw [hQt]; nlinarith) (sq_nonneg d)
    have h2 : F * d ^ 2 < F * F ^ 3 := by
      have : d ^ 2 * (F + 1) < F ^ 4 := lt_of_le_of_lt h1 hdQ
      have : 0 ≤ d ^ 2 := sq_nonneg d
      ring_nf; ring_nf at this; nlinarith
    have h2' : d ^ 2 < F ^ 3 := lt_of_mul_lt_mul_left h2 (by omega)
    have h3 : 2 * F * k - 1 ≤ d := by rw [hdk]; rcases hε with rfl | rfl <;> omega
    have h3' : (2 * F * k - 1) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by nlinarith) h3 2
    have hFk : 2 ≤ F * k := by
      have := mul_le_mul_of_nonneg_left hk1 (show (0 : ℤ) ≤ F by omega); linarith
    have e : (2 * F * k - 1) ^ 2 = 4 * F ^ 2 * k ^ 2 - 4 * F * k + 1 := by ring
    have h6 : 0 ≤ 2 * (F * k) * (F * k - 2) := mul_nonneg (by omega) (by omega)
    have h4 : F ^ 2 * (2 * k ^ 2) < F ^ 2 * F := by
      rw [e] at h3'; ring_nf; ring_nf at h6 h3' h2'; linarith
    have h5 : 2 * k ^ 2 < F := lt_of_mul_lt_mul_left h4 (by positivity)
    by_contra hc; push Not at hc
    have h7 : F * F ≤ (16 * k) * (16 * k) := mul_le_mul hc hc (by omega) (by omega)
    have h8 : 1807 * F ≤ F * F := mul_le_mul_of_nonneg_right hF (by omega)
    ring_nf at h7 h5; linarith
  -- the congruence modulo `4F²`
  obtain ⟨u, hu⟩ : ∃ u, F = 2 * u + 1 := ⟨F / 2, by omega⟩
  have key : F * ((t + 4 * ε * k) - (F - 1)) =
      F * (4 * F * (u ^ 2 - k ^ 2 * t * F - k ^ 2 - k * ε * t)) := by
    have e1 : N = 1 + F * (F - 1) + 4 * F ^ 2 * u ^ 2 := by
      rw [hNe, hAe, hu]; ring
    have e2 : N = (4 * F ^ 2 * k ^ 2 + 4 * F * k * ε + 1) * (t * F + 1) := by
      rw [hQ, hQt, hdk]; linear_combination (F * t + 1) * hε2
    linear_combination e1 - e2
  have hF0 : F ≠ 0 := by omega
  have key2 := mul_left_cancel₀ hF0 key
  set W := u ^ 2 - k ^ 2 * t * F - k ^ 2 - k * ε * t
  have hx : t + 4 * ε * k = F - 1 + 4 * F * W := by linarith
  have hεk : -(4 * k) ≤ 4 * ε * k ∧ 4 * ε * k ≤ 4 * k := by
    rcases hε with h | h <;> rw [h] <;> constructor <;> linarith
  obtain ⟨hz1, hz2⟩ := hεk
  rcases lt_trichotomy W 0 with hW | hW | hW
  · have h1 := mul_le_mul_of_nonneg_left (show W ≤ -1 by omega) (show (0 : ℤ) ≤ 4 * F by omega)
    linarith
  · rw [hW] at hx; linarith
  · have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ W by omega) (show (0 : ℤ) ≤ 4 * F by omega)
    linarith

lemma sylv_ge_1807 {m : ℕ} (hm : 5 ≤ m) : 1807 ≤ sylv m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge m 5 with h | h
    · have : m = 4 := by omega
      subst this; decide
    rw [sylv_succ (by omega), f]; have := ih h; nlinarith

lemma not_sq_dvd_of_squarefree {m : ℕ} (hm : Squarefree m) {d : ℤ} (hd : 1 < d)
    (h : d ^ 2 ∣ (m : ℤ)) : False := by
  have h' : d.natAbs * d.natAbs ∣ m := by
    have := Int.natAbs_dvd_natAbs.mpr h
    rwa [Int.natAbs_pow, Int.natAbs_natCast, pow_two] at this
  have := Nat.isUnit_iff.mp (hm _ h')
  omega

/-- **ar:thm:sse(a).** Let `n ≥ 4`. If `d > 1` and `d² ∣ s_n`, then `d ≢ ±1 (mod s_{n-2})`. -/
theorem sse_a {n : ℕ} (hn : 4 ≤ n) {d : ℤ} (hd : 1 < d) (hdvd : d ^ 2 ∣ sylv n) :
    ¬ (d ≡ 1 [ZMOD sylv (n - 2)] ∨ d ≡ -1 [ZMOD sylv (n - 2)]) := by
  intro hmod
  rcases Nat.lt_or_ge n 7 with h | h
  · interval_cases n
    · have e : sylv 4 = ((43 : ℕ) : ℤ) := rfl
      rw [e] at hdvd
      exact not_sq_dvd_of_squarefree (by norm_num : Nat.Prime 43).squarefree hd hdvd
    · have e : sylv 5 = ((13 * 139 : ℕ) : ℤ) := rfl
      rw [e] at hdvd
      have hsq : Squarefree (13 * 139) := Nat.squarefree_mul_iff.mpr ⟨by norm_num,
        (by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 139).squarefree⟩
      exact not_sq_dvd_of_squarefree hsq hd hdvd
    · have e : sylv 6 = ((3263443 : ℕ) : ℤ) := rfl
      rw [e] at hdvd
      exact not_sq_dvd_of_squarefree (by norm_num : Nat.Prime 3263443).squarefree hd hdvd
  · have hF := sylv_ge_1807 (show 5 ≤ n - 2 by omega)
    have hodd := sylv_odd (show 2 ≤ n - 2 by omega)
    have e : sylv n = f (f (sylv (n - 2))) := by
      rw [← sylv_succ (show 1 ≤ n - 2 by omega), ← sylv_succ (show 1 ≤ n - 2 + 1 by omega)]
      congr 1; omega
    rw [e] at hdvd
    exact sse_core _ d hF hodd hd hdvd hmod

end Sylvester
