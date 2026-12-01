/-
# Theorem B: the base-3 analogue of the Lai–Sprang descent fails at its base case

Let `ζ₀` be a primitive `3^r`-th root of unity in a field `F` (`r ≥ 1`), and
`R(u) = ∑_{0 < k < 3^r, 3 ∤ k} ζ₀^{ku}` (the sum of `ζ^u` over all primitive `3^r`-th roots `ζ`).
For `c ∈ F` let `a(0) = 0`, `a(3u) = a(u)`, `a(3u+i) = c·R(u)` (`i = 1, 2`).  With `H = 3^{r-1}`,
`a(n + 3^r) = a(n)` for `2H < n ≤ 5H`; hence `Q = t^{3^r} - 1`, `m = 2H` satisfy
`(t^{3^r} - 1) ∣ Q` and all windows `T(Q, m+k) = 0`, `1 ≤ k ≤ deg Q`.
-/
import LaiSprang
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Field.GeomSum

open Polynomial Finset

namespace LaiSprang.Base3

variable {F : Type*} [Field F]

/-- Exponents of the primitive `3^r`-th roots: `0 ≤ k < 3^r`, `3 ∤ k`. -/
def units3 (r : ℕ) : Finset ℕ := (range (3 ^ r)).filter (fun k => ¬ 3 ∣ k)

/-- `R(u) = ∑_{ζ primitive 3^r-th root} ζ^u`. -/
noncomputable def R (ζ₀ : F) (r u : ℕ) : F := ∑ k ∈ units3 r, ζ₀ ^ (k * u)

lemma sum_units3 (r : ℕ) (hr : 1 ≤ r) (f : ℕ → F) :
    ∑ k ∈ units3 r, f k = ∑ k ∈ range (3 ^ r), f k - ∑ j ∈ range (3 ^ (r - 1)), f (3 * j) := by
  have h3 : 3 ^ r = 3 * 3 ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hsplit := Finset.sum_filter_add_sum_filter_not (range (3 ^ r)) (fun k => 3 ∣ k) f
  have himg : (range (3 ^ r)).filter (fun k => 3 ∣ k) = (range (3 ^ (r - 1))).image (3 * ·) := by
    ext k
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hk, j, rfl⟩
      exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by omega, dvd_mul_right 3 j⟩
  rw [himg, Finset.sum_image (fun a _ b _ h => by simpa using h)] at hsplit
  unfold units3
  rw [← hsplit]
  ring

lemma geom_zero {x : F} {n : ℕ} (hx : x ^ n = 1) (hx1 : x ≠ 1) : ∑ k ∈ range n, x ^ k = 0 := by
  rw [geom_sum_eq hx1, hx, sub_self, zero_div]

lemma R_eq_zero {ζ₀ : F} {r : ℕ} (hζ : IsPrimitiveRoot ζ₀ (3 ^ r)) (hr : 1 ≤ r) (u : ℕ)
    (hu : ¬ 3 ^ (r - 1) ∣ u) : R ζ₀ r u = 0 := by
  have h3 : 3 ^ r = 3 * 3 ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  unfold R
  rw [sum_units3 r hr]
  have e1 : ∀ k, ζ₀ ^ (k * u) = (ζ₀ ^ u) ^ k := fun k => by rw [← pow_mul, mul_comm]
  have e2 : ∀ j, (ζ₀ ^ u) ^ (3 * j) = ((ζ₀ ^ u) ^ 3) ^ j := fun j => pow_mul _ _ _
  simp only [e1, e2]
  have hx : (ζ₀ ^ u) ^ (3 ^ r) = 1 := by
    rw [← pow_mul, hζ.pow_eq_one_iff_dvd]; exact Dvd.intro_left u rfl
  have hx1 : ζ₀ ^ u ≠ 1 := by
    intro h
    rw [hζ.pow_eq_one_iff_dvd] at h
    exact hu (Dvd.dvd.trans (Dvd.intro_left 3 h3.symm) h)
  have hy : ((ζ₀ ^ u) ^ 3) ^ (3 ^ (r - 1)) = 1 := by
    rw [← pow_mul, ← pow_mul, hζ.pow_eq_one_iff_dvd]
    exact ⟨u, by rw [h3]; ring⟩
  have hy1 : (ζ₀ ^ u) ^ 3 ≠ 1 := by
    intro h
    rw [← pow_mul, hζ.pow_eq_one_iff_dvd, h3, mul_comm 3 (3 ^ (r - 1))] at h
    exact hu (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h)
  rw [geom_zero hx hx1, geom_zero hy hy1, sub_zero]

lemma R_H_eq_R_2H {ζ₀ : F} {r : ℕ} (hζ : IsPrimitiveRoot ζ₀ (3 ^ r)) (hr : 1 ≤ r) :
    R ζ₀ r (3 ^ (r - 1)) = R ζ₀ r (2 * 3 ^ (r - 1)) := by
  have h3 : 3 ^ r = 3 * 3 ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  set H := 3 ^ (r - 1) with hH
  have hζ0 : ζ₀ ≠ 0 := hζ.ne_zero (by positivity)
  unfold R
  have mem : ∀ k, k ∈ units3 r ↔ k < 3 ^ r ∧ ¬ 3 ∣ k := fun k => by
    simp [units3]
  have hmaps : ∀ k, k < 3 ^ r ∧ ¬ 3 ∣ k → 3 ^ r - k < 3 ^ r ∧ ¬ 3 ∣ 3 ^ r - k := by
    rintro k ⟨hk1, hk2⟩
    have hk0 : k ≠ 0 := by rintro rfl; exact hk2 (dvd_zero 3)
    refine ⟨by omega, fun h => hk2 ?_⟩
    have h3r : 3 ∣ 3 ^ r := dvd_pow_self 3 (by omega)
    have := Nat.dvd_sub h3r h
    rwa [Nat.sub_sub_self hk1.le] at this
  apply Finset.sum_nbij' (fun k => 3 ^ r - k) (fun k => 3 ^ r - k)
  · intro k hk
    exact (mem _).2 (hmaps k ((mem k).1 hk))
  · intro k hk
    exact (mem _).2 (hmaps k ((mem k).1 hk))
  · intro k hk
    exact Nat.sub_sub_self ((mem k).1 hk).1.le
  · intro k hk
    exact Nat.sub_sub_self ((mem k).1 hk).1.le
  · intro k hk
    have hk1 := ((mem k).1 hk).1
    obtain ⟨d, hd⟩ : ∃ d, 3 ^ r = k + d := ⟨3 ^ r - k, by omega⟩
    have hsub : 3 ^ r - k = d := by omega
    rw [hsub]
    set w := ζ₀ ^ (k * H) with hw
    have hw0 : w ≠ 0 := pow_ne_zero _ hζ0
    have hw3 : w * w ^ 2 = 1 := by
      rw [hw, ← pow_mul, ← pow_add, hζ.pow_eq_one_iff_dvd]
      exact ⟨k, by rw [h3]; ring⟩
    have hR : ζ₀ ^ (d * (2 * H)) * w ^ 2 = 1 := by
      rw [hw, ← pow_mul, ← pow_add, hζ.pow_eq_one_iff_dvd]
      exact ⟨2 * H, by rw [hd]; ring⟩
    exact mul_right_cancel₀ (pow_ne_zero 2 hw0) (hw3.trans hR.symm)

/-- The coefficient sequence `a(0) = 0`, `a(3u) = a(u)`, `a(3u+i) = c·R(u)`. -/
noncomputable def a3 (ζ₀ : F) (r : ℕ) (c : F) : ℕ → F
  | 0 => 0
  | (n + 1) => if (n + 1) % 3 = 0 then a3 ζ₀ r c ((n + 1) / 3) else c * R ζ₀ r ((n + 1) / 3)
decreasing_by omega

variable (ζ₀ : F) (r : ℕ) (c : F)

lemma a3_mul3 (u : ℕ) : a3 ζ₀ r c (3 * u) = a3 ζ₀ r c u := by
  rcases u with _ | u
  · simp
  · rw [show 3 * (u + 1) = (3 * u + 2) + 1 by ring, a3, if_pos (by omega)]
    congr 1
    omega

lemma a3_mod (u i : ℕ) (hi : i = 1 ∨ i = 2) : a3 ζ₀ r c (3 * u + i) = c * R ζ₀ r u := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [show 3 * u + (i' + 1) = (3 * u + i') + 1 by ring, a3, if_neg (by omega)]
  congr 2
  omega

lemma a3_pow_mul (j m : ℕ) : a3 ζ₀ r c (3 ^ j * m) = a3 ζ₀ r c m := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_assoc, a3_mul3, ih]

/-- **Theorem B (periodicity).**  `a(n + 3^r) = a(n)` for `2·3^{r-1} < n ≤ 5·3^{r-1}`. -/
theorem base_case_periodic {ζ₀ : F} {r : ℕ} (hζ : IsPrimitiveRoot ζ₀ (3 ^ r)) (hr : 1 ≤ r) (c : F)
    (n : ℕ) (h1 : 2 * 3 ^ (r - 1) < n) (h2 : n ≤ 5 * 3 ^ (r - 1)) :
    a3 ζ₀ r c (n + 3 ^ r) = a3 ζ₀ r c n := by
  set H := 3 ^ (r - 1) with hH
  have hH1 : 1 ≤ H := Nat.one_le_pow _ _ (by norm_num)
  have h3 : 3 ^ r = 3 * H := by rw [hH, ← pow_succ']; congr 1; omega
  obtain ⟨j, m, hm3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show n ≠ 0 by omega) 3 (by norm_num)
  have hm0 : m ≠ 0 := by rintro rfl; simp at h1
  obtain ⟨u, i, rfl, hi12⟩ : ∃ u i, m = 3 * u + i ∧ (i = 1 ∨ i = 2) :=
    ⟨m / 3, m % 3, by omega, by omega⟩
  rcases Nat.lt_or_ge j r with hjr | hjr
  · rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · -- j = 0
      subst hj0
      simp only [pow_zero, one_mul] at h1 h2 ⊢
      rw [h3, show 3 * u + i + 3 * H = 3 * (u + H) + i by ring, a3_mod _ _ _ _ _ hi12,
        a3_mod _ _ _ _ _ hi12]
      congr 1
      have hu1 : 1 ≤ u := by omega
      have hu2 : u < 2 * H := by omega
      by_cases hdiv : H ∣ u
      · obtain ⟨t, ht⟩ := hdiv
        have ht1 : t = 1 := by
          rcases t with _ | _ | t
          · simp [ht] at hu1
          · rfl
          · have : H * (t + 1 + 1) ≥ H * 2 := Nat.mul_le_mul_left _ (by omega)
            omega
        subst ht1
        rw [ht, mul_one, show H + H = 2 * H by ring]
        exact (R_H_eq_R_2H hζ hr).symm
      · have hdiv' : ¬ H ∣ u + H := fun h => hdiv ((Nat.dvd_add_left (dvd_refl H)).mp h)
        rw [R_eq_zero hζ hr _ hdiv, R_eq_zero hζ hr _ hdiv']
    · -- 1 ≤ j ≤ r - 1
      have hAB : H = 3 ^ j * 3 ^ (r - 1 - j) := by rw [hH, ← pow_add]; congr 1; omega
      have hA3 : 3 ≤ 3 ^ j := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj0
      have hB1 : 1 ≤ 3 ^ (r - 1 - j) := Nat.one_le_pow _ _ (by norm_num)
      rw [h3, hAB, show 3 ^ j * (3 * u + i) + 3 * (3 ^ j * 3 ^ (r - 1 - j)) =
        3 ^ j * (3 * (u + 3 ^ (r - 1 - j)) + i) by ring, a3_pow_mul, a3_pow_mul,
        a3_mod _ _ _ _ _ hi12, a3_mod _ _ _ _ _ hi12]
      rw [hAB] at h1 h2
      generalize 3 ^ j = A at *
      generalize 3 ^ (r - 1 - j) = B at *
      have hApos : 0 < A := by omega
      have hle : 3 * u + i ≤ 5 * B := by
        have : A * (3 * u + i) ≤ A * (5 * B) := by
          linarith [show 5 * (A * B) = A * (5 * B) by ring]
        exact Nat.le_of_mul_le_mul_left this hApos
      have hlt : 2 * B < 3 * u + i := by
        have : A * (2 * B) < A * (3 * u + i) := by
          linarith [show 2 * (A * B) = A * (2 * B) by ring]
        exact Nat.lt_of_mul_lt_mul_left this
      have hu1 : 1 ≤ u := by omega
      have huB : u + B < 3 * B := by omega
      have h3B : 3 * B ≤ A * B := Nat.mul_le_mul_right B hA3
      have nd1 : ¬ H ∣ u := fun h => by
        have := Nat.le_of_dvd (by omega) h; omega
      have nd2 : ¬ H ∣ u + B := fun h => by
        have := Nat.le_of_dvd (by omega) h; omega
      rw [R_eq_zero hζ hr _ nd1, R_eq_zero hζ hr _ nd2]
  · -- j ≥ r: then n = 3^r
    have hjr' : j = r := by
      have hle : 3 ^ r ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hjr
      have hlt : 3 ^ j < 3 ^ (r + 1) := by
        have : 3 ^ j ≤ 3 ^ j * (3 * u + i) := Nat.le_mul_of_pos_right _ (by omega)
        rw [pow_succ, h3]
        omega
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).mp hlt
      omega
    rw [hjr'] at h1 h2 ⊢
    have hm1 : 3 * u + i = 1 := by
      rw [h3] at h2
      have hlt2 : 3 * u + i < 2 := by
        by_contra hc
        push_neg at hc
        have := Nat.mul_le_mul_left (3 * H) hc
        omega
      omega
    rw [hm1]
    rw [show 3 ^ r * 1 + 3 ^ r = 3 ^ r * 2 by ring, a3_pow_mul, a3_pow_mul,
      show (2 : ℕ) = 3 * 0 + 2 by rfl, show (1 : ℕ) = 3 * 0 + 1 by rfl, a3_mod _ _ _ _ _ (Or.inr rfl),
      a3_mod _ _ _ _ _ (Or.inl rfl)]

/-- **Theorem B.**  `Q = t^{3^r} - 1`, `m = 2·3^{r-1}`: `(t^{3^r}-1) ∣ Q` and every window
`T(Q, m+k)`, `1 ≤ k ≤ deg Q`, vanishes.  So the base-3 analogue of Lai–Sprang Prop. 2.3 is false. -/
theorem base3_prop23_fails {ζ₀ : F} {r : ℕ} (hζ : IsPrimitiveRoot ζ₀ (3 ^ r)) (hr : 1 ≤ r)
    (c : F) :
    ∃ (Q : F[X]) (m : ℕ), Q ≠ 0 ∧ (X ^ (3 ^ r) - C 1 : F[X]) ∣ Q ∧
      ∀ k, 1 ≤ k → k ≤ Q.natDegree → T (a3 ζ₀ r c) Q (m + k) = 0 := by
  refine ⟨X ^ (3 ^ r) - C 1, 2 * 3 ^ (r - 1), X_pow_sub_C_ne_zero (by positivity) 1,
    dvd_refl _, ?_⟩
  intro k hk1 hk2
  rw [natDegree_X_pow_sub_C] at hk2
  have h3 : 3 ^ r = 3 * 3 ^ (r - 1) := by rw [← pow_succ']; congr 1; omega
  rw [sub_eq_add_neg, ← C_neg, T_add, X_pow_eq_monomial, T_monomial, ← monomial_zero_left,
    T_monomial, one_mul, add_zero,
    base_case_periodic hζ hr c _ (by omega) (by omega)]
  ring

end LaiSprang.Base3
