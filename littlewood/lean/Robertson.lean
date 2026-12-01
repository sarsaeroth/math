/-
# Robertson's reduction (Lai–Sprang Lemma 2.1) for the series Λ, and Theorem 1.2 for general P(t)

We work in `K((t⁻¹)) = LaurentSeries K` (variable `X = t⁻¹`).  For `P ∈ K[t]` of degree `d ≥ 1`,
`Λ(P(t)) = ∑ₙ lam(n) P(t)^{-n}` is `heval x Λ` where `x = P(t)⁻¹ = t^{-d} · (reverse P)(t⁻¹)⁻¹`.
-/
import LaiSprang
import Mathlib.RingTheory.HahnSeries.HEval

open Polynomial Finset

namespace LaiSprang

variable {K : Type*} [Field K]

/-! ### `tpoly` is the evaluation `t ↦ X⁻¹` -/

/-- `t = X⁻¹` in `LaurentSeries K`. -/
noncomputable abbrev tt : LaurentSeries K := HahnSeries.single (-1 : ℤ) 1

lemma tpoly_eq_aeval (Q : K[X]) : tpoly Q = Polynomial.aeval (tt (K := K)) Q := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
  unfold tpoly
  rw [Polynomial.sum_def, Polynomial.sum_def]
  apply Finset.sum_congr rfl
  intro j _
  rw [HahnSeries.single_pow, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
    HahnSeries.single_mul_single]
  simp

lemma tpoly_mul (Q R : K[X]) : tpoly (Q * R) = tpoly Q * tpoly R := by
  simp only [tpoly_eq_aeval, map_mul]

lemma tpoly_pow (Q : K[X]) (n : ℕ) : tpoly (Q ^ n) = tpoly Q ^ n := by
  simp only [tpoly_eq_aeval, map_pow]

lemma tpoly_X_pow (j : ℕ) : tpoly ((X : K[X]) ^ j) = HahnSeries.single (-(j : ℤ)) (1 : K) := by
  rw [tpoly_eq_aeval, map_pow, Polynomial.aeval_X, HahnSeries.single_pow]
  simp

lemma tpoly_comp (M P : K[X]) : tpoly (M.comp P) = Polynomial.aeval (tpoly P) M := by
  rw [tpoly_eq_aeval, tpoly_eq_aeval, Polynomial.aeval_comp]

lemma tpoly_coeff_pos (Q : K[X]) (i : ℤ) (hi : 0 < i) : (tpoly Q).coeff i = 0 := by
  have h := tpoly_mul_coeff Q 1 i
  rw [mul_one] at h
  rw [h, Polynomial.sum_def]
  apply Finset.sum_eq_zero
  intro j _
  rw [HahnSeries.coeff_one, if_neg (by omega), mul_zero]

lemma tpoly_coeff (Q : K[X]) (i : ℤ) :
    (tpoly Q).coeff i = if i ≤ 0 then Q.coeff (-i).toNat else 0 := by
  split_ifs with hi
  · unfold tpoly
    rw [Polynomial.sum_def, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_single]
    rw [Finset.sum_eq_single (-i).toNat]
    · rw [if_pos (by omega)]
    · intro j _ hj
      rw [if_neg (by omega)]
    · intro hj
      rw [if_pos (by omega)]
      exact Polynomial.notMem_support_iff.mp hj
  · exact tpoly_coeff_pos Q i (by omega)

/-! ### `x = P(t)⁻¹` -/

variable (P : K[X])

/-- The power series `(reverse P)(X)⁻¹`; its constant term is `(lead P)⁻¹ ≠ 0`. -/
noncomputable def revInv : PowerSeries K := ((P.reverse : K[X]) : PowerSeries K)⁻¹

/-- `x = P(t)⁻¹ = X^d · (reverse P)(X)⁻¹`. -/
noncomputable def xinv : LaurentSeries K :=
  HahnSeries.single (P.natDegree : ℤ) 1 * ((revInv P : PowerSeries K) : LaurentSeries K)

lemma tpoly_eq_single_mul_rev :
    tpoly P = HahnSeries.single (-(P.natDegree : ℤ)) 1 *
      (((P.reverse : K[X]) : PowerSeries K) : LaurentSeries K) := by
  ext i
  rw [tpoly_coeff, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, PowerSeries.coeff_coe,
    Polynomial.coeff_coe, Polynomial.coeff_reverse]
  by_cases h1 : i + P.natDegree < 0
  · rw [if_pos h1, if_pos (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [if_neg h1]
    by_cases h2 : i ≤ 0
    · rw [if_pos h2, revAt_le (by omega)]
      congr 1
      omega
    · rw [if_neg h2]
      have : (revAt P.natDegree) (i + P.natDegree).natAbs = (i + P.natDegree).natAbs := by
        rw [← revAtFun_eq]
        unfold revAtFun
        rw [if_neg (by omega)]
      rw [this]
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma constantCoeff_rev (hP : P ≠ 0) :
    PowerSeries.constantCoeff ((P.reverse : K[X]) : PowerSeries K) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coeff_zero_reverse]
  exact leadingCoeff_ne_zero.mpr hP

lemma xinv_mul_tpoly (hP : P ≠ 0) : xinv P * tpoly P = 1 := by
  rw [xinv, tpoly_eq_single_mul_rev,
    show ∀ a b c d : LaurentSeries K, a * b * (c * d) = (a * c) * (b * d) by intros; ring,
    HahnSeries.single_mul_single,
    ← map_mul, revInv, PowerSeries.inv_mul_cancel _ (constantCoeff_rev P hP)]
  simp

lemma xinv_orderTop_pos (hP : 0 < P.natDegree) : 0 < (xinv P).orderTop := by
  have h1 : ((1 : ℤ) : WithTop ℤ) ≤ (xinv P).orderTop := by
    rw [HahnSeries.le_orderTop_iff_forall]
    intro j hj
    rw [xinv, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe,
      if_pos (by have := WithTop.coe_lt_coe.mp hj; omega)]
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr one_pos) h1

/-! ### `Λ(P(t))` and the window lemma -/

variable {P}

/-- `Λ_a(P(t)) = ∑ₙ a(n) P(t)^{-n}`. -/
noncomputable def lamP (a : ℕ → K) (P : K[X]) : LaurentSeries K :=
  PowerSeries.heval (xinv P) (PowerSeries.mk a)

lemma aeval_eq_heval (hx : 0 < (xinv P).orderTop) (q : K[X]) :
    Polynomial.aeval (xinv P) q = PowerSeries.heval (xinv P) (q : PowerSeries K) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, Polynomial.coe_add, map_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X, map_mul, map_pow,
      PowerSeries.heval_X _ hx, PowerSeries.heval_C]
    congr 1
    ext g
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_smul,
      HahnSeries.coeff_one, HahnSeries.coeff_single]
    by_cases hg : g = 0 <;> simp [hg]

lemma xinv_pow_mul_aeval (hP : P ≠ 0) (M : K[X]) :
    xinv P ^ M.natDegree * Polynomial.aeval (tpoly P) M = Polynomial.aeval (xinv P) M.reverse := by
  letI : Invertible (tpoly P) :=
    ⟨xinv P, xinv_mul_tpoly P hP, by rw [mul_comm]; exact xinv_mul_tpoly P hP⟩
  have h := Polynomial.eval₂_reverse_mul_pow (algebraMap K (LaurentSeries K)) (tpoly P) M
  have hinv : ⅟(tpoly P) = xinv P := rfl
  rw [hinv] at h
  rw [Polynomial.aeval_def, Polynomial.aeval_def, ← h,
    show ∀ u v w : LaurentSeries K, u ^ M.natDegree * (v * w ^ M.natDegree) =
      v * (u * w) ^ M.natDegree by intros; ring,
    xinv_mul_tpoly P hP, one_pow, mul_one]

/-- `HM a M = ∑_{s ≥ 1} T a M s · Xˢ`: the windows of `M` against `a`. -/
noncomputable def HM (a : ℕ → K) (M : K[X]) : PowerSeries K :=
  PowerSeries.mk fun s => if s = 0 then 0 else T a M s

lemma coe_rev_eq_sum (M : K[X]) :
    ((M.reverse : K[X]) : PowerSeries K) =
      ∑ u ∈ range (M.natDegree + 1), PowerSeries.C (M.reverse.coeff u) * PowerSeries.X ^ u := by
  ext n
  rw [Polynomial.coeff_coe, map_sum]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simp only [mem_range, not_lt] at h
    exact coeff_eq_zero_of_natDegree_lt (by have := reverse_natDegree_le M; omega)

lemma coeff_rev_mul (a : ℕ → K) (M : K[X]) (s : ℕ) :
    PowerSeries.coeff (M.natDegree + s) (((M.reverse : K[X]) : PowerSeries K) * PowerSeries.mk a) =
      T a M s := by
  rw [coe_rev_eq_sum, Finset.sum_mul, map_sum]
  simp only [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  unfold T
  rw [Polynomial.sum_over_range M (fun n => by simp), ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [mem_range] at hu
  rw [if_pos (by omega), coeff_reverse, revAt_le (by omega)]
  congr 2 <;> omega

lemma window_P (hP : P ≠ 0) (hx : 0 < (xinv P).orderTop) (a : ℕ → K) (M : K[X]) (i : ℕ)
    (hi : 1 ≤ i) :
    (tpoly (M.comp P) * lamP a P).coeff (i : ℤ) =
      (PowerSeries.heval (xinv P) (HM a M)).coeff (i : ℤ) := by
  set D := M.natDegree with hD
  set x := xinv P with hxdef
  set W := ((M.reverse : K[X]) : PowerSeries K) * PowerSeries.mk a with hWdef
  have hW : W = ((PowerSeries.trunc (D + 1) W : K[X]) : PowerSeries K) +
      PowerSeries.X ^ D * HM a M := by
    ext n
    rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_trunc, PowerSeries.coeff_X_pow_mul', HM,
      PowerSeries.coeff_mk]
    by_cases h : n < D + 1
    · rw [if_pos h]
      by_cases hDn : D ≤ n
      · rw [if_pos hDn, if_pos (by omega : n - D = 0)]
        simp
      · rw [if_neg hDn]
        simp
    · rw [if_neg h, if_pos (by omega), if_neg (by omega), zero_add, hWdef,
        show n = D + (n - D) by omega, coeff_rev_mul]
      congr 1
      omega
  -- the polynomial part `P(t)^D · (trunc W)(x)` is a polynomial in `t`
  set q := PowerSeries.trunc (D + 1) W with hq
  have hpoly : tpoly P ^ D * Polynomial.aeval x q =
      tpoly (∑ s ∈ range (D + 1), C (q.coeff s) * P ^ (D - s)) := by
    rw [aeval_eq_sum_range' (PowerSeries.natDegree_trunc_lt W D) x, Finset.mul_sum]
    conv_rhs => rw [tpoly_eq_aeval, map_sum]
    apply Finset.sum_congr rfl
    intro s hs
    simp only [mem_range] at hs
    conv_rhs => rw [map_mul, map_pow, Polynomial.aeval_C, ← tpoly_eq_aeval]
    rw [Algebra.smul_def, ← pow_sub_mul_pow (tpoly P) (show s ≤ D by omega)]
    rw [show ∀ u v w y : LaurentSeries K, u * v * (w * y) = w * u * (v * y) by intros; ring,
      ← mul_pow, mul_comm (tpoly P) x, hxdef, xinv_mul_tpoly P hP, one_pow, mul_one]
  have key : tpoly (M.comp P) * lamP a P =
      tpoly P ^ D * Polynomial.aeval x q + PowerSeries.heval x (HM a M) := by
    have h1 : tpoly (M.comp P) * lamP a P =
        tpoly P ^ D * (x ^ D * Polynomial.aeval (tpoly P) M) * lamP a P := by
      rw [tpoly_comp, ← mul_assoc (tpoly P ^ D), ← mul_pow, mul_comm (tpoly P) x, hxdef,
        xinv_mul_tpoly P hP, one_pow, one_mul]
    rw [h1, hxdef, xinv_pow_mul_aeval hP, aeval_eq_heval hx, lamP, mul_assoc, ← map_mul]
    change tpoly P ^ D * PowerSeries.heval (xinv P) W = _
    rw [hW, map_add, map_mul, map_pow, PowerSeries.heval_X _ hx, ← aeval_eq_heval hx, mul_add,
      ← mul_assoc (tpoly P ^ D) (xinv P ^ D), ← mul_pow, mul_comm (tpoly P) (xinv P),
      xinv_mul_tpoly P hP, one_pow, one_mul]
  rw [key, HahnSeries.coeff_add, hpoly, tpoly_coeff_pos _ _ (by omega), zero_add]

/-! ### Orders of `heval x H` -/

lemma xinv_pow_coeff (n : ℕ) (g : ℤ) :
    (xinv P ^ n).coeff g = if g < ((n * P.natDegree : ℕ) : ℤ) then 0 else
      PowerSeries.coeff (g - ((n * P.natDegree : ℕ) : ℤ)).natAbs (revInv P ^ n) := by
  rw [xinv, mul_pow, HahnSeries.single_pow, one_pow, ← map_pow, HahnSeries.coeff_single_mul,
    one_mul, PowerSeries.coeff_coe]
  have e : n • (P.natDegree : ℤ) = ((n * P.natDegree : ℕ) : ℤ) := by
    rw [nsmul_eq_mul]; push_cast; ring
  rw [e]
  simp only [sub_neg]

lemma heval_coeff_eq (hx : 0 < (xinv P).orderTop) (H : PowerSeries K) (g : ℤ) :
    (PowerSeries.heval (xinv P) H).coeff g = ∑ᶠ n, PowerSeries.coeff n H * (xinv P ^ n).coeff g := by
  rw [PowerSeries.coeff_heval]
  congr 1
  ext n
  rw [HahnSeries.SummableFamily.coeff_def,
    HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos hx, HahnSeries.coeff_smul,
    smul_eq_mul]

lemma heval_order (hP : 1 ≤ P.natDegree) (hx : 0 < (xinv P).orderTop) (H : PowerSeries K) (o : ℕ)
    (hlow : ∀ n < o, PowerSeries.coeff n H = 0) (ho : PowerSeries.coeff o H ≠ 0) :
    (∀ g : ℤ, g < ((o * P.natDegree : ℕ) : ℤ) → (PowerSeries.heval (xinv P) H).coeff g = 0) ∧
      (PowerSeries.heval (xinv P) H).coeff ((o * P.natDegree : ℕ) : ℤ) ≠ 0 := by
  have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt hP
  constructor
  · intro g hg
    rw [heval_coeff_eq hx]
    apply finsum_eq_zero_of_forall_eq_zero
    intro n
    by_cases hn : n < o
    · rw [hlow n hn, zero_mul]
    · have hle : o * P.natDegree ≤ n * P.natDegree := Nat.mul_le_mul_right _ (by omega)
      rw [xinv_pow_coeff, if_pos (lt_of_lt_of_le hg (by exact_mod_cast hle)), mul_zero]
  · rw [heval_coeff_eq hx, finsum_eq_single _ o]
    · rw [xinv_pow_coeff, if_neg (lt_irrefl _), sub_self, Int.natAbs_zero,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, revInv,
        PowerSeries.constantCoeff_inv]
      exact mul_ne_zero ho (pow_ne_zero _ (inv_ne_zero (constantCoeff_rev P hP0)))
    · intro n hn
      rcases lt_or_gt_of_ne hn with h | h
      · rw [hlow n h, zero_mul]
      · have hlt : o * P.natDegree < n * P.natDegree := Nat.mul_lt_mul_of_pos_right h (by omega)
        rw [xinv_pow_coeff, if_pos (by exact_mod_cast hlt), mul_zero]

/-! ### Base-`P` decomposition `N = ∑_{j<d} t^j Ñ_j(P(t))` -/

lemma base_P (hP : 1 ≤ P.natDegree) : ∀ n (N : K[X]), N.natDegree = n →
    ∃ Nt : ℕ → K[X], N = ∑ j ∈ range P.natDegree, X ^ j * (Nt j).comp P ∧
      ∀ j, Nt j ≠ 0 → P.natDegree * (Nt j).natDegree + j ≤ N.natDegree := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro N hN
  have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt hP
  have hdiv : P * (N / P) + N % P = N := EuclideanDomain.div_add_mod N P
  have hr : (N % P).natDegree < P.natDegree := natDegree_mod_lt N (by omega)
  have hrsum : N % P = ∑ j ∈ range P.natDegree, X ^ j * (C ((N % P).coeff j)).comp P := by
    conv_lhs => rw [as_sum_range' (N % P) P.natDegree hr]
    apply Finset.sum_congr rfl
    intro j _
    rw [C_comp, ← C_mul_X_pow_eq_monomial, mul_comm]
  by_cases hq : N / P = 0
  · rw [hq, mul_zero, zero_add] at hdiv
    refine ⟨fun j => C ((N % P).coeff j), ?_, ?_⟩
    · rw [← hrsum, hdiv]
    · intro j hj
      rw [natDegree_C, mul_zero, zero_add]
      have hcoeff : (N % P).coeff j ≠ 0 := fun h => hj (by simp [h])
      have := le_natDegree_of_ne_zero hcoeff
      rw [hdiv] at this
      exact this
  · have hdegN : N.natDegree = P.natDegree + (N / P).natDegree := by
      conv_lhs => rw [← hdiv]
      rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_mul hP0 hq]
      rw [natDegree_mul hP0 hq]
      omega
    obtain ⟨Nq, hNq, hbd⟩ := ih (N / P).natDegree (by omega) (N / P) rfl
    refine ⟨fun j => C ((N % P).coeff j) + X * Nq j, ?_, ?_⟩
    · conv_lhs => rw [← hdiv, hNq, hrsum]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [add_comp, mul_comp, X_comp]
      ring
    · intro j hj
      by_cases hz : Nq j = 0
      · have hcoeff : (N % P).coeff j ≠ 0 := fun h => hj (by simp [hz, h])
        have := le_natDegree_of_ne_zero hcoeff
        simp only [hz, mul_zero, add_zero, natDegree_C]
        omega
      · have hdeg : (C ((N % P).coeff j) + X * Nq j).natDegree = (Nq j).natDegree + 1 := by
          rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_X_mul hz]
          rw [natDegree_X_mul hz, natDegree_C]
          omega
        rw [hdeg, hdegN, mul_add, mul_one]
        have := hbd j hz
        omega

/-! ### Robertson's reduction for `Λ` -/

/-- **Robertson's lemma (Lai–Sprang Lemma 2.1), for series `Λ_a`.**  If every nonzero `M` has a
nonzero window `T a M (m+s)` with `1 ≤ s ≤ deg M + B` (i.e. `Λ_a` fails `t`-LC with constant
`2^{-B}`), then for every `N ≠ 0` and `k`, `⟨N P^k Λ_a(P)⟩` has a nonzero coefficient at some
`t^{-i}`, `1 ≤ i ≤ deg N + deg P · B`. -/
theorem robertson (a : ℕ → K) (hP : 1 ≤ P.natDegree) (B : ℕ)
    (hwin : ∀ M : K[X], M ≠ 0 → ∀ m : ℕ, ∃ s, 1 ≤ s ∧ s ≤ M.natDegree + B ∧ T a M (m + s) ≠ 0)
    (N : K[X]) (hN : N ≠ 0) (k : ℕ) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ N.natDegree + P.natDegree * B ∧
      (tpoly (N * P ^ k) * lamP a P).coeff (i : ℤ) ≠ 0 := by
  classical
  have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt hP
  have hx := xinv_orderTop_pos P hP
  obtain ⟨Nt, hNt, hbd⟩ := base_P hP _ N rfl
  set d := P.natDegree with hd
  set H : ℕ → PowerSeries K := fun j => HM a (Nt j * X ^ k) with hH
  -- coefficient formula
  have hcoeff : ∀ i : ℕ, 1 ≤ i → (tpoly (N * P ^ k) * lamP a P).coeff (i : ℤ) =
      ∑ j ∈ range d, (PowerSeries.heval (xinv P) (H j)).coeff ((i + j : ℕ) : ℤ) := by
    intro i hi
    have e : tpoly (N * P ^ k) =
        ∑ j ∈ range d, HahnSeries.single (-(j : ℤ)) (1 : K) * tpoly ((Nt j * X ^ k).comp P) := by
      conv_lhs => rw [hNt, Finset.sum_mul, tpoly_eq_aeval, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← tpoly_X_pow, tpoly_eq_aeval, tpoly_eq_aeval]
      simp only [map_mul, mul_comp, X_pow_comp, map_pow]
      ring
    rw [e, Finset.sum_mul, HahnSeries.coeff_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add,
      show (i : ℤ) + (j : ℤ) = ((i + j : ℕ) : ℤ) by push_cast; ring,
      window_P hP0 hx a _ (i + j) (by omega)]
  -- orders
  have hex : ∀ j, Nt j ≠ 0 → ∃ s, PowerSeries.coeff s (H j) ≠ 0 := by
    intro j hj
    obtain ⟨s, hs1, _, hs⟩ := hwin (Nt j) hj k
    refine ⟨s, ?_⟩
    simp only [hH, HM, PowerSeries.coeff_mk, if_neg (show s ≠ 0 by omega)]
    rw [mul_comm, T_X_pow_mul, add_comm]
    exact hs
  let o : ℕ → ℕ := fun j => if h : Nt j ≠ 0 then Nat.find (hex j h) else 0
  have ho_spec : ∀ j (h : Nt j ≠ 0), PowerSeries.coeff (o j) (H j) ≠ 0 := by
    intro j h
    simp only [o, dif_pos h]
    exact Nat.find_spec (hex j h)
  have ho_min : ∀ j (h : Nt j ≠ 0), ∀ n < o j, PowerSeries.coeff n (H j) = 0 := by
    intro j h n hn
    simp only [o, dif_pos h] at hn
    have := Nat.find_min (hex j h) hn
    push_neg at this
    exact this
  have ho_pos : ∀ j (h : Nt j ≠ 0), 1 ≤ o j := by
    intro j h
    by_contra h0
    have h0' : o j = 0 := by omega
    have := ho_spec j h
    rw [h0'] at this
    simp [hH, HM] at this
  have ho_le : ∀ j (h : Nt j ≠ 0), o j ≤ (Nt j).natDegree + B := by
    intro j h
    obtain ⟨s, hs1, hs2, hs⟩ := hwin (Nt j) h k
    have hs' : PowerSeries.coeff s (H j) ≠ 0 := by
      simp only [hH, HM, PowerSeries.coeff_mk, if_neg (show s ≠ 0 by omega)]
      rw [mul_comm, T_X_pow_mul, add_comm]
      exact hs
    have : o j ≤ s := by
      simp only [o, dif_pos h]
      exact Nat.find_min' (hex j h) hs'
    omega
  -- the set of nonzero parts
  set J := (range d).filter (fun j => Nt j ≠ 0) with hJ
  have hJne : J.Nonempty := by
    by_contra hJe
    rw [Finset.not_nonempty_iff_eq_empty] at hJe
    apply hN
    rw [hNt]
    apply Finset.sum_eq_zero
    intro j hj
    have : Nt j = 0 := by
      by_contra hne
      have : j ∈ J := by rw [hJ, Finset.mem_filter]; exact ⟨hj, hne⟩
      rw [hJe] at this
      simp at this
    rw [this, zero_comp, mul_zero]
  obtain ⟨j0, hj0J, hmin⟩ := J.exists_min_image (fun j => d * o j - j) hJne
  rw [hJ, Finset.mem_filter, mem_range] at hj0J
  obtain ⟨hj0d, hj0⟩ := hj0J
  have hA0 : d ≤ d * o j0 := by
    have := Nat.mul_le_mul_left d (ho_pos j0 hj0)
    rwa [mul_one] at this
  refine ⟨d * o j0 - j0, by omega, ?_, ?_⟩
  · have h1 : d * o j0 ≤ d * (Nt j0).natDegree + d * B := by
      rw [← mul_add]; exact Nat.mul_le_mul_left d (ho_le j0 hj0)
    have h2 := hbd j0 hj0
    omega
  · rw [hcoeff _ (by omega), Finset.sum_eq_single j0]
    · rw [show d * o j0 - j0 + j0 = o j0 * d by rw [Nat.sub_add_cancel (by omega), mul_comm]]
      exact (heval_order hP hx (H j0) (o j0) (ho_min j0 hj0) (ho_spec j0 hj0)).2
    · intro j hj hne
      rw [mem_range] at hj
      by_cases hz : Nt j = 0
      · simp [hH, hz, HM, T]
      · have hjJ : j ∈ J := by rw [hJ, Finset.mem_filter, mem_range]; exact ⟨hj, hz⟩
        have hle := hmin j hjJ
        have hAj : d ≤ d * o j := by
          have := Nat.mul_le_mul_left d (ho_pos j hz)
          rwa [mul_one] at this
        -- strictness: equal values force j = j0
        have hlt : d * o j0 - j0 < d * o j - j := by
          rcases Nat.lt_or_eq_of_le hle with h | h
          · exact h
          · exfalso
            apply hne
            have heq : j + d * o j0 = j0 + d * o j := by
              omega
            have := congrArg (· % d) heq
            simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj0d]
              at this
            exact this
        apply (heval_order hP hx (H j) (o j) (ho_min j hz) (ho_spec j hz)).1
        rw [show o j * d = d * o j from mul_comm _ _]
        push_cast
        omega
    · intro h
      exact absurd (mem_range.mpr hj0d) h

end LaiSprang

section Final

open LaiSprang

variable {p r : ℕ} [Fact p.Prime]

/-- **Theorem 1.2 of Lai–Sprang (full form).**  Let `p` be an odd prime, `r = v₂(p-1)`, `K ⊇ 𝔽_p`
any field and `P ∈ K[t]` with `deg P ≥ 1`.  For every `N ≠ 0` and `k ≥ 0`, the fractional part
`⟨N · P^k · Λ(P(t))⟩` has a nonzero coefficient at some `t^{-i}` with
`1 ≤ i ≤ deg N + deg P · 2^{r+1}`.  Writing any nonzero polynomial as `N P^k` with `P ∤ N`, this is
`|N P^k| · |N P^k|_P · |⟨N P^k Λ(P)⟩| ≥ 2^{-2^{r+1} deg P}`: `Λ(P(t))` fails the `P(t)`-adic
Littlewood conjecture. -/
theorem LaiSprang.lai_sprang_P {K₀ : Type*} [Field K₀] [Algebra (ZMod p) K₀] (hr : 1 ≤ r)
    (hp2 : p ≠ 2) (hdvd : 2 ^ r ∣ p - 1) (hndvd : ¬ 2 ^ (r + 1) ∣ p - 1) (P : K₀[X])
    (hP : 1 ≤ P.natDegree) (N : K₀[X]) (hN : N ≠ 0) (k : ℕ) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ N.natDegree + P.natDegree * 2 ^ (r + 1) ∧
      (tpoly (N * P ^ k) *
        lamP (fun n => algebraMap (ZMod p) K₀ (lam (muStar p r) n)) P).coeff (i : ℤ) ≠ 0 :=
  robertson _ hP _ (fun M hM m => by
    by_contra hcon
    push_neg at hcon
    exact lai_sprang_K hr hp2 hdvd hndvd M hM m (fun s hs1 hs2 => hcon s hs1 hs2)) N hN k

end Final


