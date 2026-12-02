import Andrews

/-!
# The Sun–Wang Nahm sum for the Dynkin pair `(B₃, A₁)` (Theorem 2)

With `p = X = q^{1/2}` we prove, in `ℤ⟦X⟧` with the coefficientwise topology,
$$ \sum_{n \in ℕ^3} \frac{p^{2n_1^2+2n_2^2+n_3^2-2n_1n_2-2n_2n_3}}
     {(p^4;p^4)_{n_1}(p^4;p^4)_{n_2}(p^2;p^2)_{n_3}}
   = \frac{(-p;p^2)_\infty(-p^2;p^4)_\infty(-p^3,-p^5;p^8)_\infty}{(p^2;p^4)_\infty}
     + 2p\,\frac{(-p;p^2)_\infty(-p^4;p^4)_\infty(-p,-p^7;p^8)_\infty}{(p^4;p^8)_\infty^2} $$
(`nahm_B3A1`), following `ramanujan/directions/B_nahm_sums.md`, §3.

## Proof

1. (`nahmB_reduction`) Sum over `n₁` (shifted Euler, base `p⁴`) and `n₃` (shifted Euler, base `p²`,
   centred at `m = n₂`), and split `m = 2k + σ`.
2. The even single sum `∑ p^{2k²}(-p²;p⁴)_k(-p;p²)_{2k}/(p⁴;p⁴)_{2k}` is Andrews' `q`-Bailey sum
   with `x = p⁴`, `b = -p`, `c = p²` (`andrewsBailey_mul` with `t = p + p³`).
3. The odd single sum `∑ p^{2k²+2k}(-p⁴;p⁴)_k(-p;p²)_{2k+1}/(p⁴;p⁴)_{2k+1}` is `(1+p)/(1-p⁴)` times
   Andrews' `q`-Gauss sum with `x = p⁴`, `a = -p³`, `b = -p⁵` (`andrewsGauss_mul`).
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

/-! ### Finite product identities -/

/-- Even/odd splitting of a finite product. -/
lemma fp_two_mul (ε : ℤ⟦X⟧) (a d k : ℕ) :
    fp ε a d (2 * k) = fp ε a (2 * d) k * fp ε (a + d) (2 * d) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, fp_succ, fp_succ, ih, fp_succ ε a (2 * d) k,
      fp_succ ε (a + d) (2 * d) k]
    ring_nf

/-- `(y;x)_k (-y;x)_k = (y²;x²)_k`. -/
lemma fp_neg_mul_fp (a d k : ℕ) : fp (-1) a d k * fp 1 a d k = fp (-1) (2 * a) (2 * d) k := by
  unfold fp
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by ring

lemma ip_one_eq_tprod (a d : ℕ) : ip 1 a d = ∏' i, (1 + (X : ℤ⟦X⟧) ^ (a + d * i)) := by
  unfold ip; simp only [one_mul]

lemma ip_neg_one_eq_tprod (a d : ℕ) : ip (-1) a d = ∏' i, (1 - (X : ℤ⟦X⟧) ^ (a + d * i)) := by
  unfold ip; congr 1; funext i; ring

lemma ip_one_zero (d : ℕ) (hd : 0 < d) : ip 1 0 d = 2 * ip 1 d d := by
  rw [ip_eq_mul 1 0 hd]; norm_num

/-! ### The single sums -/

/-- `e_k = p^{2k²} (-p²;p⁴)_k (-p;p²)_{2k} / (p⁴;p⁴)_{2k}`. -/
noncomputable def evenB (k : ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * k ^ 2) * fp 1 2 4 k * fp 1 1 2 (2 * k) * Ring.inverse (fp (-1) 4 4 (2 * k))

/-- `o_k = p^{2k²+2k} (-p⁴;p⁴)_k (-p;p²)_{2k+1} / (p⁴;p⁴)_{2k+1}`. -/
noncomputable def oddB (k : ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * k ^ 2 + 2 * k) * fp 1 4 4 k * fp 1 1 2 (2 * k + 1) *
    Ring.inverse (fp (-1) 4 4 (2 * k + 1))

lemma evenB_eq (k : ℕ) : evenB k = baTerm (X ^ 1 + X ^ 3) 4 2 k := by
  have hq : qp (X ^ 1 + X ^ 3) (X ^ 4) 0 4 k = fp 1 (1 + 0) 4 k * fp 1 (3 + 0) 4 k :=
    qp_split 1 3 0 4 k
  have hD : fp (-1) 4 4 (2 * k) = (fp (-1) 2 4 k * fp (-1) (2 * 4) (2 * 4) k) * fp 1 2 4 k := by
    have e := fp_neg_mul_fp 2 4 k
    rw [fp_two_mul]
    norm_num at e ⊢
    linear_combination (-fp (-1) 8 8 k) * e
  have h1 : fp 1 1 2 (2 * k) = fp 1 1 4 k * fp 1 3 4 k := by
    rw [fp_two_mul]
  unfold evenB baTerm
  rw [inverse_eq_mul_inverse (isUnit_fp (-1) (a := 4) (by norm_num) 4 (2 * k)) hD, hq, h1]
  have h := two_mul_tri_add k
  rw [show 2 * k + 4 * tri k = 2 * k ^ 2 by rw [sq]; omega]
  ring

lemma oddB_mul (k : ℕ) : oddB k * (1 - X ^ 4) = (1 + X) * gaTerm (X ^ 3 + X ^ 5) 8 4 0 k := by
  have hq : qp (X ^ 3 + X ^ 5) (X ^ 8) 0 4 k = fp 1 (3 + 0) 4 k * fp 1 (5 + 0) 4 k :=
    qp_split 3 5 0 4 k
  have hD : fp (-1) 4 4 (2 * k + 1) = (fp (-1) 4 4 k * fp (-1) (8 + 2 * 0 + 4) (2 * 4) k) *
      ((1 - X ^ 4) * fp 1 4 4 k) := by
    have e := fp_neg_mul_fp 4 4 k
    have f1 : fp (-1) 4 4 1 = 1 - X ^ 4 := by simp [fp]; ring
    rw [show 2 * k + 1 = 1 + 2 * k by ring, fp_add, fp_two_mul, f1]
    norm_num at e ⊢
    linear_combination (-(1 - X ^ 4) * fp (-1) 12 8 k) * e
  have h1 : fp 1 1 2 (2 * k + 1) = (1 + X) * (fp 1 3 4 k * fp 1 5 4 k) := by
    have f1 : fp 1 1 2 1 = 1 + X := by simp [fp]
    rw [show 2 * k + 1 = 1 + 2 * k by ring, fp_add, fp_two_mul, f1]
  unfold oddB gaTerm
  rw [inverse_eq_mul_inverse (isUnit_fp (-1) (a := 4) (by norm_num) 4 (2 * k + 1)) hD, hq, h1]
  have h := two_mul_tri_add k
  rw [show 4 * tri (k + 1) = 2 * k ^ 2 + 2 * k by rw [tri_succ, sq]; omega]
  ring

lemma summable_evenB : Summable evenB := by
  rw [show evenB = baTerm (X ^ 1 + X ^ 3) 4 2 from funext evenB_eq]
  exact summable_baTerm _ (by norm_num) 2

lemma summable_oddB : Summable oddB := by
  apply summable_of_dvd
  intro N
  filter_upwards [eventually_ge_atTop N] with n hn
  apply X_pow_dvd_of_eq (fp 1 4 4 n * fp 1 1 2 (2 * n + 1) * Ring.inverse (fp (-1) 4 4 (2 * n + 1)))
    (e := 2 * n ^ 2 + 2 * n) (by unfold oddB; ring)
  nlinarith

/-- **The even single sum**, multiplied out:
`(∑ p^{2k²}(-p²;p⁴)_k(-p;p²)_{2k}/(p⁴;p⁴)_{2k}) · (p²;p⁴)_∞ = (-p³;p⁸)_∞(-p⁵;p⁸)_∞`. -/
theorem evenB_sum_mul : (∑' k, evenB k) * ip (-1) 2 4 = ip 1 3 8 * ip 1 5 8 := by
  simp_rw [evenB_eq]
  rw [andrewsBailey_mul _ (by norm_num) (by norm_num)]
  exact iqp_split 1 3 2 (d := 2 * 4) (by norm_num)

/-- **The odd single sum**, multiplied out:
`(∑ p^{2k²+2k}(-p⁴;p⁴)_k(-p;p²)_{2k+1}/(p⁴;p⁴)_{2k+1}) · (p⁴;p⁸)_∞² = (-p;p⁸)_∞(-p⁷;p⁸)_∞`. -/
theorem oddB_sum_mul : (∑' k, oddB k) * ip (-1) 4 8 ^ 2 = ip 1 1 8 * ip 1 7 8 := by
  have hg : (1 + qf (X ^ 3 + X ^ 5) (X ^ 8) 0 : ℤ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [qf] at this
  have hG := andrewsGauss_mul (X ^ 3 + X ^ 5) 8 (γ := 4) (by norm_num) 0 hg
  rw [iqp_split 3 5 (0 + 4) (d := 2 * 4) (by norm_num)] at hG
  norm_num at hG
  have h1 : (∑' k, oddB k) * (1 - X ^ 4) = (1 + X) * ∑' k, gaTerm (X ^ 3 + X ^ 5) 8 4 0 k := by
    rw [← summable_oddB.tsum_mul_right, ← (summable_gaTerm _ 8 (by norm_num) 0).tsum_mul_left]
    simp_rw [oddB_mul]
  have h2 : ip (-1) 4 8 = (1 + -1 * X ^ 4) * ip (-1) 12 8 := ip_eq_mul (-1) 4 (by norm_num)
  have h3 : ip 1 1 8 = (1 + 1 * X ^ 1) * ip 1 9 8 := ip_eq_mul 1 1 (by norm_num)
  rw [h3, sq]
  nth_rewrite 1 [h2]
  linear_combination ip (-1) 4 8 * ip (-1) 12 8 * h1 + (1 + X) * hG

/-! ### The triple sum and its reduction -/

/-- The quadratic form `2n₁² + 2n₂² + n₃² - 2n₁n₂ - 2n₂n₃`. -/
def nahmExpB (a m b : ℕ) : ℤ :=
  2 * (a : ℤ) ^ 2 + 2 * (m : ℤ) ^ 2 + (b : ℤ) ^ 2 - 2 * a * m - 2 * m * b

lemma nahmExpB_eq (a m b : ℕ) :
    nahmExpB a m b = ((a : ℤ) - m) ^ 2 + (a : ℤ) ^ 2 + ((m : ℤ) - b) ^ 2 := by
  unfold nahmExpB; ring

lemma nahmExpB_nonneg (a m b : ℕ) : 0 ≤ nahmExpB a m b := by
  rw [nahmExpB_eq]; positivity

lemma le_nahmExpB (a m b : ℕ) :
    (a : ℤ) ≤ nahmExpB a m b ∧ (m : ℤ) ≤ nahmExpB a m b ∧ (b : ℤ) ≤ nahmExpB a m b := by
  rw [nahmExpB_eq]
  have h1 := int_le_sq (a : ℤ)
  have h2 := int_le_sq ((m : ℤ) - a)
  have h3 := int_le_sq ((b : ℤ) - m)
  have s1 := sq_nonneg ((a : ℤ) - m)
  have s2 := sq_nonneg ((m : ℤ) - b)
  have e2 : ((m : ℤ) - a) ^ 2 = ((a : ℤ) - m) ^ 2 := by ring
  have e3 : ((b : ℤ) - m) ^ 2 = ((m : ℤ) - b) ^ 2 := by ring
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The summand of the `(B₃,A₁)` Nahm sum. -/
noncomputable def nahmTermB (n : ℕ × ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (nahmExpB n.1 n.2.1 n.2.2).toNat *
    Ring.inverse (fp (-1) 4 4 n.1 * fp (-1) 4 4 n.2.1 * fp (-1) 2 2 n.2.2)

lemma summable_nahmTermB : Summable nahmTermB := by
  rw [summable_iff_summable_coeff]
  intro d
  apply summable_of_hasFiniteSupport
  apply Set.Finite.subset (range (d + 1) ×ˢ range (d + 1) ×ˢ range (d + 1)).finite_toSet
  intro n hn
  rw [Function.mem_support] at hn
  unfold nahmTermB at hn
  rw [coeff_X_pow_mul'] at hn
  have hle : (nahmExpB n.1 n.2.1 n.2.2).toNat ≤ d := by
    by_contra h
    exact hn (by simp [h])
  have hle' : nahmExpB n.1 n.2.1 n.2.2 ≤ d := by
    have := Int.toNat_of_nonneg (nahmExpB_nonneg n.1 n.2.1 n.2.2)
    omega
  obtain ⟨h1, h2, h3⟩ := le_nahmExpB n.1 n.2.1 n.2.2
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
  omega

lemma nahmTermB_factor (k s a b : ℕ) (hs : s ≤ 1) :
    nahmTermB (a, 2 * k + s, b) =
      (X ^ (2 * k ^ 2 + 2 * k * s + s) * Ring.inverse (fp (-1) 4 4 (2 * k + s))) *
        (shTerm 2 s k a * shTerm 1 0 (2 * k + s) b) := by
  unfold nahmTermB shTerm
  simp only [Ring.mul_inverse_rev, show 2 * 1 = 2 by rfl, show 2 * 2 = 4 by rfl]
  have he : (nahmExpB a (2 * k + s) b).toNat =
      2 * k ^ 2 + 2 * k * s + s + (shExp 2 s a k + shExp 1 0 b (2 * k + s)) := by
    have h1 := shExp_cast 2 s a k hs
    have h2 := shExp_cast 1 0 b (2 * k + s) (by norm_num)
    have h0 := Int.toNat_of_nonneg (nahmExpB_nonneg a (2 * k + s) b)
    have : ((nahmExpB a (2 * k + s) b).toNat : ℤ) =
        ((2 * k ^ 2 + 2 * k * s + s + (shExp 2 s a k + shExp 1 0 b (2 * k + s)) : ℕ) : ℤ) := by
      rw [h0]
      push_cast
      rw [h1, h2]
      unfold nahmExpB
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
      · push_cast; ring
      · push_cast; ring
    exact_mod_cast this
  rw [he, pow_add, pow_add]
  ring

lemma fiber_tsumB (k s : ℕ) (hs : s ≤ 1) :
    ∑' ab : ℕ × ℕ, (nahmTermB ∘ nahmPerm) (2 * k + s, ab) =
      (X ^ (2 * k ^ 2 + 2 * k * s + s) * Ring.inverse (fp (-1) 4 4 (2 * k + s))) *
        ((fp 1 (2 * (1 + s)) (2 * 2) k * ip 1 (2 * (1 - s)) (2 * 2)) *
          (fp 1 (1 * (1 + 0)) (2 * 1) (2 * k + s) * ip 1 (1 * (1 - 0)) (2 * 1))) := by
  have hsum : Summable (nahmTermB ∘ nahmPerm) := (nahmPerm.summable_iff).mpr summable_nahmTermB
  rw [(hsum.prod_factor (2 * k + s)).tsum_prod]
  have hs1 := summable_shTerm 2 s k two_pos hs
  have hs2 := summable_shTerm 1 0 (2 * k + s) one_pos (by norm_num)
  have e1 : HasSum (shTerm 2 s k) _ := shiftedEuler 2 s k two_pos hs
  have e2 : HasSum (shTerm 1 0 (2 * k + s)) _ := shiftedEuler 1 0 (2 * k + s) one_pos (by norm_num)
  set c := X ^ (2 * k ^ 2 + 2 * k * s + s) * Ring.inverse (fp (-1) 4 4 (2 * k + s))
  have inner : ∀ a, ∑' b, (nahmTermB ∘ nahmPerm) (2 * k + s, (a, b)) =
      c * shTerm 2 s k a * ∑' b, shTerm 1 0 (2 * k + s) b := by
    intro a
    rw [← hs2.tsum_mul_left]
    congr 1
    funext b
    simp only [Function.comp, nahmPerm, Equiv.coe_fn_mk]
    rw [nahmTermB_factor k s a b hs]
    ring
  simp_rw [inner]
  rw [(hs1.mul_left c).tsum_mul_right, hs1.tsum_mul_left, e1.tsum_eq, e2.tsum_eq]
  ring

/-- **Reduction**: the triple sum equals
`(-p²;p⁴)_∞(-p;p²)_∞ ΣE + 2p (-p⁴;p⁴)_∞(-p;p²)_∞ ΣO`. -/
theorem nahmB_reduction :
    HasSum nahmTermB (ip 1 2 4 * ip 1 1 2 * ∑' k, evenB k +
      2 * X * (ip 1 4 4 * ip 1 1 2) * ∑' k, oddB k) := by
  rw [← nahmPerm.hasSum_iff]
  have hsum : Summable (nahmTermB ∘ nahmPerm) := (nahmPerm.summable_iff).mpr summable_nahmTermB
  have hfib := hsum.hasSum.prod_fiberwise (fun m ↦ (hsum.prod_factor m).hasSum)
  suffices hT : HasSum (fun m ↦ ∑' ab : ℕ × ℕ, (nahmTermB ∘ nahmPerm) (m, ab))
      (ip 1 2 4 * ip 1 1 2 * ∑' k, evenB k +
        2 * X * (ip 1 4 4 * ip 1 1 2) * ∑' k, oddB k) by
    rw [← hfib.unique hT]
    exact hsum.hasSum
  apply HasSum.even_add_odd
  · convert summable_evenB.hasSum.mul_left (ip 1 2 4 * ip 1 1 2) using 1
    funext k
    have := fiber_tsumB k 0 zero_le_one
    simp only [add_zero, mul_zero, Nat.sub_zero, mul_one] at this
    rw [this]
    unfold evenB
    norm_num
    ring
  · convert summable_oddB.hasSum.mul_left (2 * X * (ip 1 4 4 * ip 1 1 2)) using 1
    funext k
    have := fiber_tsumB k 1 le_rfl
    rw [this]
    have h4 := ip_one_zero 4 (by norm_num)
    norm_num at h4 ⊢
    rw [h4]
    unfold oddB
    ring

/-! ### The main theorem -/

/-- **Theorem 2, the case `(B₃,A₁)`**, in `ip` notation. -/
theorem nahm_B3A1_ip :
    HasSum nahmTermB (ip 1 1 2 * ip 1 2 4 * ip 1 3 8 * ip 1 5 8 * Ring.inverse (ip (-1) 2 4) +
      2 * X * ip 1 1 2 * ip 1 4 4 * ip 1 1 8 * ip 1 7 8 * Ring.inverse (ip (-1) 4 8 ^ 2)) := by
  have hR := nahmB_reduction
  set SE := ∑' k, evenB k
  set SO := ∑' k, oddB k
  have hE := evenB_sum_mul
  have hO := oddB_sum_mul
  have hu1 : ip (-1) 2 4 * Ring.inverse (ip (-1) 2 4) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_ip _ (by norm_num) (by norm_num))
  have hu2 : ip (-1) 4 8 ^ 2 * Ring.inverse (ip (-1) 4 8 ^ 2) = 1 :=
    Ring.mul_inverse_cancel _ ((isUnit_ip _ (by norm_num) (by norm_num)).pow 2)
  convert hR using 1
  linear_combination (ip 1 2 4 * ip 1 1 2 * SE) * hu1 -
      (ip 1 2 4 * ip 1 1 2 * Ring.inverse (ip (-1) 2 4)) * hE +
    (2 * X * ip 1 4 4 * ip 1 1 2 * SO) * hu2 -
      (2 * X * ip 1 4 4 * ip 1 1 2 * Ring.inverse (ip (-1) 4 8 ^ 2)) * hO

/-- **Theorem 2, the case `(B₃,A₁)`** (`ramanujan/directions/B_nahm_sums.md`, §3). With `p = X`:
`∑_{n ∈ ℕ³} p^{2n₁²+2n₂²+n₃²-2n₁n₂-2n₂n₃} / ((p⁴;p⁴)_{n₁}(p⁴;p⁴)_{n₂}(p²;p²)_{n₃})
  = (-p;p²)_∞(-p²;p⁴)_∞(-p³;p⁸)_∞(-p⁵;p⁸)_∞ / (p²;p⁴)_∞
    + 2p (-p;p²)_∞(-p⁴;p⁴)_∞(-p;p⁸)_∞(-p⁷;p⁸)_∞ / (p⁴;p⁸)_∞²`
in `ℤ⟦X⟧`. The exponent is a nonnegative integer (`nahmExpB_nonneg`). -/
theorem nahm_B3A1 :
    HasSum (fun n : ℕ × ℕ × ℕ ↦
        (X : ℤ⟦X⟧) ^ (2 * (n.1 : ℤ) ^ 2 + 2 * (n.2.1 : ℤ) ^ 2 + (n.2.2 : ℤ) ^ 2 -
            2 * n.1 * n.2.1 - 2 * n.2.1 * n.2.2).toNat *
          Ring.inverse ((∏ i ∈ range n.1, (1 - X ^ (4 * (i + 1)))) *
            (∏ i ∈ range n.2.1, (1 - X ^ (4 * (i + 1)))) *
            (∏ i ∈ range n.2.2, (1 - X ^ (2 * (i + 1))))))
      ((∏' i, (1 + (X : ℤ⟦X⟧) ^ (1 + 2 * i))) * (∏' i, (1 + (X : ℤ⟦X⟧) ^ (2 + 4 * i))) *
          (∏' i, (1 + (X : ℤ⟦X⟧) ^ (3 + 8 * i))) * (∏' i, (1 + (X : ℤ⟦X⟧) ^ (5 + 8 * i))) *
          Ring.inverse (∏' i, (1 - (X : ℤ⟦X⟧) ^ (2 + 4 * i))) +
        2 * X * (∏' i, (1 + (X : ℤ⟦X⟧) ^ (1 + 2 * i))) * (∏' i, (1 + (X : ℤ⟦X⟧) ^ (4 + 4 * i))) *
          (∏' i, (1 + (X : ℤ⟦X⟧) ^ (1 + 8 * i))) * (∏' i, (1 + (X : ℤ⟦X⟧) ^ (7 + 8 * i))) *
          Ring.inverse ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (4 + 8 * i))) ^ 2)) := by
  simp only [← ip_one_eq_tprod, ← ip_neg_one_eq_tprod]
  convert nahm_B3A1_ip using 1
  funext n
  unfold nahmTermB nahmExpB
  rw [fp_neg_one_eq 4, fp_neg_one_eq 4, fp_neg_one_eq 2]

end QSeries
end Ramanujan
