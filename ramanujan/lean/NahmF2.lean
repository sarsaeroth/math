import NahmB3A1

/-!
# Two Nahm sums with nonzero linear term (`ramanujan/directions/F2_nonzero_linear_terms.md`)

With `p = X = q^{1/2}`, in `ℤ⟦X⟧` with the coefficientwise topology:

* (`nahm_C3A1_F2`) `(C₃,A₁)`, `b = (-1,0,2)` in `p`-units (Sun–Wang `B = (-½,0,1)`):
  `∑ p^{n₁²+n₂²+2n₃²-n₁n₂-2n₂n₃-n₁+2n₃}/((p²;p²)_{n₁}(p²;p²)_{n₂}(p⁴;p⁴)_{n₃})
     = 2(-p²;p²)_∞(-p⁴;p⁴)_∞(-p⁴;p⁸)_∞/(p²;p⁴)_∞² + (-p;p²)_∞(-p²;p⁴)_∞(-p⁸;p⁸)_∞/(p;p²)_∞`.
* (`nahm_B3A1_F2`) `(B₃,A₁)`, `b = (-2,0,1)` in `p`-units (Sun–Wang `B = (-1,0,½)`):
  `∑ p^{2n₁²+2n₂²+n₃²-2n₁n₂-2n₂n₃-2n₁+n₃}/((p⁴;p⁴)_{n₁}(p⁴;p⁴)_{n₂}(p²;p²)_{n₃})
     = 4(-p²;p²)_∞³ = 4(-q;q)_∞³`.

The proofs follow the reduction of Theorems 1–2: Euler on the two leaves (including the shifted
Euler sum `shiftedEulerM` with `(n-k)(n-k+1)` exponent), then Andrews' sums
(`Andrews`) for the even and odd halves.
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

/-! ### Shifted Euler sum with exponent `d (n-k)(n-k+1)` -/

lemma int_mul_add_one_nonneg (m : ℤ) : 0 ≤ m * (m + 1) := by
  rcases le_or_gt m (-1) with h | h <;> nlinarith

/-- The exponent `d (n-k)(n-k+1)` as a natural number. -/
def shExpM (d n k : ℕ) : ℕ := d * (((n : ℤ) - k) * ((n : ℤ) - k + 1)).toNat

lemma shExpM_cast (d n k : ℕ) : (shExpM d n k : ℤ) = d * (((n : ℤ) - k) * ((n : ℤ) - k + 1)) := by
  rw [shExpM]
  push_cast
  rw [Int.toNat_of_nonneg (int_mul_add_one_nonneg _)]

noncomputable def shTermM (d k n : ℕ) : ℤ⟦X⟧ :=
  X ^ shExpM d n k * Ring.inverse (fp (-1) (2 * d) (2 * d) n)

lemma shTermM_succ (d k : ℕ) : shTermM d (k + 1) = shTerm d 1 k := by
  funext n
  unfold shTermM shTerm
  congr 2
  have h1 := shExpM_cast d n (k + 1)
  have h2 := shExp_cast d 1 n k le_rfl
  have : (shExpM d n (k + 1) : ℤ) = shExp d 1 n k := by
    rw [h1, h2]; push_cast; ring
  exact_mod_cast this

/-- `∑_n X^{d(n-k)(n-k+1)}/(X^{2d};X^{2d})_n = (-1;X^{2d})_k (-X^{2d};X^{2d})_∞`. -/
theorem shiftedEulerM (d k : ℕ) (hd : 0 < d) :
    HasSum (shTermM d k) (fp 1 0 (2 * d) k * ip 1 (2 * d) (2 * d)) := by
  rcases k with _ | k
  · rw [fp_zero, one_mul]
    convert euler (2 * d) (b := 2 * d) (by omega) using 1
    funext n
    unfold shTermM
    congr 2
    have h := shExpM_cast d n 0
    have h2 := two_mul_tri_add n
    have : (shExpM d n 0 : ℤ) = ((2 * d * n + 2 * d * tri n : ℕ) : ℤ) := by
      rw [h]
      push_cast
      have h2' : (2 * tri n + n : ℤ) = n * n := by exact_mod_cast h2
      linear_combination (-(d : ℤ)) * h2'
    exact_mod_cast this
  · rw [shTermM_succ]
    have h : HasSum (shTerm d 1 k) _ := shiftedEuler d 1 k hd le_rfl
    convert h using 1
    rw [show d * (1 - 1) = 0 by simp, show d * (1 + 1) = 2 * d by ring,
      ip_one_zero (2 * d) (by omega), fp_succ', zero_add]
    ring

lemma summable_shTermM (d k : ℕ) (hd : 0 < d) : Summable (shTermM d k) :=
  (shiftedEulerM d k hd).summable

/-! ## `(C₃,A₁)` with `b = (-1,0,2)` -/

/-- `e_k = p^{k²+k}(-p²;p²)_k(-1;p⁴)_k/(p²;p²)_{2k}`. -/
noncomputable def evenC (k : ℕ) : ℤ⟦X⟧ :=
  X ^ (k ^ 2 + k) * fp 1 2 2 k * fp 1 0 4 k * Ring.inverse (fp (-1) 2 2 (2 * k))

/-- `o_k = p^{k²+2k}(-p;p²)_{k+1}(-p²;p⁴)_k/(p²;p²)_{2k+1}`. -/
noncomputable def oddC (k : ℕ) : ℤ⟦X⟧ :=
  X ^ (k ^ 2 + 2 * k) * fp 1 1 2 (k + 1) * fp 1 2 4 k * Ring.inverse (fp (-1) 2 2 (2 * k + 1))

lemma fp22_even (k : ℕ) :
    fp (-1) 2 2 (2 * k) = (fp (-1) 2 2 k * fp (-1) (0 + 2 * 0 + 2) (2 * 2) k) * fp 1 2 2 k := by
  have e := fp_neg_mul_fp 2 2 k
  rw [fp_two_mul]
  norm_num at e ⊢
  linear_combination (-fp (-1) 2 4 k) * e

lemma evenC_eq (k : ℕ) : evenC k = gaTerm 0 0 2 0 k := by
  have hq : qp 0 (X ^ 0) 0 2 k = fp 1 (0 + 2 * 0) (2 * 2) k := qp_zero_left 0 0 2 k
  unfold evenC gaTerm
  rw [inverse_eq_mul_inverse (isUnit_fp (-1) (a := 2) (by norm_num) 2 (2 * k)) (fp22_even k), hq]
  have h := two_mul_tri_add k
  rw [show 2 * tri (k + 1) = k ^ 2 + k by rw [tri_succ, sq]; omega]
  norm_num
  ring

lemma fp22_odd (k : ℕ) :
    fp (-1) 2 2 (2 * k + 1) = (fp (-1) 3 2 k * fp (-1) (2 * 2) (2 * 2) k) *
      ((1 - X) * fp 1 1 2 (k + 1)) := by
  have e1 := fp_succ (-1) 2 2 (2 * k)
  have e2 := fp_two_mul (-1) 2 2 k
  have e3 := fp_succ (-1) 2 4 k
  have e4 := fp_neg_mul_fp 1 2 (k + 1)
  have e5 := fp_succ' (-1) 1 2 k
  norm_num at e1 e2 e3 e4 e5 ⊢
  rw [e1, e2]
  linear_combination fp (-1) 4 4 k * (fp 1 1 2 (k + 1) * e5 - e4 - e3)

lemma oddC_mul (k : ℕ) : oddC k * (1 - X) = baTerm 0 2 3 k := by
  have hq : qp 0 (X ^ 2) 0 2 k = fp 1 (2 + 2 * 0) (2 * 2) k := qp_zero_left 2 0 2 k
  unfold oddC baTerm
  have hu : (1 - X : ℤ⟦X⟧) * fp 1 1 2 (k + 1) * Ring.inverse (fp (-1) 2 2 (2 * k + 1)) =
      Ring.inverse (fp (-1) 3 2 k * fp (-1) (2 * 2) (2 * 2) k) := by
    rw [inverse_eq_mul_inverse (isUnit_fp (-1) (a := 2) (by norm_num) 2 (2 * k + 1)) (fp22_odd k)]
  rw [← hu, hq]
  have h := two_mul_tri_add k
  rw [show 3 * k + 2 * tri k = k ^ 2 + 2 * k by rw [sq]; omega]
  norm_num
  ring

lemma summable_evenC : Summable evenC := by
  rw [show evenC = gaTerm 0 0 2 0 from funext evenC_eq]
  exact summable_gaTerm _ _ (by norm_num) 0

lemma summable_oddC : Summable oddC := by
  apply summable_of_dvd
  intro N
  filter_upwards [eventually_ge_atTop N] with n hn
  apply X_pow_dvd_of_eq (fp 1 1 2 (n + 1) * fp 1 2 4 n * Ring.inverse (fp (-1) 2 2 (2 * n + 1)))
    (e := n ^ 2 + 2 * n) (by unfold oddC; ring)
  nlinarith

/-- Even half: `(∑ e_k) (p²;p⁴)_∞² = (-p⁴;p⁸)_∞` (Andrews–Gauss, `x = p²`, `a,b = ±i`). -/
theorem evenC_sum_mul : (∑' k, evenC k) * ip (-1) 2 4 ^ 2 = ip 1 4 8 := by
  have hg : (1 + qf 0 (X ^ 0) 0 : ℤ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [qf] at this
  have hG := andrewsGauss_mul 0 0 (γ := 2) (by norm_num) 0 hg
  rw [iqp_zero_left] at hG
  norm_num at hG
  simp_rw [evenC_eq]
  rw [sq, ← mul_assoc, hG]

/-- Odd half: `(∑ o_k) (p;p²)_∞ = (-p⁸;p⁸)_∞` (Andrews–Bailey, `x = p²`, `b = ip`, `c = p³`). -/
theorem oddC_sum_mul : (∑' k, oddC k) * ip (-1) 1 2 = ip 1 8 8 := by
  have hB := andrewsBailey_mul 0 (γ := 2) (j := 3) (by norm_num) (by norm_num)
  rw [iqp_zero_left] at hB
  norm_num at hB
  have h1 : (∑' k, oddC k) * (1 - X) = ∑' k, baTerm 0 2 3 k := by
    rw [← summable_oddC.tsum_mul_right]
    simp_rw [oddC_mul]
  have h2 : ip (-1) 1 2 = (1 + -1 * X ^ 1) * ip (-1) 3 2 := ip_eq_mul (-1) 1 (by norm_num)
  rw [h2, ← hB, ← h1]
  ring

/-- The exponent `n₁²+n₂²+2n₃²-n₁n₂-2n₂n₃-n₁+2n₃`. -/
def nahmExpC (a m b : ℕ) : ℤ :=
  (a : ℤ) ^ 2 + (m : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 - a * m - 2 * m * b - a + 2 * b

lemma two_mul_nahmExpC (a m b : ℕ) : 2 * nahmExpC a m b =
    (((m : ℤ) - a) ^ 2 + 2 * ((m : ℤ) - a)) + (((m : ℤ) - 2 * b) ^ 2 - 2 * ((m : ℤ) - 2 * b)) +
      (a : ℤ) ^ 2 := by
  unfold nahmExpC; ring

lemma nahmExpC_nonneg (a m b : ℕ) : 0 ≤ nahmExpC a m b := by
  have h := two_mul_nahmExpC a m b
  have h2 : 0 ≤ ((m : ℤ) - 2 * b) ^ 2 - 2 * ((m : ℤ) - 2 * b) + 1 := by
    nlinarith [sq_nonneg ((m : ℤ) - 2 * b - 1)]
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    have : 0 ≤ ((m : ℤ) - 0) ^ 2 + 2 * ((m : ℤ) - 0) := by
      have : (0 : ℤ) ≤ m := by positivity
      nlinarith
    push_cast at h this
    omega
  · have h1 : 0 ≤ ((m : ℤ) - a) ^ 2 + 2 * ((m : ℤ) - a) + 1 := by
      nlinarith [sq_nonneg ((m : ℤ) - a + 1)]
    have h3 : (1 : ℤ) ≤ (a : ℤ) ^ 2 := by
      have : (1 : ℤ) ≤ a := by exact_mod_cast ha
      nlinarith
    omega

lemma le_nahmExpC (a m b : ℕ) :
    (a : ℤ) ≤ 2 * nahmExpC a m b + 2 ∧ (m : ℤ) ≤ 2 * nahmExpC a m b + 4 ∧
      (b : ℤ) ≤ 2 * nahmExpC a m b + 6 := by
  have h := two_mul_nahmExpC a m b
  have h1 := int_le_sq ((m : ℤ) - a + 2)
  have h2 := int_le_sq ((m : ℤ) - 2 * b - 2)
  have h3 := int_le_sq (a : ℤ)
  have s1 := sq_nonneg ((m : ℤ) - a + 1)
  have s2 := sq_nonneg ((m : ℤ) - 2 * b - 1)
  have hb : (0 : ℤ) ≤ b := by positivity
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The summand of the `(C₃,A₁)` Nahm sum with `b = (-1,0,2)`. -/
noncomputable def nahmTermC (n : ℕ × ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (nahmExpC n.1 n.2.1 n.2.2).toNat *
    Ring.inverse (fp (-1) 2 2 n.1 * fp (-1) 2 2 n.2.1 * fp (-1) 4 4 n.2.2)

lemma summable_nahmTermC : Summable nahmTermC := by
  rw [summable_iff_summable_coeff]
  intro d
  apply summable_of_hasFiniteSupport
  apply Set.Finite.subset
    (range (2 * d + 7) ×ˢ range (2 * d + 7) ×ˢ range (2 * d + 7)).finite_toSet
  intro n hn
  rw [Function.mem_support] at hn
  unfold nahmTermC at hn
  rw [coeff_X_pow_mul'] at hn
  have hle : (nahmExpC n.1 n.2.1 n.2.2).toNat ≤ d := by
    by_contra h
    exact hn (by simp [h])
  have hle' : nahmExpC n.1 n.2.1 n.2.2 ≤ d := by
    have := Int.toNat_of_nonneg (nahmExpC_nonneg n.1 n.2.1 n.2.2)
    omega
  obtain ⟨h1, h2, h3⟩ := le_nahmExpC n.1 n.2.1 n.2.2
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
  omega

lemma toNat_eq_of_cast {z : ℤ} {n : ℕ} (hz : 0 ≤ z) (h : z = n) : z.toNat = n := by
  omega

lemma nahmTermC_even (k a b : ℕ) :
    nahmTermC (a, 2 * k, b) = (X ^ (k ^ 2 + k) * Ring.inverse (fp (-1) 2 2 (2 * k))) *
      (shTerm 1 1 k a * shTermM 2 k b) := by
  unfold nahmTermC shTerm shTermM
  simp only [Ring.mul_inverse_rev, show 2 * 1 = 2 by rfl, show 2 * 2 = 4 by rfl]
  have he : (nahmExpC a (2 * k) b).toNat = k ^ 2 + k + (shExp 1 1 a k + shExpM 2 b k) := by
    apply toNat_eq_of_cast (nahmExpC_nonneg _ _ _)
    push_cast
    rw [shExp_cast 1 1 a k le_rfl, shExpM_cast]
    unfold nahmExpC
    push_cast
    ring
  rw [he, pow_add, pow_add]
  ring

lemma nahmTermC_odd (k a b : ℕ) :
    nahmTermC (a, 2 * k + 1, b) = (X ^ (k ^ 2 + 2 * k) * Ring.inverse (fp (-1) 2 2 (2 * k + 1))) *
      (shTerm 1 0 (k + 1) a * shTerm 2 0 k b) := by
  unfold nahmTermC shTerm
  simp only [Ring.mul_inverse_rev, show 2 * 1 = 2 by rfl, show 2 * 2 = 4 by rfl]
  have he : (nahmExpC a (2 * k + 1) b).toNat =
      k ^ 2 + 2 * k + (shExp 1 0 a (k + 1) + shExp 2 0 b k) := by
    apply toNat_eq_of_cast (nahmExpC_nonneg _ _ _)
    push_cast
    rw [shExp_cast 1 0 a (k + 1) (by norm_num), shExp_cast 2 0 b k (by norm_num)]
    unfold nahmExpC
    push_cast
    ring
  rw [he, pow_add, pow_add]
  ring

/-- Sum over the leaves of a fibre `m` of a summable function on `ℕ × ℕ × ℕ`, given a
factorisation of the fibre into a product of two summable families. -/
lemma fiber_tsum_of_factor {F : ℕ × ℕ × ℕ → ℤ⟦X⟧} (hF : Summable F) (m : ℕ) (c : ℤ⟦X⟧)
    {f g : ℕ → ℤ⟦X⟧} {A B : ℤ⟦X⟧} (hf : HasSum f A) (hg : HasSum g B)
    (h : ∀ a b, F (a, m, b) = c * (f a * g b)) :
    ∑' ab : ℕ × ℕ, (F ∘ nahmPerm) (m, ab) = c * (A * B) := by
  have hsum : Summable (F ∘ nahmPerm) := (nahmPerm.summable_iff).mpr hF
  rw [(hsum.prod_factor m).tsum_prod]
  have inner : ∀ a, ∑' b, (F ∘ nahmPerm) (m, (a, b)) = c * f a * ∑' b, g b := by
    intro a
    rw [← hg.summable.tsum_mul_left]
    congr 1
    funext b
    simp only [Function.comp, nahmPerm, Equiv.coe_fn_mk]
    rw [h a b]
    ring
  simp_rw [inner]
  rw [(hf.summable.mul_left c).tsum_mul_right, hf.summable.tsum_mul_left, hf.tsum_eq, hg.tsum_eq]
  ring

/-- `HasSum` for a triple sum from its even and odd middle fibres. -/
lemma hasSum_of_fibers {F : ℕ × ℕ × ℕ → ℤ⟦X⟧} (hF : Summable F) {E O : ℤ⟦X⟧}
    (hE : HasSum (fun k ↦ ∑' ab : ℕ × ℕ, (F ∘ nahmPerm) (2 * k, ab)) E)
    (hO : HasSum (fun k ↦ ∑' ab : ℕ × ℕ, (F ∘ nahmPerm) (2 * k + 1, ab)) O) :
    HasSum F (E + O) := by
  rw [← nahmPerm.hasSum_iff]
  have hsum : Summable (F ∘ nahmPerm) := (nahmPerm.summable_iff).mpr hF
  have hfib := hsum.hasSum.prod_fiberwise (fun m ↦ (hsum.prod_factor m).hasSum)
  rw [← hfib.unique (HasSum.even_add_odd hE hO)]
  exact hsum.hasSum

theorem nahmC_reduction :
    HasSum nahmTermC (2 * ip 1 2 2 * ip 1 4 4 * ∑' k, evenC k +
      ip 1 1 2 * ip 1 2 4 * ∑' k, oddC k) := by
  apply hasSum_of_fibers summable_nahmTermC
  · convert summable_evenC.hasSum.mul_left (2 * ip 1 2 2 * ip 1 4 4) using 1
    funext k
    rw [fiber_tsum_of_factor summable_nahmTermC (2 * k) _ (shiftedEuler 1 1 k one_pos le_rfl)
      (shiftedEulerM 2 k two_pos) (nahmTermC_even k)]
    have h2 := ip_one_zero 2 (by norm_num)
    norm_num at h2 ⊢
    rw [h2]
    unfold evenC
    ring
  · convert summable_oddC.hasSum.mul_left (ip 1 1 2 * ip 1 2 4) using 1
    funext k
    rw [fiber_tsum_of_factor summable_nahmTermC (2 * k + 1) _
      (shiftedEuler 1 0 (k + 1) one_pos (by norm_num)) (shiftedEuler 2 0 k two_pos (by norm_num))
      (nahmTermC_odd k)]
    norm_num
    unfold oddC
    ring

theorem nahm_C3A1_F2_ip :
    HasSum nahmTermC (2 * ip 1 2 2 * ip 1 4 4 * ip 1 4 8 * Ring.inverse (ip (-1) 2 4 ^ 2) +
      ip 1 1 2 * ip 1 2 4 * ip 1 8 8 * Ring.inverse (ip (-1) 1 2)) := by
  have hR := nahmC_reduction
  set SE := ∑' k, evenC k
  set SO := ∑' k, oddC k
  have hE := evenC_sum_mul
  have hO := oddC_sum_mul
  have hu1 : ip (-1) 2 4 ^ 2 * Ring.inverse (ip (-1) 2 4 ^ 2) = 1 :=
    Ring.mul_inverse_cancel _ ((isUnit_ip _ (by norm_num) (by norm_num)).pow 2)
  have hu2 : ip (-1) 1 2 * Ring.inverse (ip (-1) 1 2) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_ip _ (by norm_num) (by norm_num))
  convert hR using 1
  linear_combination (2 * ip 1 2 2 * ip 1 4 4 * SE) * hu1 -
      (2 * ip 1 2 2 * ip 1 4 4 * Ring.inverse (ip (-1) 2 4 ^ 2)) * hE +
    (ip 1 1 2 * ip 1 2 4 * SO) * hu2 - (ip 1 1 2 * ip 1 2 4 * Ring.inverse (ip (-1) 1 2)) * hO

/-- **F2, `(C₃,A₁)` with `B = (-½,0,1)`** (`b = (-1,0,2)` in `p`-units). With `p = X`:
`∑_{n ∈ ℕ³} p^{n₁²+n₂²+2n₃²-n₁n₂-2n₂n₃-n₁+2n₃} / ((p²;p²)_{n₁}(p²;p²)_{n₂}(p⁴;p⁴)_{n₃})
  = 2(-p²;p²)_∞(-p⁴;p⁴)_∞(-p⁴;p⁸)_∞/(p²;p⁴)_∞² + (-p;p²)_∞(-p²;p⁴)_∞(-p⁸;p⁸)_∞/(p;p²)_∞`.
The exponent is a nonnegative integer (`nahmExpC_nonneg`). -/
theorem nahm_C3A1_F2 :
    HasSum (fun n : ℕ × ℕ × ℕ ↦
        (X : ℤ⟦X⟧) ^ ((n.1 : ℤ) ^ 2 + (n.2.1 : ℤ) ^ 2 + 2 * (n.2.2 : ℤ) ^ 2 - n.1 * n.2.1 -
            2 * n.2.1 * n.2.2 - n.1 + 2 * n.2.2).toNat *
          Ring.inverse ((∏ i ∈ range n.1, (1 - X ^ (2 * (i + 1)))) *
            (∏ i ∈ range n.2.1, (1 - X ^ (2 * (i + 1)))) *
            (∏ i ∈ range n.2.2, (1 - X ^ (4 * (i + 1))))))
      (2 * (∏' i, (1 + (X : ℤ⟦X⟧) ^ (2 + 2 * i))) * (∏' i, (1 + (X : ℤ⟦X⟧) ^ (4 + 4 * i))) *
          (∏' i, (1 + (X : ℤ⟦X⟧) ^ (4 + 8 * i))) *
          Ring.inverse ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (2 + 4 * i))) ^ 2) +
        (∏' i, (1 + (X : ℤ⟦X⟧) ^ (1 + 2 * i))) * (∏' i, (1 + (X : ℤ⟦X⟧) ^ (2 + 4 * i))) *
          (∏' i, (1 + (X : ℤ⟦X⟧) ^ (8 + 8 * i))) *
          Ring.inverse (∏' i, (1 - (X : ℤ⟦X⟧) ^ (1 + 2 * i)))) := by
  simp only [← ip_one_eq_tprod, ← ip_neg_one_eq_tprod]
  convert nahm_C3A1_F2_ip using 1
  funext n
  unfold nahmTermC nahmExpC
  rw [fp_neg_one_eq 2, fp_neg_one_eq 2, fp_neg_one_eq 4]

/-! ## `(B₃,A₁)` with `b = (-2,0,1)` -/

/-- `e_k = p^{2k²}(-p⁴;p⁴)_k(-1;p²)_{2k}/(p⁴;p⁴)_{2k}`. -/
noncomputable def evenD (k : ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * k ^ 2) * fp 1 4 4 k * fp 1 0 2 (2 * k) * Ring.inverse (fp (-1) 4 4 (2 * k))

/-- `o_k = p^{2k²+2k}(-p²;p⁴)_{k+1}(-1;p²)_{2k+1}/(p⁴;p⁴)_{2k+1}`. -/
noncomputable def oddD (k : ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * k ^ 2 + 2 * k) * fp 1 2 4 (k + 1) * fp 1 0 2 (2 * k + 1) *
    Ring.inverse (fp (-1) 4 4 (2 * k + 1))

lemma evenD_eq (k : ℕ) : evenD k = baTerm (X ^ 0 + X ^ 4) 4 2 k := by
  have hq : qp (X ^ 0 + X ^ 4) (X ^ 4) 0 4 k = fp 1 (0 + 0) 4 k * fp 1 (4 + 0) 4 k :=
    qp_split 0 4 0 4 k
  have hD : fp (-1) 4 4 (2 * k) = (fp (-1) 2 4 k * fp (-1) (2 * 4) (2 * 4) k) * fp 1 2 4 k := by
    have e := fp_neg_mul_fp 2 4 k
    rw [fp_two_mul]
    norm_num at e ⊢
    linear_combination (-fp (-1) 8 8 k) * e
  have h1 : fp 1 0 2 (2 * k) = fp 1 0 4 k * fp 1 2 4 k := by
    rw [fp_two_mul]
  unfold evenD baTerm
  rw [inverse_eq_mul_inverse (isUnit_fp (-1) (a := 4) (by norm_num) 4 (2 * k)) hD, hq, h1]
  have h := two_mul_tri_add k
  rw [show 2 * k + 4 * tri k = 2 * k ^ 2 by rw [sq]; omega]
  ring

lemma fp44_odd (k : ℕ) : fp (-1) 4 4 (2 * k + 1) =
    (fp (-1) 4 4 k * fp (-1) (8 + 2 * 0 + 4) (2 * 4) k) * ((1 - X ^ 4) * fp 1 4 4 k) := by
  have e := fp_neg_mul_fp 4 4 k
  have f1 : fp (-1) 4 4 1 = 1 - X ^ 4 := by simp [fp]; ring
  rw [show 2 * k + 1 = 1 + 2 * k by ring, fp_add, fp_two_mul, f1]
  norm_num at e ⊢
  linear_combination (-(1 - X ^ 4) * fp (-1) 12 8 k) * e

lemma oddD_mul (k : ℕ) : oddD k * (1 - X ^ 2) = 2 * gaTerm (X ^ 2 + X ^ 6) 8 4 0 k := by
  have hq : qp (X ^ 2 + X ^ 6) (X ^ 8) 0 4 k = fp 1 (2 + 0) 4 k * fp 1 (6 + 0) 4 k :=
    qp_split 2 6 0 4 k
  have h1 : fp 1 0 2 (2 * k + 1) = 2 * (fp 1 2 4 k * fp 1 4 4 k) := by
    have e := fp_succ' 1 0 2 (2 * k)
    have e2 := fp_two_mul 1 2 2 k
    norm_num at e e2 ⊢
    rw [e, e2]
  have h2 : fp 1 2 4 (k + 1) = (1 + X ^ 2) * fp 1 6 4 k := by
    have e := fp_succ' 1 2 4 k
    norm_num at e ⊢
    exact e
  unfold oddD gaTerm
  rw [inverse_eq_mul_inverse (isUnit_fp (-1) (a := 4) (by norm_num) 4 (2 * k + 1)) (fp44_odd k),
    hq, h1, h2]
  have h := two_mul_tri_add k
  rw [show 4 * tri (k + 1) = 2 * k ^ 2 + 2 * k by rw [tri_succ, sq]; omega]
  ring

lemma summable_evenD : Summable evenD := by
  rw [show evenD = baTerm (X ^ 0 + X ^ 4) 4 2 from funext evenD_eq]
  exact summable_baTerm _ (by norm_num) 2

lemma summable_oddD : Summable oddD := by
  apply summable_of_dvd
  intro N
  filter_upwards [eventually_ge_atTop N] with n hn
  apply X_pow_dvd_of_eq (fp 1 2 4 (n + 1) * fp 1 0 2 (2 * n + 1) *
      Ring.inverse (fp (-1) 4 4 (2 * n + 1)))
    (e := 2 * n ^ 2 + 2 * n) (by unfold oddD; ring)
  nlinarith

/-- Even half: `∑ e_k = (-p²;p²)_∞ (-p²;p⁴)_∞` (Andrews–Bailey, `x = p⁴`, `b = -1`, `c = p²`). -/
theorem evenD_sum : ∑' k, evenD k = ip 1 2 2 * ip 1 2 4 := by
  have hB : (∑' k, baTerm (X ^ 0 + X ^ 4) 4 2 k) * ip (-1) 2 4 = ip 1 2 8 * ip 1 6 8 := by
    rw [andrewsBailey_mul _ (by norm_num) (by norm_num)]
    exact iqp_split 0 4 2 (d := 2 * 4) (by norm_num)
  have hs : ip 1 2 8 * ip 1 6 8 = ip 1 2 4 := by
    simpa using ip_even_odd 1 2 (d := 4) (by norm_num)
  have hP : ip 1 2 2 * ip (-1) 2 4 = 1 := ip_one_mul_ip_neg_one (a := 2) two_pos
  simp_rw [evenD_eq]
  linear_combination (-(∑' k, baTerm (X ^ 0 + X ^ 4) 4 2 k)) * hP + ip 1 2 2 * hB + ip 1 2 2 * hs

/-- Odd half: `∑ o_k = 2 (-p²;p⁴)_∞ (-p⁴;p⁴)_∞²` (Andrews–Gauss, `x = p⁴`, `a = -p²`,
`b = -p⁶`). -/
theorem oddD_sum : ∑' k, oddD k = 2 * ip 1 2 4 * ip 1 4 4 ^ 2 := by
  have hg : (1 + qf (X ^ 2 + X ^ 6) (X ^ 8) 0 : ℤ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [qf] at this
  have hG := andrewsGauss_mul (X ^ 2 + X ^ 6) 8 (γ := 4) (by norm_num) 0 hg
  rw [iqp_split 2 6 (0 + 4) (d := 2 * 4) (by norm_num)] at hG
  norm_num at hG
  have h1 : (∑' k, oddD k) * (1 - X ^ 2) = 2 * ∑' k, gaTerm (X ^ 2 + X ^ 6) 8 4 0 k := by
    rw [← summable_oddD.tsum_mul_right, ← (summable_gaTerm _ 8 (by norm_num) 0).tsum_mul_left]
    simp_rw [oddD_mul]
  have h2 : ip (-1) 4 8 = (1 + -1 * X ^ 4) * ip (-1) 12 8 := ip_eq_mul (-1) 4 (by norm_num)
  have h3 : ip 1 2 4 = (1 + 1 * X ^ 2) * ip 1 6 4 := ip_eq_mul 1 2 (by norm_num)
  have hs : ip 1 6 8 * ip 1 10 8 = ip 1 6 4 := by
    simpa using ip_even_odd 1 6 (d := 4) (by norm_num)
  have hP : ip 1 4 4 * ip (-1) 4 8 = 1 := ip_one_mul_ip_neg_one (a := 4) (by norm_num)
  set S := ∑' k, oddD k
  set G := ∑' k, gaTerm (X ^ 2 + X ^ 6) 8 4 0 k
  -- `S (p⁴;p⁸)_∞² = 2 (-p²;p⁴)_∞`
  have key : S * ip (-1) 4 8 ^ 2 = 2 * ip 1 2 4 := by
    rw [h3, ← hs, ← hG, sq]
    nth_rewrite 1 [h2]
    linear_combination (1 + X ^ 2) * ip (-1) 4 8 * ip (-1) 12 8 * h1
  linear_combination (-(S * (ip 1 4 4 * ip (-1) 4 8 + 1))) * hP + ip 1 4 4 ^ 2 * key

/-- The exponent `2n₁²+2n₂²+n₃²-2n₁n₂-2n₂n₃-2n₁+n₃`. -/
def nahmExpD (a m b : ℕ) : ℤ :=
  2 * (a : ℤ) ^ 2 + 2 * (m : ℤ) ^ 2 + (b : ℤ) ^ 2 - 2 * a * m - 2 * m * b - 2 * a + b

lemma nahmExpD_eq (a m b : ℕ) : nahmExpD a m b =
    (((m : ℤ) - a) ^ 2 + ((m : ℤ) - a)) + (((m : ℤ) - b) ^ 2 - ((m : ℤ) - b)) +
      ((a : ℤ) ^ 2 - a) := by
  unfold nahmExpD; ring

lemma nahmExpD_nonneg (a m b : ℕ) : 0 ≤ nahmExpD a m b := by
  rw [nahmExpD_eq]
  have h1 := int_le_sq (-((m : ℤ) - a))
  have h2 := int_le_sq ((m : ℤ) - b)
  have h3 := int_le_sq (a : ℤ)
  nlinarith

lemma le_nahmExpD (a m b : ℕ) :
    (a : ℤ) ≤ nahmExpD a m b + 1 ∧ (m : ℤ) ≤ 2 * nahmExpD a m b + 2 ∧
      (b : ℤ) ≤ 3 * nahmExpD a m b + 3 := by
  rw [nahmExpD_eq]
  have h1 := int_le_sq (-((m : ℤ) - a))
  have h2 := int_le_sq ((m : ℤ) - b)
  have h3 := int_le_sq (a : ℤ)
  have s1 := sq_nonneg ((m : ℤ) - a)
  have s2 := sq_nonneg ((m : ℤ) - b)
  have s3 := sq_nonneg ((a : ℤ) - 1)
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The summand of the `(B₃,A₁)` Nahm sum with `b = (-2,0,1)`. -/
noncomputable def nahmTermD (n : ℕ × ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (nahmExpD n.1 n.2.1 n.2.2).toNat *
    Ring.inverse (fp (-1) 4 4 n.1 * fp (-1) 4 4 n.2.1 * fp (-1) 2 2 n.2.2)

lemma summable_nahmTermD : Summable nahmTermD := by
  rw [summable_iff_summable_coeff]
  intro d
  apply summable_of_hasFiniteSupport
  apply Set.Finite.subset
    (range (3 * d + 4) ×ˢ range (3 * d + 4) ×ˢ range (3 * d + 4)).finite_toSet
  intro n hn
  rw [Function.mem_support] at hn
  unfold nahmTermD at hn
  rw [coeff_X_pow_mul'] at hn
  have hle : (nahmExpD n.1 n.2.1 n.2.2).toNat ≤ d := by
    by_contra h
    exact hn (by simp [h])
  have hle' : nahmExpD n.1 n.2.1 n.2.2 ≤ d := by
    have := Int.toNat_of_nonneg (nahmExpD_nonneg n.1 n.2.1 n.2.2)
    omega
  obtain ⟨h1, h2, h3⟩ := le_nahmExpD n.1 n.2.1 n.2.2
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
  omega

lemma nahmTermD_even (k a b : ℕ) :
    nahmTermD (a, 2 * k, b) = (X ^ (2 * k ^ 2) * Ring.inverse (fp (-1) 4 4 (2 * k))) *
      (shTerm 2 1 k a * shTermM 1 (2 * k) b) := by
  unfold nahmTermD shTerm shTermM
  simp only [Ring.mul_inverse_rev, show 2 * 1 = 2 by rfl, show 2 * 2 = 4 by rfl]
  have he : (nahmExpD a (2 * k) b).toNat = 2 * k ^ 2 + (shExp 2 1 a k + shExpM 1 b (2 * k)) := by
    apply toNat_eq_of_cast (nahmExpD_nonneg _ _ _)
    push_cast
    rw [shExp_cast 2 1 a k le_rfl, shExpM_cast]
    unfold nahmExpD
    push_cast
    ring
  rw [he, pow_add, pow_add]
  ring

lemma nahmTermD_odd (k a b : ℕ) :
    nahmTermD (a, 2 * k + 1, b) =
      (X ^ (2 * k ^ 2 + 2 * k) * Ring.inverse (fp (-1) 4 4 (2 * k + 1))) *
        (shTerm 2 0 (k + 1) a * shTermM 1 (2 * k + 1) b) := by
  unfold nahmTermD shTerm shTermM
  simp only [Ring.mul_inverse_rev, show 2 * 1 = 2 by rfl, show 2 * 2 = 4 by rfl]
  have he : (nahmExpD a (2 * k + 1) b).toNat =
      2 * k ^ 2 + 2 * k + (shExp 2 0 a (k + 1) + shExpM 1 b (2 * k + 1)) := by
    apply toNat_eq_of_cast (nahmExpD_nonneg _ _ _)
    push_cast
    rw [shExp_cast 2 0 a (k + 1) (by norm_num), shExpM_cast]
    unfold nahmExpD
    push_cast
    ring
  rw [he, pow_add, pow_add]
  ring

theorem nahmD_reduction :
    HasSum nahmTermD (2 * ip 1 4 4 * ip 1 2 2 * ∑' k, evenD k +
      ip 1 2 4 * ip 1 2 2 * ∑' k, oddD k) := by
  apply hasSum_of_fibers summable_nahmTermD
  · convert summable_evenD.hasSum.mul_left (2 * ip 1 4 4 * ip 1 2 2) using 1
    funext k
    rw [fiber_tsum_of_factor summable_nahmTermD (2 * k) _ (shiftedEuler 2 1 k two_pos le_rfl)
      (shiftedEulerM 1 (2 * k) one_pos) (nahmTermD_even k)]
    have h4 := ip_one_zero 4 (by norm_num)
    norm_num at h4 ⊢
    rw [h4]
    unfold evenD
    ring
  · convert summable_oddD.hasSum.mul_left (ip 1 2 4 * ip 1 2 2) using 1
    funext k
    rw [fiber_tsum_of_factor summable_nahmTermD (2 * k + 1) _
      (shiftedEuler 2 0 (k + 1) two_pos (by norm_num)) (shiftedEulerM 1 (2 * k + 1) one_pos)
      (nahmTermD_odd k)]
    norm_num
    unfold oddD
    ring

/-- `(B₃,A₁)`, `b = (-2,0,1)`, in `ip` notation: the sum is `4 (-p²;p²)_∞³`. -/
theorem nahm_B3A1_F2_ip : HasSum nahmTermD (4 * ip 1 2 2 ^ 3) := by
  have hR := nahmD_reduction
  rw [evenD_sum, oddD_sum] at hR
  have h : ip 1 2 4 * ip 1 4 4 = ip 1 2 2 := by
    simpa using ip_even_odd 1 2 (d := 2) (by norm_num)
  convert hR using 1
  linear_combination (-(2 * ip 1 2 2 ^ 2 + 2 * ip 1 2 2 * (ip 1 2 4 * ip 1 4 4 + ip 1 2 2))) * h

/-- **F2, `(B₃,A₁)` with `B = (-1,0,½)`** (`b = (-2,0,1)` in `p`-units). With `p = X = q^{1/2}`:
`∑_{n ∈ ℕ³} p^{2n₁²+2n₂²+n₃²-2n₁n₂-2n₂n₃-2n₁+n₃} / ((p⁴;p⁴)_{n₁}(p⁴;p⁴)_{n₂}(p²;p²)_{n₃})
  = 4 (-p²;p²)_∞³ = 4 (-q;q)_∞³`.
The exponent is a nonnegative integer (`nahmExpD_nonneg`). -/
theorem nahm_B3A1_F2 :
    HasSum (fun n : ℕ × ℕ × ℕ ↦
        (X : ℤ⟦X⟧) ^ (2 * (n.1 : ℤ) ^ 2 + 2 * (n.2.1 : ℤ) ^ 2 + (n.2.2 : ℤ) ^ 2 -
            2 * n.1 * n.2.1 - 2 * n.2.1 * n.2.2 - 2 * n.1 + n.2.2).toNat *
          Ring.inverse ((∏ i ∈ range n.1, (1 - X ^ (4 * (i + 1)))) *
            (∏ i ∈ range n.2.1, (1 - X ^ (4 * (i + 1)))) *
            (∏ i ∈ range n.2.2, (1 - X ^ (2 * (i + 1))))))
      (4 * (∏' i, (1 + (X : ℤ⟦X⟧) ^ (2 + 2 * i))) ^ 3) := by
  simp only [← ip_one_eq_tprod]
  convert nahm_B3A1_F2_ip using 1
  funext n
  unfold nahmTermD nahmExpD
  rw [fp_neg_one_eq 4, fp_neg_one_eq 4, fp_neg_one_eq 2]

end QSeries
end Ramanujan
