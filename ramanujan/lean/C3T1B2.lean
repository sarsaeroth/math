import F0C2

/-!
# (C3,T1), `B = (-1,1,0)`, end to end (preprint Theorem `thm:C3T1`, `a = 2`)

With `q = X` and
`f(q) = ∑_{n∈ℕ³} q^{n₁²+n₂²+2n₃²-n₁n₂-2n₂n₃-n₁+n₂}/((q;q)_{n₁}(q;q)_{n₂}(q²;q²)_{n₃})`:

`(q;q)_∞ f(q) = q(-q;q²)³_∞ (q⁸,q²⁸,q³⁶;q³⁶)_∞ + 2(-q²;q²)³_∞ Θ₄(-q)`,
`Θ₄(-q) = ∑_{n∈ℤ} (-1)^{n(n+1)/2} q^{(9n²-n)/2}` (`c3t1_B2`).

`U' = q · U_{(-1,1,0)}` is the `V₀₀₀` chain with one more power of `q` (Euler shift `2i+3`) and the
pair (P1′) = Lemma A applied to (P1) (`baileyPair_shift pairP1`); `V' = q · V_{(-1,1,0)}` is the
`U₀₀₀` chain with Euler shift `2i+2` and the pair (P2) at `t = -q`.
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

lemma u2T_eq (l j : ℕ) : u2T (l, j) = X ^ (l + 1) * vT (l, j) := by unfold u2T vT; ring
lemma v2T_eq (l j : ℕ) : v2T (l, j) = X ^ (l + 1) * uT (l, j) := by unfold v2T uT; ring

/-! ### `U'` -/

noncomputable def tU2 (q : ℕ × ℕ × ℕ) : ℤ⟦X⟧ := X ^ (q.1 + q.2.1 + 1) * tV q

/-- The chain form of `U'` (pair (P1′), relative to `x`). -/
noncomputable def fU2 (q : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * (q.1 + q.2) + 2 * (q.1 + q.2) ^ 2 + (2 * q.1 + 2 * q.1 ^ 2)) *
    ((1 - X ^ (2 + 2 * q.1)) * betaP1 (q.1 + 1)) * Ring.inverse (fp (-1) 2 2 q.2)

lemma summable_tU2 : Summable tU2 := by
  apply summable_of_exp_bound (fun q ↦ q.1 + q.2.1 + 1 + (2 * (q.1 + q.2.2) ^ 2 + 2 * (q.1 + q.2.2) + 1 +
      (q.1 + q.2.1) ^ 2 + (q.1 + q.2.1) + (3 * q.1 + 4 * tri q.1)))
    (fun q ↦ Ring.inverse (1 - X) * Ring.inverse (fp (-1) 2 2 q.1 * fp (-1) 3 2 q.1 *
      fp (-1) 2 2 (q.1 + q.2.1 - q.1) * fp (-1) 2 2 (q.1 + q.2.2 - q.1)))
  · intro q; unfold tU2 tV cvV; rw [pow_add, pow_add]; ring
  · intro m
    apply (range (m + 1) ×ˢ range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    refine ⟨by omega, by omega, by omega⟩

lemma summable_fU2 : Summable fU2 := by
  apply summable_of_exp_bound (fun q ↦ 2 * (q.1 + q.2) + 2 * (q.1 + q.2) ^ 2 + (2 * q.1 + 2 * q.1 ^ 2))
    (fun q ↦ (1 - X ^ (2 + 2 * q.1)) * betaP1 (q.1 + 1) * Ring.inverse (fp (-1) 2 2 q.2))
  · intro q; unfold fU2; ring
  · intro m
    apply (range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    refine ⟨by omega, by omega⟩

lemma hasSum_u2T : HasSum u2T (∑' q, tU2 q) := by
  have h1 := (eW.symm.hasSum_iff).mpr summable_tU2.hasSum
  have h2 := h1.sigma (fun p ↦ hasSum_fintype _)
  convert h2 using 1
  funext p
  obtain ⟨l, j⟩ := p
  show u2T (l, j) = ∑ b : ↥(range (min l j + 1)), tU2 ((b : ℕ), l - b, j - b)
  rw [Finset.sum_coe_sort (range (min l j + 1)) (fun i ↦ tU2 (i, l - i, j - i))]
  rw [u2T_eq, vT_eq, qcv_V, mul_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  unfold tU2 tV
  simp only
  rw [show i + (l - i) = l by omega, show i + (j - i) = j by omega]

lemma tU2_fiber (i : ℕ) :
    HasSum (fun ab : ℕ × ℕ ↦ tU2 (i, ab)) (X ^ 2 * ip 1 1 2 * ∑' b, fU2 (i, b)) := by
  set u : ℕ → ℤ⟦X⟧ := fun a ↦ X ^ ((2 * i + 3) * a + 2 * tri a) * Ring.inverse (fp (-1) 2 2 a)
    with hu
  have hU : HasSum u (ip 1 (2 * i + 3) 2) := euler (2 * i + 3) (b := 2) two_pos
  have hV : HasSum (fun b ↦ fU2 (i, b)) (∑' b, fU2 (i, b)) := (summable_fU2.prod_factor i).hasSum
  have hUV : Summable fun ab : ℕ × ℕ ↦ u ab.1 * fU2 (i, ab.2) := by
    apply summable_of_exp_bound (fun ab ↦ (2 * i + 3) * ab.1 + 2 * tri ab.1 +
        (2 * (i + ab.2) + 2 * (i + ab.2) ^ 2 + (2 * i + 2 * i ^ 2)))
      (fun ab ↦ Ring.inverse (fp (-1) 2 2 ab.1) *
        ((1 - X ^ (2 + 2 * i)) * betaP1 (i + 1) * Ring.inverse (fp (-1) 2 2 ab.2)))
    · intro ab; simp only [hu, fU2]; rw [pow_add]; ring
    · intro m
      apply (range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
      intro ab hab
      simp only [Set.mem_setOf_eq] at hab
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      refine ⟨by nlinarith, by nlinarith⟩
  have hip : ip 1 1 2 = fp 1 1 2 (i + 1) * ip 1 (2 * i + 3) 2 := by
    rw [ip_eq_fp_mul 1 1 two_pos (i + 1), show 1 + 2 * (i + 1) = 2 * i + 3 by ring]
  convert (hU.mul hV hUV).mul_left (X ^ 2 * fp 1 1 2 (i + 1)) using 1
  · funext ab
    obtain ⟨a, b⟩ := ab
    simp only [tU2, tV, cvV, hu, fU2, betaP1]
    rw [show i + a - i = a by omega, show i + b - i = b by omega, fp_succ (-1) 2 2 i, fp24_split,
      fp12_succ]
    have ee : i + a + 1 + (2 * (i + b) ^ 2 + 2 * (i + b) + 1 + (i + a) ^ 2 + (i + a)) + (3 * i + 4 * tri i) =
        2 + ((2 * i + 3) * a + 2 * tri a) + (2 * (i + b) + 2 * (i + b) ^ 2 + (2 * i + 2 * i ^ 2)) +
          2 * tri (i + 1) := by
      have := two_mul_tri_add a; have := two_mul_tri_add i; rw [tri_succ]; rw [sq, sq, sq] at *
      nlinarith
    have e : (X : ℤ⟦X⟧) ^ (i + a + 1) * X ^ (2 * (i + b) ^ 2 + 2 * (i + b) + 1 + (i + a) ^ 2 + (i + a)) *
        X ^ (3 * i + 4 * tri i) = X ^ 2 * X ^ ((2 * i + 3) * a + 2 * tri a) *
          X ^ (2 * (i + b) + 2 * (i + b) ^ 2 + (2 * i + 2 * i ^ 2)) * X ^ (2 * tri (i + 1)) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ee]
    have hw : IsUnit (1 + -1 * X ^ (2 + 2 * i) : ℤ⟦X⟧) := isUnit_one_add_X_pow (-1) (by omega)
    have hwi : (1 + -1 * X ^ (2 + 2 * i) : ℤ⟦X⟧) * Ring.inverse (1 + -1 * X ^ (2 + 2 * i)) = 1 :=
      Ring.mul_inverse_cancel _ hw
    have hf : IsUnit (fp 1 1 2 (i + 1)) := isUnit_fp _ one_pos _ _
    have hfi : fp 1 1 2 (i + 1) * Ring.inverse (fp 1 1 2 (i + 1)) = 1 := Ring.mul_inverse_cancel _ hf
    simp only [Ring.mul_inverse_rev]
    set I := Ring.inverse (fp (-1) 2 2 b) * Ring.inverse (fp (-1) 2 2 a) * Ring.inverse (fp (-1) 3 2 i) *
      Ring.inverse (1 - X) * Ring.inverse (fp (-1) 2 2 i) with hI
    set XR := (X : ℤ⟦X⟧) ^ 2 * X ^ ((2 * i + 3) * a + 2 * tri a) *
      X ^ (2 * (i + b) + 2 * (i + b) ^ 2 + (2 * i + 2 * i ^ 2)) * X ^ (2 * tri (i + 1)) with hXR
    linear_combination I * e - (I * XR) * hwi -
      (I * XR * (1 + -1 * X ^ (2 + 2 * i)) * Ring.inverse (1 + -1 * X ^ (2 + 2 * i))) * hfi
  · rw [hip]; ring

/-- `α′` of (P1′) = Lemma A applied to (P1). -/
noncomputable def alphaP1s (r : ℕ) : ℤ⟦X⟧ :=
  Ring.inverse (1 - X ^ 2) * (cSh 2 r * alphaP1 r + Ring.inverse (1 + X ^ (2 * (r + 1))) * alphaP1 (r + 1))

lemma alphaP1_even (k : ℕ) : alphaP1 (2 * k) = alphaP2 (X ^ 4) k := by
  simp [alphaP1]
lemma alphaP1_odd (k : ℕ) : alphaP1 (2 * k + 1) = 0 := by
  simp [alphaP1, Nat.add_mod]

lemma alphaP1s_even_term (K : ℕ) (hK : 0 < K) :
    (X : ℤ⟦X⟧) ^ (2 * (2 * K) + 2 * (2 * K) ^ 2) * (X ^ (2 * (2 * K) + 2 * (2 * K) ^ 2) * alphaP1s (2 * K)) =
      Ring.inverse (1 - X ^ 2) * ((-1) ^ K * X ^ (28 * K + 36 * tri K)) := by
  unfold alphaP1s
  rw [alphaP1_even, alphaP1_odd]
  simp only [cSh, if_neg (show 2 * K ≠ 0 by omega), alphaP2, wt, if_neg (show K ≠ 0 by omega)]
  rw [← pow_mul, ← pow_mul, show 4 * K = 2 * (2 * K) by ring]
  have hw : IsUnit (1 + X ^ (2 * (2 * K)) : ℤ⟦X⟧) := isUnit_one_add_X_pow' (by omega)
  have hwi : (1 + X ^ (2 * (2 * K)) : ℤ⟦X⟧) * Ring.inverse (1 + X ^ (2 * (2 * K))) = 1 :=
    Ring.mul_inverse_cancel _ hw
  have h2 := two_mul_tri_add K
  have ee : 2 * (2 * K) + 2 * (2 * K) ^ 2 + (2 * (2 * K) + 2 * (2 * K) ^ 2) + 2 * (2 * K) + 4 * tri K =
      28 * K + 36 * tri K := by rw [sq] at *; nlinarith
  have e : (X : ℤ⟦X⟧) ^ (2 * (2 * K) + 2 * (2 * K) ^ 2) * X ^ (2 * (2 * K) + 2 * (2 * K) ^ 2) *
      X ^ (2 * (2 * K)) * X ^ (4 * tri K) = X ^ (28 * K + 36 * tri K) := by
    rw [← pow_add, ← pow_add, ← pow_add, ee]
  linear_combination (Ring.inverse (1 - X ^ 2) * (-1) ^ K * X ^ (2 * (2 * K) + 2 * (2 * K) ^ 2) *
    X ^ (2 * (2 * K) + 2 * (2 * K) ^ 2) * X ^ (2 * (2 * K)) * X ^ (4 * tri K)) * hwi +
    (Ring.inverse (1 - X ^ 2) * (-1) ^ K) * e

lemma alphaP1s_odd_term (k : ℕ) :
    (X : ℤ⟦X⟧) ^ (2 * (2 * k + 1) + 2 * (2 * k + 1) ^ 2) *
      (X ^ (2 * (2 * k + 1) + 2 * (2 * k + 1) ^ 2) * alphaP1s (2 * k + 1)) =
      Ring.inverse (1 - X ^ 2) * ((-1) ^ (k + 1) * X ^ (8 * (k + 1) + 36 * tri (k + 1))) := by
  unfold alphaP1s
  rw [alphaP1_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, alphaP1_even]
  simp only [alphaP2, wt, if_neg (Nat.succ_ne_zero k)]
  rw [← pow_mul, ← pow_mul, show 4 * (k + 1) = 2 * (2 * (k + 1)) by ring]
  have hw : IsUnit (1 + X ^ (2 * (2 * (k + 1))) : ℤ⟦X⟧) := isUnit_one_add_X_pow' (by omega)
  have hwi : (1 + X ^ (2 * (2 * (k + 1))) : ℤ⟦X⟧) * Ring.inverse (1 + X ^ (2 * (2 * (k + 1)))) = 1 :=
    Ring.mul_inverse_cancel _ hw
  have h2 := two_mul_tri_add (k + 1)
  have ee : 2 * (2 * k + 1) + 2 * (2 * k + 1) ^ 2 + (2 * (2 * k + 1) + 2 * (2 * k + 1) ^ 2) +
      4 * tri (k + 1) = 8 * (k + 1) + 36 * tri (k + 1) := by rw [sq] at *; nlinarith
  have e : (X : ℤ⟦X⟧) ^ (2 * (2 * k + 1) + 2 * (2 * k + 1) ^ 2) *
      X ^ (2 * (2 * k + 1) + 2 * (2 * k + 1) ^ 2) * X ^ (4 * tri (k + 1)) =
      X ^ (8 * (k + 1) + 36 * tri (k + 1)) := by
    rw [← pow_add, ← pow_add, ee]
  linear_combination (Ring.inverse (1 - X ^ 2) * (-1) ^ (k + 1) *
    X ^ (2 * (2 * k + 1) + 2 * (2 * k + 1) ^ 2) * X ^ (2 * (2 * k + 1) + 2 * (2 * k + 1) ^ 2) *
    X ^ (4 * tri (k + 1))) * hwi + (Ring.inverse (1 - X ^ 2) * (-1) ^ (k + 1)) * e

/-- `∑_n x^{2n²+2n} α′_n = Θ₂(q⁴)/(1-x)`, `Θ₂(q⁴) = (q⁸,q²⁸,q³⁶;q³⁶)_∞`. -/
theorem sum_alphaP1s_theta :
    HasSum (fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (2 * n + 2 * n ^ 2) * (X ^ (2 * n + 2 * n ^ 2) * alphaP1s n))
      (Ring.inverse (1 - X ^ 2) * (ip (-1) 8 36 * ip (-1) 28 36 * ip (-1) 36 36)) := by
  have hJ := jacobiTripleProduct (-1) (by ring) 8 28 (by norm_num)
  rw [show (8 + 28 : ℕ) = 36 by norm_num] at hJ
  rw [hJ]
  set F : ℕ → ℤ⟦X⟧ := fun n ↦ (-1) ^ n * X ^ (8 * n + 36 * tri n) with hF
  set G : ℕ → ℤ⟦X⟧ := fun m ↦ (-1) ^ (m + 1) * X ^ (28 * (m + 1) + 36 * tri (m + 1)) with hG
  have hsF : Summable F := summable_sign_pow (fun n ↦ 8 * n + 36 * tri n) (fun n ↦ by omega)
  have hsG : Summable G := by
    have := summable_sign_pow (fun m ↦ 28 * (m + 1) + 36 * tri (m + 1)) (fun n ↦ by omega)
    convert this.mul_left (-1) using 1; funext m; simp only [hG]; ring
  set g : ℕ → ℤ⟦X⟧ := fun n ↦ if n = 0 then F 0 else G (n - 1) with hg
  have hgs : HasSum g (∑' n, G n + F 0) := by
    have e : (fun n ↦ g (n + 1)) = G := by
      funext n; simp only [hg]; rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    have := (hasSum_nat_add_iff 1).mp (show HasSum (fun n ↦ g (n + 1)) (∑' n, G n) by
      rw [e]; exact hsG.hasSum)
    rwa [sum_range_one, show g 0 = F 0 by simp [hg]] at this
  have hF1 : HasSum (fun n ↦ F (n + 1)) (∑' n, F n - F 0) := by
    have := (hasSum_nat_add_iff' 1).mpr hsF.hasSum
    simpa using this
  set f : ℕ → ℤ⟦X⟧ := fun n ↦ (X : ℤ⟦X⟧) ^ (2 * n + 2 * n ^ 2) * (X ^ (2 * n + 2 * n ^ 2) * alphaP1s n)
    with hf
  have he : HasSum (fun k ↦ f (2 * k)) (Ring.inverse (1 - X ^ 2) * (∑' n, G n + F 0)) := by
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp (hgs.mul_left (Ring.inverse (1 - X ^ 2)))
    funext k
    simp only [hf, hg]
    rcases k with _ | k
    · simp [hF, alphaP1s, cSh, alphaP1_odd, alphaP1, alphaP2, wt]
    · rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel, alphaP1s_even_term (k + 1) (by omega)]
  have ho : HasSum (fun k ↦ f (2 * k + 1)) (Ring.inverse (1 - X ^ 2) * (∑' n, F n - F 0)) := by
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp (hF1.mul_left (Ring.inverse (1 - X ^ 2)))
    funext k
    simp only [hf]
    rw [alphaP1s_odd_term k]
  have := HasSum.even_add_odd he ho
  convert this using 1
  ring

/-- **`U'` as a product**: `U' = q²(-q;q²)_∞ Θ₂(q⁴)/(q²;q²)_∞`. -/
theorem U2_product :
    HasSum u2T (X ^ 2 * ip 1 1 2 * ((ip (-1) 8 36 * ip (-1) 28 36 * ip (-1) 36 36) *
      Ring.inverse (ip (-1) 2 2))) := by
  have h1 : HasSum (fun i ↦ X ^ 2 * ip 1 1 2 * ∑' b, fU2 (i, b)) (∑' q, tU2 q) := by
    have hsum : Summable (fun q : ℕ × (ℕ × ℕ) ↦ tU2 q) := summable_tU2
    exact hsum.hasSum.prod_fiberwise tU2_fiber
  have h2 : HasSum (fun i ↦ X ^ 2 * ip 1 1 2 * ∑' b, fU2 (i, b)) (X ^ 2 * ip 1 1 2 * ∑' q, fU2 q) :=
    (summable_fU2.hasSum.prod_fiberwise (fun i ↦ (summable_fU2.prod_factor i).hasSum)).mul_left _
  have h3 : HasSum (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fU2 c) (∑' q, fU2 q) :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      summable_fU2.hasSum).sigma (fun n ↦ hasSum_fintype _)
  have hC := baileyPair_chain (s := 2) (d := 2) two_pos (baileyPair_shift two_pos pairP1)
  have hL := bailey_lemma (s := 2) (d := 2) two_pos hC
  have hT : (∑' n, (X : ℤ⟦X⟧) ^ (2 * n + 2 * n ^ 2) * (X ^ (2 * n + 2 * n ^ 2) *
      (Ring.inverse (1 - X ^ 2) * (cSh 2 n * alphaP1 n +
        Ring.inverse (1 + X ^ (2 * (n + 1))) * alphaP1 (n + 1))))) =
      Ring.inverse (1 - X ^ 2) * (ip (-1) 8 36 * ip (-1) 28 36 * ip (-1) 36 36) :=
    sum_alphaP1s_theta.tsum_eq
  rw [hT] at hL
  have e : (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fU2 c) = fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (2 * n + 2 * n ^ 2) *
      ∑ k ∈ range (n + 1), X ^ (2 * k + 2 * k ^ 2) * ((1 - X ^ (2 + 2 * k)) * betaP1 (k + 1)) *
        Ring.inverse (fp (-1) 2 2 (n - k)) := by
    funext n
    rw [Finset.sum_coe_sort (antidiagonal n) fU2, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    simp only [fU2]
    rw [show k + (n - k) = n by omega, pow_add]
    ring
  rw [e] at h3
  have hv := h3.unique hL
  have hW := hasSum_u2T
  rw [h1.unique h2, hv] at hW
  convert hW using 1
  have hip2 : ip (-1) 2 2 = (1 - X ^ 2) * ip (-1) (2 + 2) 2 := by
    rw [ip_eq_mul (-1) 2 two_pos]; ring
  rw [hip2, Ring.mul_inverse_rev]
  ring

/-! ### `V'` -/

noncomputable def tV2 (q : ℕ × ℕ × ℕ) : ℤ⟦X⟧ := X ^ (q.1 + q.2.1 + 1) * tU q

/-- The chain form of `V'` (pair (P2) at `t = -q`, relative to `1`). -/
noncomputable def fV2 (q : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * (q.1 + q.2) ^ 2 + 2 * q.1 ^ 2) * betaP2 (-X) q.1 * Ring.inverse (fp (-1) 2 2 q.2)

lemma summable_tV2 : Summable tV2 := by
  apply summable_of_exp_bound (fun q ↦ q.1 + q.2.1 + 1 + (2 * (q.1 + q.2.2) ^ 2 + (q.1 + q.2.1) ^ 2 +
      (q.1 + 4 * tri q.1)))
    (fun q ↦ Ring.inverse (fp (-1) 2 2 q.1 * fp (-1) 1 2 q.1 *
      fp (-1) 2 2 (q.1 + q.2.1 - q.1) * fp (-1) 2 2 (q.1 + q.2.2 - q.1)))
  · intro q; unfold tV2 tU cvU; rw [pow_add, pow_add]; ring
  · intro m
    apply (range (m + 1) ×ˢ range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    refine ⟨by omega, by omega, by nlinarith⟩

lemma summable_fV2 : Summable fV2 := by
  apply summable_of_exp_bound (fun q ↦ 2 * (q.1 + q.2) ^ 2 + 2 * q.1 ^ 2)
    (fun q ↦ betaP2 (-X) q.1 * Ring.inverse (fp (-1) 2 2 q.2))
  · intro q; unfold fV2; ring
  · intro m
    apply (range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    have h2 := Nat.le_self_pow (n := 2) (by norm_num) (q.1 + q.2)
    refine ⟨by omega, by omega⟩

lemma hasSum_v2T : HasSum v2T (∑' q, tV2 q) := by
  have h1 := (eW.symm.hasSum_iff).mpr summable_tV2.hasSum
  have h2 := h1.sigma (fun p ↦ hasSum_fintype _)
  convert h2 using 1
  funext p
  obtain ⟨l, j⟩ := p
  show v2T (l, j) = ∑ b : ↥(range (min l j + 1)), tV2 ((b : ℕ), l - b, j - b)
  rw [Finset.sum_coe_sort (range (min l j + 1)) (fun i ↦ tV2 (i, l - i, j - i))]
  rw [v2T_eq, uT_eq, qcv_U, mul_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  unfold tV2 tU
  simp only
  rw [show i + (l - i) = l by omega, show i + (j - i) = j by omega]

lemma betaP2_negX (i : ℕ) :
    betaP2 (-X) i = X ^ (i ^ 2) * Ring.inverse (fp (-1) 4 4 i * fp (-1) 1 2 i) := by
  unfold betaP2
  have hq : qpo ((-X : ℤ⟦X⟧) ^ 2) (-(-X)) i = fp (-1) 1 2 i := by
    rw [fpqX1]; congr 1 <;> ring
  rw [hq, show (-X : ℤ⟦X⟧) ^ (i ^ 2) = (-1) ^ (i ^ 2) * X ^ (i ^ 2) from neg_pow X (i ^ 2),
    neg_one_pow_sq]
  have : ((-1 : ℤ⟦X⟧)) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; simp
  linear_combination (X ^ (i ^ 2) * Ring.inverse (fp (-1) 4 4 i * fp (-1) 1 2 i)) * this

lemma tV2_fiber (i : ℕ) :
    HasSum (fun ab : ℕ × ℕ ↦ tV2 (i, ab)) (X * ip 1 2 2 * ∑' b, fV2 (i, b)) := by
  set u : ℕ → ℤ⟦X⟧ := fun a ↦ X ^ ((2 * i + 2) * a + 2 * tri a) * Ring.inverse (fp (-1) 2 2 a)
    with hu
  have hU : HasSum u (ip 1 (2 * i + 2) 2) := euler (2 * i + 2) (b := 2) two_pos
  have hV : HasSum (fun b ↦ fV2 (i, b)) (∑' b, fV2 (i, b)) := (summable_fV2.prod_factor i).hasSum
  have hUV : Summable fun ab : ℕ × ℕ ↦ u ab.1 * fV2 (i, ab.2) := by
    apply summable_of_exp_bound (fun ab ↦ (2 * i + 2) * ab.1 + 2 * tri ab.1 +
        (2 * (i + ab.2) ^ 2 + 2 * i ^ 2))
      (fun ab ↦ Ring.inverse (fp (-1) 2 2 ab.1) * (betaP2 (-X) i * Ring.inverse (fp (-1) 2 2 ab.2)))
    · intro ab; simp only [hu, fV2]; rw [pow_add]; ring
    · intro m
      apply (range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
      intro ab hab
      simp only [Set.mem_setOf_eq] at hab
      have h2 := Nat.le_self_pow (n := 2) (by norm_num) (i + ab.2)
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      refine ⟨by nlinarith, by omega⟩
  have hip : ip 1 2 2 = fp 1 2 2 i * ip 1 (2 * i + 2) 2 := by
    rw [ip_eq_fp_mul 1 2 two_pos i, show 2 + 2 * i = 2 * i + 2 by ring]
  convert (hU.mul hV hUV).mul_left (X * fp 1 2 2 i) using 1
  · funext ab
    obtain ⟨a, b⟩ := ab
    simp only [tV2, tU, cvU, hu, fV2, betaP2_negX]
    rw [show i + a - i = a by omega, show i + b - i = b by omega, fp44_split]
    have ee : i + a + 1 + (2 * (i + b) ^ 2 + (i + a) ^ 2) + (i + 4 * tri i) =
        1 + ((2 * i + 2) * a + 2 * tri a) + (2 * (i + b) ^ 2 + 2 * i ^ 2) + i ^ 2 := by
      have := two_mul_tri_add a; have := two_mul_tri_add i; rw [sq, sq, sq] at *; nlinarith
    have e : (X : ℤ⟦X⟧) ^ (i + a + 1) * X ^ (2 * (i + b) ^ 2 + (i + a) ^ 2) * X ^ (i + 4 * tri i) =
        X * X ^ ((2 * i + 2) * a + 2 * tri a) * X ^ (2 * (i + b) ^ 2 + 2 * i ^ 2) * X ^ (i ^ 2) := by
      rw [← pow_add, ← pow_add, ← pow_succ', ← pow_add, ← pow_add, ee]; ring_nf
    have hf : IsUnit (fp 1 2 2 i) := isUnit_fp _ two_pos _ _
    have hfi : fp 1 2 2 i * Ring.inverse (fp 1 2 2 i) = 1 := Ring.mul_inverse_cancel _ hf
    simp only [Ring.mul_inverse_rev]
    set I := Ring.inverse (fp (-1) 2 2 b) * Ring.inverse (fp (-1) 2 2 a) * Ring.inverse (fp (-1) 1 2 i) *
      Ring.inverse (fp (-1) 2 2 i) with hI
    linear_combination I * e - (I * X * X ^ ((2 * i + 2) * a + 2 * tri a) *
      X ^ (2 * (i + b) ^ 2 + 2 * i ^ 2) * X ^ (i ^ 2)) * hfi
  · rw [hip]; ring

/-- `Θ₄(-q)`, part 1: `(-1)^{n(n+1)/2} q^{(9n²-n)/2}`, `n ≥ 0`. -/
noncomputable def t4a (n : ℕ) : ℤ⟦X⟧ := (-1) ^ tri (n + 1) * X ^ (4 * n ^ 2 + tri n)

/-- `Θ₄(-q)`, part 2: `(-1)^{n(n-1)/2} q^{(9n²+n)/2}`, `n = r + 1 ≥ 1`. -/
noncomputable def t4b (r : ℕ) : ℤ⟦X⟧ :=
  (-1) ^ tri (r + 1) * X ^ (4 * (r + 1) ^ 2 + tri (r + 1) + (r + 1))

lemma summable_t4a : Summable t4a := by
  apply summable_of_dvd; intro N
  filter_upwards [eventually_ge_atTop N] with n hn
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _

lemma summable_t4b : Summable t4b := by
  apply summable_of_dvd; intro N
  filter_upwards [eventually_ge_atTop N] with n hn
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _

/-- `∑_n x^{2n²} α^{(2)}_n(-q) = Θ₄(-q)`. -/
theorem sum_alphaP2_negX :
    HasSum (fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (0 * n + 2 * n ^ 2) * (X ^ (0 * n + 2 * n ^ 2) * alphaP2 (-X) n))
      (∑' n, t4a n + ∑' n, t4b n) := by
  set g : ℕ → ℤ⟦X⟧ := fun n ↦ if n = 0 then 0 else t4b (n - 1) with hg
  have hgs : HasSum g (∑' m, t4b m) := by
    have e : (fun n ↦ g (n + 1)) = t4b := by
      funext n; simp only [hg]; rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    have h1 : HasSum (fun n ↦ g (n + 1)) (∑' m, t4b m) := by rw [e]; exact summable_t4b.hasSum
    have h0 : g 0 = 0 := by simp only [hg, ite_true]
    have := (hasSum_nat_add_iff 1).mp h1
    rwa [sum_range_one, h0, add_zero] at this
  convert summable_t4a.hasSum.add hgs using 1
  funext n
  simp only [hg, alphaP2, wt, t4a, t4b]
  rcases n with _ | n
  · simp [tri]
  · simp only [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    rw [neg_pow X (n + 1), neg_pow X (tri (n + 1)), tri_succ (n + 1)]
    have h2 : ((-1 : ℤ⟦X⟧)) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; simp
    have e1 : (X : ℤ⟦X⟧) ^ (0 * (n + 1) + 2 * (n + 1) ^ 2) * X ^ (0 * (n + 1) + 2 * (n + 1) ^ 2) =
        X ^ (4 * (n + 1) ^ 2) := by rw [← pow_add]; ring_nf
    rw [← mul_assoc, e1]
    linear_combination ((-1) ^ tri (n + 1) * X ^ (4 * (n + 1) ^ 2) * X ^ tri (n + 1) * X ^ (n + 1)) * h2

/-- **`V'` as a product**: `V' = q(-q²;q²)_∞ Θ₄(-q)/(q²;q²)_∞`. -/
theorem V2_product :
    HasSum v2T (X * ip 1 2 2 * ((∑' n, t4a n + ∑' n, t4b n) * Ring.inverse (ip (-1) 2 2))) := by
  have h1 : HasSum (fun i ↦ X * ip 1 2 2 * ∑' b, fV2 (i, b)) (∑' q, tV2 q) := by
    have hsum : Summable (fun q : ℕ × (ℕ × ℕ) ↦ tV2 q) := summable_tV2
    exact hsum.hasSum.prod_fiberwise tV2_fiber
  have h2 : HasSum (fun i ↦ X * ip 1 2 2 * ∑' b, fV2 (i, b)) (X * ip 1 2 2 * ∑' q, fV2 q) :=
    (summable_fV2.hasSum.prod_fiberwise (fun i ↦ (summable_fV2.prod_factor i).hasSum)).mul_left _
  have h3 : HasSum (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fV2 c) (∑' q, fV2 q) :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      summable_fV2.hasSum).sigma (fun n ↦ hasSum_fintype _)
  have hC := baileyPair_chain (s := 0) (d := 2) two_pos (pairP2 (t := -X) (by ring))
  have hL := bailey_lemma (s := 0) (d := 2) two_pos hC
  rw [sum_alphaP2_negX.tsum_eq] at hL
  have e : (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fV2 c) = fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (0 * n + 2 * n ^ 2) *
      ∑ k ∈ range (n + 1), X ^ (0 * k + 2 * k ^ 2) * betaP2 (-X) k * Ring.inverse (fp (-1) 2 2 (n - k)) := by
    funext n
    rw [Finset.sum_coe_sort (antidiagonal n) fV2, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    simp only [fV2]
    rw [show k + (n - k) = n by omega, pow_add]
    ring_nf
  rw [e] at h3
  have hv := h3.unique hL
  have hW := hasSum_v2T
  rw [h1.unique h2, hv] at hW
  convert hW using 1
  ring_nf

/-! ### Assembly -/

/-- **(C₃,T₁), `B = (-1,1,0)`**, in `ip`-form, for `q f`:
`(q;q)_∞ · q f = q (q(-q;q²)³_∞ Θ₂(q⁴) + 2(-q²;q²)³_∞ Θ₄(-q))`. -/
theorem c3t1_B2_ip :
    ip (-1) 1 1 * ∑' x, f0D x =
      X * (X * ip 1 1 2 ^ 3 * (ip (-1) 8 36 * ip (-1) 28 36 * ip (-1) 36 36) +
        2 * ip 1 2 2 ^ 3 * (∑' n, t4a n + ∑' n, t4b n)) := by
  rw [f0D_durfee, U2_product.tsum_eq, V2_product.tsum_eq, psiS_product]
  have hphi : phiS = ip 1 1 2 * ip 1 1 2 * ip (-1) 2 2 := gauss_phi.symm
  rw [hphi]
  have hu : ip (-1) 2 2 * Ring.inverse (ip (-1) 2 2) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_ip _ (by norm_num) (by norm_num))
  linear_combination (X ^ 2 * ip 1 1 2 ^ 3 * (ip (-1) 8 36 * ip (-1) 28 36 * ip (-1) 36 36) +
    2 * X * ip 1 2 2 ^ 3 * (∑' n, t4a n + ∑' n, t4b n)) * hu

/-- The `(C₃,T₁)`, `B = (-1,1,0)` summand, indexed by `(n₁, n₂, n₃)`. -/
noncomputable def nD (n : ℕ × ℕ × ℕ) : ℤ⟦X⟧ :=
  (X : ℤ⟦X⟧) ^ ((n.1 : ℤ) ^ 2 + (n.2.1 : ℤ) ^ 2 + 2 * (n.2.2 : ℤ) ^ 2 - n.1 * n.2.1 -
      2 * n.2.1 * n.2.2 - n.1 + n.2.1).toNat *
    Ring.inverse ((∏ i ∈ range n.1, (1 - X ^ (i + 1))) * (∏ i ∈ range n.2.1, (1 - X ^ (i + 1))) *
      (∏ i ∈ range n.2.2, (1 - X ^ (2 * (i + 1)))))

lemma f0D_eq (n1 n2 n3 : ℕ) : f0D (n3, n1, n2) = X * nD (n1, n2, n3) := by
  simp only [f0D, pFD, nD, Xz]
  rw [fp_neg_one_eq 1, fp_neg_one_eq 1, fp_neg_one_eq 2]
  simp only [one_mul]
  have h0 := two_pFD_exp n3 n1 n2
  have hE : 0 ≤ (n1 : ℤ) ^ 2 + (n2 : ℤ) ^ 2 + 2 * (n3 : ℤ) ^ 2 - n1 * n2 - 2 * n2 * n3 - n1 + n2 := by
    have s1 := sq_nonneg ((n1 : ℤ) - n2 - 1)
    have s2 := sq_nonneg ((n2 : ℤ) - 2 * n3)
    rcases Nat.eq_zero_or_pos n1 with h1 | h1
    · subst h1
      have : (1 : ℤ) ≤ ((0 : ℕ) - (n2 : ℤ) - 1) ^ 2 := by push_cast; nlinarith
      nlinarith
    · have : (1 : ℤ) ≤ (n1 : ℤ) ^ 2 := by
        have : (1 : ℤ) ≤ n1 := by exact_mod_cast h1
        nlinarith
      nlinarith
  have hq : (n1 : ℤ) ^ 2 - n1 * n2 + (n2 : ℤ) ^ 2 - 2 * n3 * n2 + 2 * (n3 : ℤ) ^ 2 - n1 + n2 + 1 =
      ((n1 : ℤ) ^ 2 + (n2 : ℤ) ^ 2 + 2 * (n3 : ℤ) ^ 2 - n1 * n2 - 2 * n2 * n3 - n1 + n2) + 1 := by ring
  have ex : ((n1 : ℤ) ^ 2 - n1 * n2 + (n2 : ℤ) ^ 2 - 2 * n3 * n2 + 2 * (n3 : ℤ) ^ 2 - n1 + n2 + 1).toNat =
      1 + ((n1 : ℤ) ^ 2 + (n2 : ℤ) ^ 2 + 2 * (n3 : ℤ) ^ 2 - n1 * n2 - 2 * n2 * n3 - n1 + n2).toNat := by
    rw [hq]; omega
  rw [ex, pow_add, pow_one, Ring.mul_inverse_rev ((∏ i ∈ range n1, (1 - (X : ℤ⟦X⟧) ^ (i + 1))) *
      ∏ i ∈ range n2, (1 - (X : ℤ⟦X⟧) ^ (i + 1)))]
  ring

lemma summable_nD : Summable nD := by
  let e : ℕ × ℕ × ℕ ≃ ℕ × ℕ × ℕ :=
    { toFun := fun n ↦ (n.2.2, n.1, n.2.1), invFun := fun x ↦ (x.2.1, x.2.2, x.1),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have h : Summable (fun n ↦ X ^ 1 * nD n) := by
    rw [← e.symm.summable_iff]
    refine (congrArg Summable ?_).mp summable_f0D
    funext x; obtain ⟨n3, n1, n2⟩ := x
    show f0D (n3, n1, n2) = X ^ 1 * nD (n1, n2, n3)
    rw [pow_one]; exact f0D_eq n1 n2 n3
  rw [summable_iff_summable_coeff] at h ⊢
  intro d
  have := h (d + 1)
  refine (congrArg Summable ?_).mp this
  funext n
  rw [show d + 1 = 1 + d by ring, coeff_X_pow_mul']
  simp

lemma t4a_explicit (n : ℕ) :
    t4a n = (-1) ^ ((n ^ 2 + n) / 2) * (X : ℤ⟦X⟧) ^ ((9 * n ^ 2 - n) / 2) := by
  unfold t4a
  have h := two_tri_add n
  rw [tri_succ, show tri n + n = (n ^ 2 + n) / 2 by omega,
    show 4 * n ^ 2 + tri n = (9 * n ^ 2 - n) / 2 by omega]

lemma t4b_explicit (r : ℕ) :
    t4b r = (-1) ^ (((r + 1) ^ 2 - (r + 1)) / 2) * (X : ℤ⟦X⟧) ^ ((9 * (r + 1) ^ 2 + (r + 1)) / 2) := by
  unfold t4b
  have h := two_tri_add (r + 1)
  rw [show tri (r + 1) = ((r + 1) ^ 2 - (r + 1)) / 2 by omega,
    show 4 * (r + 1) ^ 2 + ((r + 1) ^ 2 - (r + 1)) / 2 + (r + 1) = (9 * (r + 1) ^ 2 + (r + 1)) / 2 by omega]

/-- **(C₃,T₁), `B = (-1,1,0)`** (preprint Theorem `thm:C3T1`, `a = 2`), fully explicit. With `q = X`:
`(q;q)_∞ ∑_{n∈ℕ³} q^{n₁²+n₂²+2n₃²-n₁n₂-2n₂n₃-n₁+n₂}/((q;q)_{n₁}(q;q)_{n₂}(q²;q²)_{n₃})
  = q(-q;q²)³_∞ (q⁸;q³⁶)_∞(q²⁸;q³⁶)_∞(q³⁶;q³⁶)_∞ + 2(-q²;q²)³_∞ Θ₄(-q)`,
`Θ₄(-q) = ∑_{n∈ℤ}(-1)^{n(n+1)/2}q^{(9n²-n)/2}`, written as the `n ≥ 0` and `n = -(r+1)` halves. -/
theorem c3t1_B2 :
    (∏' i, (1 - (X : ℤ⟦X⟧) ^ (i + 1))) * ∑' n : ℕ × ℕ × ℕ,
        (X : ℤ⟦X⟧) ^ ((n.1 : ℤ) ^ 2 + (n.2.1 : ℤ) ^ 2 + 2 * (n.2.2 : ℤ) ^ 2 - n.1 * n.2.1 -
          2 * n.2.1 * n.2.2 - n.1 + n.2.1).toNat *
        Ring.inverse ((∏ i ∈ range n.1, (1 - X ^ (i + 1))) *
          (∏ i ∈ range n.2.1, (1 - X ^ (i + 1))) * (∏ i ∈ range n.2.2, (1 - X ^ (2 * (i + 1)))))
      = X * (∏' i, (1 + (X : ℤ⟦X⟧) ^ (1 + 2 * i))) ^ 3 * ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (8 + 36 * i))) *
          (∏' i, (1 - (X : ℤ⟦X⟧) ^ (28 + 36 * i))) * (∏' i, (1 - (X : ℤ⟦X⟧) ^ (36 + 36 * i)))) +
        2 * (∏' i, (1 + (X : ℤ⟦X⟧) ^ (2 + 2 * i))) ^ 3 *
          ((∑' n : ℕ, (-1) ^ ((n ^ 2 + n) / 2) * (X : ℤ⟦X⟧) ^ ((9 * n ^ 2 - n) / 2)) +
            ∑' r : ℕ, (-1) ^ (((r + 1) ^ 2 - (r + 1)) / 2) * (X : ℤ⟦X⟧) ^ ((9 * (r + 1) ^ 2 + (r + 1)) / 2)) := by
  simp only [← ip_one_eq_tprod', ← ip_neg_one_eq_tprod', ← ip_neg_one_one_one, ← t4a_explicit,
    ← t4b_explicit]
  change ip (-1) 1 1 * ∑' n, nD n = _
  have hS : ∑' x, f0D x = X * ∑' n, nD n := by
    let e : ℕ × ℕ × ℕ ≃ ℕ × ℕ × ℕ :=
      { toFun := fun n ↦ (n.2.2, n.1, n.2.1), invFun := fun x ↦ (x.2.1, x.2.2, x.1),
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← e.tsum_eq f0D, ← summable_nD.tsum_mul_left]
    congr 1; funext n; obtain ⟨n1, n2, n3⟩ := n; exact f0D_eq n1 n2 n3
  have h := c3t1_B2_ip
  rw [hS] at h
  apply mul_left_cancel₀ (X_ne_zero : (X : ℤ⟦X⟧) ≠ 0)
  linear_combination h

end QSeries
end Ramanujan
