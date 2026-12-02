import F0C3

/-!
# (C3,T1), `B = (1,-1,2)`, end to end (G8 Theorems 1–2, `a = 1`)

With `q = X` and
`f(q) = ∑_{n∈ℕ³} q^{n₁²+n₂²+2n₃²-n₁n₂-2n₂n₃+n₁-n₂+2n₃}/((q;q)_{n₁}(q;q)_{n₂}(q²;q²)_{n₃})`:

`(q;q)_∞ f(q) = q²(-q;q²)³_∞ (q⁴,q³²,q³⁶;q³⁶)_∞ + 2(-q²;q²)³_∞ Θ₂(-q)`,
`Θ₂(-q) = ∑_{n∈ℤ} (-1)^{n(n-1)/2} q^{(9n²+5n)/2}` (`c3t1_a1`).

`U'' = q · U_{(1,-1,2)}` uses the pair (P1″) = Lemma B applied to (P1′) = Lemma A applied to (P1)
(`baileyPair_B (baileyPair_shift pairP1)`, relative to `x²`), followed by the twisted chain step;
`V'' = q · V_{(1,-1,2)}` uses (P2′) = Lemma B applied to (P2) at `t = -q` (relative to `x`).
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

lemma u3T_eq (l j : ℕ) : u3T (l, j) = X ^ (2 * j + l + 2) * vT (l, j) := by unfold u3T vT; ring
lemma v3T_eq (l j : ℕ) : v3T (l, j) = X ^ (2 * j + l + 1) * uT (l, j) := by unfold v3T uT; ring

/-! ### The pair (P1″) and its theta sum -/

lemma alphaP1s_ev (K : ℕ) :
    alphaP1s (2 * K) = Ring.inverse (1 - X ^ 2) * ((-1) ^ K * X ^ (2 * (2 * K) + 4 * tri K)) := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK; simp [alphaP1s, cSh, alphaP1, alphaP2, wt, tri]
  unfold alphaP1s
  rw [alphaP1_even, alphaP1_odd]
  simp only [cSh, if_neg (show 2 * K ≠ 0 by omega), alphaP2, wt, if_neg (show K ≠ 0 by omega)]
  rw [← pow_mul, ← pow_mul]
  have e4 : (X : ℤ⟦X⟧) ^ (4 * K) = X ^ (2 * (2 * K)) := by ring
  rw [e4, pow_add]
  have hw : IsUnit (1 + X ^ (2 * (2 * K)) : ℤ⟦X⟧) := isUnit_one_add_X_pow' (by omega)
  have hwi : (1 + X ^ (2 * (2 * K)) : ℤ⟦X⟧) * Ring.inverse (1 + X ^ (2 * (2 * K))) = 1 :=
    Ring.mul_inverse_cancel _ hw
  linear_combination (Ring.inverse (1 - X ^ 2) * (-1) ^ K * X ^ (2 * (2 * K)) * X ^ (4 * tri K)) * hwi

lemma alphaP1s_od (k : ℕ) :
    alphaP1s (2 * k + 1) = Ring.inverse (1 - X ^ 2) * ((-1) ^ (k + 1) * X ^ (4 * tri (k + 1))) := by
  unfold alphaP1s
  rw [alphaP1_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, alphaP1_even]
  simp only [alphaP2, wt, if_neg (Nat.succ_ne_zero k)]
  rw [← pow_mul, ← pow_mul]
  have e4 : (X : ℤ⟦X⟧) ^ (4 * (k + 1)) = X ^ (2 * (2 * (k + 1))) := by ring
  rw [e4]
  have hw : IsUnit (1 + X ^ (2 * (2 * (k + 1))) : ℤ⟦X⟧) := isUnit_one_add_X_pow' (by omega)
  have hwi : (1 + X ^ (2 * (2 * (k + 1))) : ℤ⟦X⟧) * Ring.inverse (1 + X ^ (2 * (2 * (k + 1)))) = 1 :=
    Ring.mul_inverse_cancel _ hw
  linear_combination (Ring.inverse (1 - X ^ 2) * (-1) ^ (k + 1) * X ^ (4 * tri (k + 1))) * hwi

/-- Partial sums of `α′` (P1′): `∑_{r ≤ 2m} = (-1)^m x^{m²+m}/(1-x)`. -/
lemma sum_alphaP1s_even (m : ℕ) :
    ∑ j ∈ range (2 * m + 1), alphaP1s j =
      Ring.inverse (1 - X ^ 2) * ((-1) ^ m * X ^ (2 * (2 * m) + 4 * tri m)) := by
  induction m with
  | zero => simp [alphaP1s, cSh, alphaP1, alphaP2, wt, tri]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      alphaP1s_od, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, alphaP1s_ev, tri_succ]
    ring

/-- Partial sums of `α′` (P1′): `∑_{r ≤ 2m+1} = 0`. -/
lemma sum_alphaP1s_odd (m : ℕ) : ∑ j ∈ range (2 * m + 1 + 1), alphaP1s j = 0 := by
  rw [sum_range_succ, sum_alphaP1s_even, alphaP1s_od, tri_succ]
  ring

/-- `γ` of (P1″) = Lemma B applied to (P1′) (twisted pair relative to `x² = X⁴`). -/
noncomputable def gamU (r : ℕ) : ℤ⟦X⟧ :=
  (1 - X ^ (2 + 2 + 2 * 2 * r)) * Ring.inverse (1 - X ^ (2 + 2)) * ∑ j ∈ range (r + 1), alphaP1s j

/-- `∑_n x^{2n²+4n} α″_n = Θ₁(q⁴)/((1-x)(1-x²))`, `Θ₁(q⁴) = (q⁴,q³²,q³⁶;q³⁶)_∞`. -/
theorem sum_gamU_theta :
    HasSum (fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ ((2 + 2) * n + 2 * n ^ 2) *
        (X ^ ((2 + 2) * n + 2 * 2 * tri n) * gamU n))
      (Ring.inverse (1 - X ^ 2) * Ring.inverse (1 - X ^ (2 + 2)) *
        (ip (-1) 32 36 * ip (-1) 4 36 * ip (-1) 36 36)) := by
  have hJ := jacobiTripleProduct (-1) (by ring) 32 4 (by norm_num)
  rw [show (32 + 4 : ℕ) = 36 by norm_num] at hJ
  rw [hJ]
  set F : ℕ → ℤ⟦X⟧ := fun n ↦ (-1) ^ n * X ^ (32 * n + 36 * tri n) with hF
  set G : ℕ → ℤ⟦X⟧ := fun m ↦ (-1) ^ (m + 1) * X ^ (4 * (m + 1) + 36 * tri (m + 1)) with hG
  have hsF : Summable F := summable_sign_pow (fun n ↦ 32 * n + 36 * tri n) (fun n ↦ by omega)
  have hsG : Summable G := by
    have := summable_sign_pow (fun m ↦ 4 * (m + 1) + 36 * tri (m + 1)) (fun n ↦ by omega)
    convert this.mul_left (-1) using 1; funext m; simp only [hG]; ring
  set f : ℕ → ℤ⟦X⟧ := fun n ↦ (X : ℤ⟦X⟧) ^ ((2 + 2) * n + 2 * n ^ 2) *
      (X ^ ((2 + 2) * n + 2 * 2 * tri n) * gamU n) with hf
  have he : HasSum (fun k ↦ f (2 * k)) (Ring.inverse (1 - X ^ 2) * Ring.inverse (1 - X ^ (2 + 2)) *
      (∑' n, F n + ∑' n, G n)) := by
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp ((hsF.hasSum.add hsG.hasSum).mul_left
      (Ring.inverse (1 - X ^ 2) * Ring.inverse (1 - X ^ (2 + 2))))
    funext k
    simp only [hf, hF, hG, gamU, sum_alphaP1s_even]
    have h1 := two_tri_add k
    have h2 := two_tri_add (2 * k)
    have p1 : (X : ℤ⟦X⟧) ^ ((2 + 2) * (2 * k) + 2 * (2 * k) ^ 2) *
        X ^ ((2 + 2) * (2 * k) + 2 * 2 * tri (2 * k)) * X ^ (2 * (2 * k) + 4 * tri k) =
          X ^ (32 * k + 36 * tri k) := by
      rw [← pow_add, ← pow_add]; congr 1; nlinarith
    have p2 : (X : ℤ⟦X⟧) ^ (32 * k + 36 * tri k) * X ^ (2 + 2 + 2 * 2 * (2 * k)) =
        X ^ (4 * (k + 1) + 36 * tri (k + 1)) := by
      rw [← pow_add, tri_succ]; congr 1; ring
    rw [← p2, ← p1]
    ring
  have ho : HasSum (fun k ↦ f (2 * k + 1)) 0 := by
    convert hasSum_zero using 1
    funext k
    simp only [hf, gamU, sum_alphaP1s_odd, mul_zero]
  have := HasSum.even_add_odd he ho
  rw [add_zero] at this
  exact this

/-! ### `U''` -/

noncomputable def tU3 (q : ℕ × ℕ × ℕ) : ℤ⟦X⟧ := X ^ (2 * (q.1 + q.2.2) + (q.1 + q.2.1) + 2) * tV q

/-- The chain form of `U''` (pair (P1″), relative to `x²`). -/
noncomputable def fU3 (q : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (4 * (q.1 + q.2) + 2 * (q.1 + q.2) ^ 2 + (4 * q.1 + 2 * 2 * tri q.1)) *
    ((1 - X ^ (2 + 2 * q.1)) * betaP1 (q.1 + 1)) * Ring.inverse (fp (-1) 2 2 q.2)

lemma summable_tU3 : Summable tU3 := by
  apply summable_of_exp_bound (fun q ↦ 2 * (q.1 + q.2.2) + (q.1 + q.2.1) + 2 +
      (2 * (q.1 + q.2.2) ^ 2 + 2 * (q.1 + q.2.2) + 1 + (q.1 + q.2.1) ^ 2 + (q.1 + q.2.1) +
        (3 * q.1 + 4 * tri q.1)))
    (fun q ↦ Ring.inverse (1 - X) * Ring.inverse (fp (-1) 2 2 q.1 * fp (-1) 3 2 q.1 *
      fp (-1) 2 2 (q.1 + q.2.1 - q.1) * fp (-1) 2 2 (q.1 + q.2.2 - q.1)))
  · intro q; unfold tU3 tV cvV; rw [pow_add, pow_add]; ring
  · intro m
    apply (range (m + 1) ×ˢ range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    refine ⟨by omega, by omega, by omega⟩

lemma summable_fU3 : Summable fU3 := by
  apply summable_of_exp_bound (fun q ↦ 4 * (q.1 + q.2) + 2 * (q.1 + q.2) ^ 2 + (4 * q.1 + 2 * 2 * tri q.1))
    (fun q ↦ (1 - X ^ (2 + 2 * q.1)) * betaP1 (q.1 + 1) * Ring.inverse (fp (-1) 2 2 q.2))
  · intro q; unfold fU3; ring
  · intro m
    apply (range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    refine ⟨by omega, by omega⟩

lemma hasSum_u3T : HasSum u3T (∑' q, tU3 q) := by
  have h1 := (eW.symm.hasSum_iff).mpr summable_tU3.hasSum
  have h2 := h1.sigma (fun p ↦ hasSum_fintype _)
  convert h2 using 1
  funext p
  obtain ⟨l, j⟩ := p
  show u3T (l, j) = ∑ b : ↥(range (min l j + 1)), tU3 ((b : ℕ), l - b, j - b)
  rw [Finset.sum_coe_sort (range (min l j + 1)) (fun i ↦ tU3 (i, l - i, j - i))]
  rw [u3T_eq, vT_eq, qcv_V, mul_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  unfold tU3 tV
  simp only
  rw [show i + (l - i) = l by omega, show i + (j - i) = j by omega]

lemma tU3_fiber (i : ℕ) :
    HasSum (fun ab : ℕ × ℕ ↦ tU3 (i, ab)) (X ^ 3 * ip 1 1 2 * ∑' b, fU3 (i, b)) := by
  set u : ℕ → ℤ⟦X⟧ := fun a ↦ X ^ ((2 * i + 3) * a + 2 * tri a) * Ring.inverse (fp (-1) 2 2 a)
    with hu
  have hU : HasSum u (ip 1 (2 * i + 3) 2) := euler (2 * i + 3) (b := 2) two_pos
  have hV : HasSum (fun b ↦ fU3 (i, b)) (∑' b, fU3 (i, b)) := (summable_fU3.prod_factor i).hasSum
  have hUV : Summable fun ab : ℕ × ℕ ↦ u ab.1 * fU3 (i, ab.2) := by
    apply summable_of_exp_bound (fun ab ↦ (2 * i + 3) * ab.1 + 2 * tri ab.1 +
        (4 * (i + ab.2) + 2 * (i + ab.2) ^ 2 + (4 * i + 2 * 2 * tri i)))
      (fun ab ↦ Ring.inverse (fp (-1) 2 2 ab.1) *
        ((1 - X ^ (2 + 2 * i)) * betaP1 (i + 1) * Ring.inverse (fp (-1) 2 2 ab.2)))
    · intro ab; simp only [hu, fU3]; rw [pow_add]; ring
    · intro m
      apply (range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
      intro ab hab
      simp only [Set.mem_setOf_eq] at hab
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      refine ⟨by nlinarith, by nlinarith⟩
  have hip : ip 1 1 2 = fp 1 1 2 (i + 1) * ip 1 (2 * i + 3) 2 := by
    rw [ip_eq_fp_mul 1 1 two_pos (i + 1), show 1 + 2 * (i + 1) = 2 * i + 3 by ring]
  convert (hU.mul hV hUV).mul_left (X ^ 3 * fp 1 1 2 (i + 1)) using 1
  · funext ab
    obtain ⟨a, b⟩ := ab
    simp only [tU3, tV, cvV, hu, fU3, betaP1]
    rw [show i + a - i = a by omega, show i + b - i = b by omega, fp_succ (-1) 2 2 i, fp24_split,
      fp12_succ]
    have ee : 2 * (i + b) + (i + a) + 2 +
        (2 * (i + b) ^ 2 + 2 * (i + b) + 1 + (i + a) ^ 2 + (i + a)) + (3 * i + 4 * tri i) =
        3 + ((2 * i + 3) * a + 2 * tri a) + (4 * (i + b) + 2 * (i + b) ^ 2 + (4 * i + 2 * 2 * tri i)) +
          2 * tri (i + 1) := by
      have := two_mul_tri_add a; have := two_mul_tri_add i; rw [tri_succ]; simp only [sq] at *
      nlinarith
    have e : (X : ℤ⟦X⟧) ^ (2 * (i + b) + (i + a) + 2) *
        X ^ (2 * (i + b) ^ 2 + 2 * (i + b) + 1 + (i + a) ^ 2 + (i + a)) * X ^ (3 * i + 4 * tri i) =
        X ^ 3 * X ^ ((2 * i + 3) * a + 2 * tri a) *
          X ^ (4 * (i + b) + 2 * (i + b) ^ 2 + (4 * i + 2 * 2 * tri i)) * X ^ (2 * tri (i + 1)) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ee]
    have hw : IsUnit (1 + -1 * X ^ (2 + 2 * i) : ℤ⟦X⟧) := isUnit_one_add_X_pow (-1) (by omega)
    have hwi : (1 + -1 * X ^ (2 + 2 * i) : ℤ⟦X⟧) * Ring.inverse (1 + -1 * X ^ (2 + 2 * i)) = 1 :=
      Ring.mul_inverse_cancel _ hw
    have hf : IsUnit (fp 1 1 2 (i + 1)) := isUnit_fp _ one_pos _ _
    have hfi : fp 1 1 2 (i + 1) * Ring.inverse (fp 1 1 2 (i + 1)) = 1 := Ring.mul_inverse_cancel _ hf
    simp only [Ring.mul_inverse_rev]
    set I := Ring.inverse (fp (-1) 2 2 b) * Ring.inverse (fp (-1) 2 2 a) * Ring.inverse (fp (-1) 3 2 i) *
      Ring.inverse (1 - X) * Ring.inverse (fp (-1) 2 2 i) with hI
    set XR := (X : ℤ⟦X⟧) ^ 3 * X ^ ((2 * i + 3) * a + 2 * tri a) *
      X ^ (4 * (i + b) + 2 * (i + b) ^ 2 + (4 * i + 2 * 2 * tri i)) * X ^ (2 * tri (i + 1)) with hXR
    linear_combination I * e - (I * XR) * hwi -
      (I * XR * (1 + -1 * X ^ (2 + 2 * i)) * Ring.inverse (1 + -1 * X ^ (2 + 2 * i))) * hfi
  · rw [hip]; ring

/-- **`U''` as a product**: `U'' = q³(-q;q²)_∞ Θ₁(q⁴)/(q²;q²)_∞`. -/
theorem U3_product :
    HasSum u3T (X ^ 3 * ip 1 1 2 * ((ip (-1) 32 36 * ip (-1) 4 36 * ip (-1) 36 36) *
      Ring.inverse (ip (-1) 2 2))) := by
  have h1 : HasSum (fun i ↦ X ^ 3 * ip 1 1 2 * ∑' b, fU3 (i, b)) (∑' q, tU3 q) := by
    have hsum : Summable (fun q : ℕ × (ℕ × ℕ) ↦ tU3 q) := summable_tU3
    exact hsum.hasSum.prod_fiberwise tU3_fiber
  have h2 : HasSum (fun i ↦ X ^ 3 * ip 1 1 2 * ∑' b, fU3 (i, b)) (X ^ 3 * ip 1 1 2 * ∑' q, fU3 q) :=
    (summable_fU3.hasSum.prod_fiberwise (fun i ↦ (summable_fU3.prod_factor i).hasSum)).mul_left _
  have h3 : HasSum (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fU3 c) (∑' q, fU3 q) :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      summable_fU3.hasSum).sigma (fun n ↦ hasSum_fintype _)
  have hB : IsBaileyPairTw (2 + 2) 2 gamU (fun n ↦ (1 - X ^ (2 + 2 * n)) * betaP1 (n + 1)) :=
    baileyPair_B two_pos (baileyPair_shift two_pos pairP1)
  have hC := baileyPairTw_chain (s := 2 + 2) (d := 2) two_pos hB
  have hL := bailey_lemma (s := 2 + 2) (d := 2) two_pos hC
  have e : (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fU3 c) = fun n : ℕ ↦
      (X : ℤ⟦X⟧) ^ ((2 + 2) * n + 2 * n ^ 2) *
      ∑ k ∈ range (n + 1), X ^ ((2 + 2) * k + 2 * 2 * tri k) * ((1 - X ^ (2 + 2 * k)) * betaP1 (k + 1)) *
        Ring.inverse (fp (-1) 2 2 (n - k)) := by
    funext n
    rw [Finset.sum_coe_sort (antidiagonal n) fU3, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    simp only [fU3]
    rw [show k + (n - k) = n by omega, pow_add]
    ring
  rw [e] at h3
  have hv : ∑' q, fU3 q = Ring.inverse (ip (-1) (2 + 2 + 2) 2) *
      (Ring.inverse (1 - X ^ 2) * Ring.inverse (1 - X ^ (2 + 2)) *
        (ip (-1) 32 36 * ip (-1) 4 36 * ip (-1) 36 36)) := by
    rw [h3.unique hL]; congr 1; exact sum_gamU_theta.tsum_eq
  have hW := hasSum_u3T
  rw [h1.unique h2, hv] at hW
  convert hW using 1
  have hip : ip (-1) 2 2 = (1 - X ^ 2) * (1 - X ^ (2 + 2)) * ip (-1) (2 + 2 + 2) 2 := by
    rw [ip_eq_mul (-1) 2 two_pos, ip_eq_mul (-1) (2 + 2) two_pos]; ring
  rw [hip, Ring.mul_inverse_rev, Ring.mul_inverse_rev]
  ring

/-! ### `V''` -/

noncomputable def tV3 (q : ℕ × ℕ × ℕ) : ℤ⟦X⟧ := X ^ (2 * (q.1 + q.2.2) + (q.1 + q.2.1) + 1) * tU q

/-- The chain form of `V''` (pair (P2′) at `t = -q`, relative to `x`). -/
noncomputable def fV3 (q : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * (q.1 + q.2) + 2 * (q.1 + q.2) ^ 2 + (2 * q.1 + 2 * 2 * tri q.1)) * betaP2 (-X) q.1 *
    Ring.inverse (fp (-1) 2 2 q.2)

lemma summable_tV3 : Summable tV3 := by
  apply summable_of_exp_bound (fun q ↦ 2 * (q.1 + q.2.2) + (q.1 + q.2.1) + 1 +
      (2 * (q.1 + q.2.2) ^ 2 + (q.1 + q.2.1) ^ 2 + (q.1 + 4 * tri q.1)))
    (fun q ↦ Ring.inverse (fp (-1) 2 2 q.1 * fp (-1) 1 2 q.1 *
      fp (-1) 2 2 (q.1 + q.2.1 - q.1) * fp (-1) 2 2 (q.1 + q.2.2 - q.1)))
  · intro q; unfold tV3 tU cvU; rw [pow_add, pow_add]; ring
  · intro m
    apply (range (m + 1) ×ˢ range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    refine ⟨by omega, by omega, by omega⟩

lemma summable_fV3 : Summable fV3 := by
  apply summable_of_exp_bound (fun q ↦ 2 * (q.1 + q.2) + 2 * (q.1 + q.2) ^ 2 + (2 * q.1 + 2 * 2 * tri q.1))
    (fun q ↦ betaP2 (-X) q.1 * Ring.inverse (fp (-1) 2 2 q.2))
  · intro q; unfold fV3; ring
  · intro m
    apply (range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    refine ⟨by omega, by omega⟩

lemma hasSum_v3T : HasSum v3T (∑' q, tV3 q) := by
  have h1 := (eW.symm.hasSum_iff).mpr summable_tV3.hasSum
  have h2 := h1.sigma (fun p ↦ hasSum_fintype _)
  convert h2 using 1
  funext p
  obtain ⟨l, j⟩ := p
  show v3T (l, j) = ∑ b : ↥(range (min l j + 1)), tV3 ((b : ℕ), l - b, j - b)
  rw [Finset.sum_coe_sort (range (min l j + 1)) (fun i ↦ tV3 (i, l - i, j - i))]
  rw [v3T_eq, uT_eq, qcv_U, mul_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  unfold tV3 tU
  simp only
  rw [show i + (l - i) = l by omega, show i + (j - i) = j by omega]

lemma tV3_fiber (i : ℕ) :
    HasSum (fun ab : ℕ × ℕ ↦ tV3 (i, ab)) (X * ip 1 2 2 * ∑' b, fV3 (i, b)) := by
  set u : ℕ → ℤ⟦X⟧ := fun a ↦ X ^ ((2 * i + 2) * a + 2 * tri a) * Ring.inverse (fp (-1) 2 2 a)
    with hu
  have hU : HasSum u (ip 1 (2 * i + 2) 2) := euler (2 * i + 2) (b := 2) two_pos
  have hV : HasSum (fun b ↦ fV3 (i, b)) (∑' b, fV3 (i, b)) := (summable_fV3.prod_factor i).hasSum
  have hUV : Summable fun ab : ℕ × ℕ ↦ u ab.1 * fV3 (i, ab.2) := by
    apply summable_of_exp_bound (fun ab ↦ (2 * i + 2) * ab.1 + 2 * tri ab.1 +
        (2 * (i + ab.2) + 2 * (i + ab.2) ^ 2 + (2 * i + 2 * 2 * tri i)))
      (fun ab ↦ Ring.inverse (fp (-1) 2 2 ab.1) * (betaP2 (-X) i * Ring.inverse (fp (-1) 2 2 ab.2)))
    · intro ab; simp only [hu, fV3]; rw [pow_add]; ring
    · intro m
      apply (range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
      intro ab hab
      simp only [Set.mem_setOf_eq] at hab
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      refine ⟨by nlinarith, by omega⟩
  have hip : ip 1 2 2 = fp 1 2 2 i * ip 1 (2 * i + 2) 2 := by
    rw [ip_eq_fp_mul 1 2 two_pos i, show 2 + 2 * i = 2 * i + 2 by ring]
  convert (hU.mul hV hUV).mul_left (X * fp 1 2 2 i) using 1
  · funext ab
    obtain ⟨a, b⟩ := ab
    simp only [tV3, tU, cvU, hu, fV3, betaP2_negX]
    rw [show i + a - i = a by omega, show i + b - i = b by omega, fp44_split]
    have ee : 2 * (i + b) + (i + a) + 1 + (2 * (i + b) ^ 2 + (i + a) ^ 2) + (i + 4 * tri i) =
        1 + ((2 * i + 2) * a + 2 * tri a) + (2 * (i + b) + 2 * (i + b) ^ 2 + (2 * i + 2 * 2 * tri i)) +
          i ^ 2 := by
      have := two_mul_tri_add a; have := two_mul_tri_add i; rw [sq, sq, sq] at *; nlinarith
    have e : (X : ℤ⟦X⟧) ^ (2 * (i + b) + (i + a) + 1) * X ^ (2 * (i + b) ^ 2 + (i + a) ^ 2) *
        X ^ (i + 4 * tri i) = X * X ^ ((2 * i + 2) * a + 2 * tri a) *
          X ^ (2 * (i + b) + 2 * (i + b) ^ 2 + (2 * i + 2 * 2 * tri i)) * X ^ (i ^ 2) := by
      rw [← pow_add, ← pow_add, ee]; ring
    have hf : IsUnit (fp 1 2 2 i) := isUnit_fp _ two_pos _ _
    have hfi : fp 1 2 2 i * Ring.inverse (fp 1 2 2 i) = 1 := Ring.mul_inverse_cancel _ hf
    simp only [Ring.mul_inverse_rev]
    set I := Ring.inverse (fp (-1) 2 2 b) * Ring.inverse (fp (-1) 2 2 a) * Ring.inverse (fp (-1) 1 2 i) *
      Ring.inverse (fp (-1) 2 2 i) with hI
    linear_combination I * e - (I * X * X ^ ((2 * i + 2) * a + 2 * tri a) *
      X ^ (2 * (i + b) + 2 * (i + b) ^ 2 + (2 * i + 2 * 2 * tri i)) * X ^ (i ^ 2)) * hfi
  · rw [hip]; ring

/-- `Θ₂(-q)`, part 1: `(-1)^{n(n-1)/2} q^{(9n²+5n)/2}`, `n ≥ 0`. -/
noncomputable def t2a (n : ℕ) : ℤ⟦X⟧ := (-1) ^ tri n * X ^ (7 * n + 9 * tri n)

/-- `Θ₂(-q)`, part 2: the terms `n = -(r+1)`: `(-1)^{(r+1)(r+2)/2} q^{(9(r+1)²-5(r+1))/2}`. -/
noncomputable def t2b (r : ℕ) : ℤ⟦X⟧ := (-1) ^ tri (r + 1 + 1) * X ^ (2 * (r + 1) + 9 * tri (r + 1))

lemma summable_t2a : Summable t2a := by
  apply summable_of_dvd; intro N
  filter_upwards [eventually_ge_atTop N] with n hn
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

lemma summable_t2b : Summable t2b := by
  apply summable_of_dvd; intro N
  filter_upwards [eventually_ge_atTop N] with n hn
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

/-- `γ` of (P2′) = Lemma B applied to (P2) at `t = -q` (twisted pair relative to `x = X²`). -/
noncomputable def gamV (r : ℕ) : ℤ⟦X⟧ :=
  (1 - X ^ (0 + 2 + 2 * 2 * r)) * Ring.inverse (1 - X ^ (0 + 2)) * ∑ j ∈ range (r + 1), alphaP2 (-X) j

/-- `∑_n x^{2n²+2n} α′_n = Θ₂(-q)/(1-x)`. -/
theorem sum_gamV_theta :
    HasSum (fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ ((0 + 2) * n + 2 * n ^ 2) *
        (X ^ ((0 + 2) * n + 2 * 2 * tri n) * gamV n))
      (Ring.inverse (1 - X ^ (0 + 2)) * (∑' n, t2a n + ∑' n, t2b n)) := by
  refine (congrArg (fun f ↦ HasSum f _) ?_).mp
    ((summable_t2a.hasSum.add summable_t2b.hasSum).mul_left (Ring.inverse (1 - X ^ (0 + 2))))
  funext n
  simp only [gamV, sum_alphaP2, t2a, t2b]
  have h2 := two_tri_add n
  have p1 : (X : ℤ⟦X⟧) ^ ((0 + 2) * n + 2 * n ^ 2) * X ^ ((0 + 2) * n + 2 * 2 * tri n) *
      X ^ tri (n + 1) = X ^ (7 * n + 9 * tri n) := by
    rw [← pow_add, ← pow_add, tri_succ]; congr 1; nlinarith
  have p2 : (X : ℤ⟦X⟧) ^ (7 * n + 9 * tri n) * X ^ (0 + 2 + 2 * 2 * n) =
      X ^ (2 * (n + 1) + 9 * tri (n + 1)) := by
    rw [← pow_add, tri_succ]; congr 1; ring
  have s1 : ((-1 : ℤ⟦X⟧)) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have s2 : ((-1 : ℤ⟦X⟧)) ^ tri (n + 1 + 1) = (-1) ^ tri n * (-1) ^ n * (-1) ^ n * (-1) := by
    rw [tri_succ, tri_succ, pow_add, pow_add, pow_succ]; ring
  have s3 : ((-1 : ℤ⟦X⟧)) ^ tri (n + 1) = (-1) ^ tri n * (-1) ^ n := by rw [tri_succ, pow_add]
  rw [neg_pow X (tri (n + 1)), s2, s3, ← p2, ← p1]
  linear_combination (-(Ring.inverse (1 - X ^ (0 + 2)) * (-1) ^ tri n *
    (X ^ ((0 + 2) * n + 2 * n ^ 2) * X ^ ((0 + 2) * n + 2 * 2 * tri n) * X ^ tri (n + 1)))) * s1

/-- **`V''` as a product**: `V'' = q(-q²;q²)_∞ Θ₂(-q)/(q²;q²)_∞`. -/
theorem V3_product :
    HasSum v3T (X * ip 1 2 2 * ((∑' n, t2a n + ∑' n, t2b n) * Ring.inverse (ip (-1) 2 2))) := by
  have h1 : HasSum (fun i ↦ X * ip 1 2 2 * ∑' b, fV3 (i, b)) (∑' q, tV3 q) := by
    have hsum : Summable (fun q : ℕ × (ℕ × ℕ) ↦ tV3 q) := summable_tV3
    exact hsum.hasSum.prod_fiberwise tV3_fiber
  have h2 : HasSum (fun i ↦ X * ip 1 2 2 * ∑' b, fV3 (i, b)) (X * ip 1 2 2 * ∑' q, fV3 q) :=
    (summable_fV3.hasSum.prod_fiberwise (fun i ↦ (summable_fV3.prod_factor i).hasSum)).mul_left _
  have h3 : HasSum (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fV3 c) (∑' q, fV3 q) :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      summable_fV3.hasSum).sigma (fun n ↦ hasSum_fintype _)
  have hB : IsBaileyPairTw (0 + 2) 2 gamV (betaP2 (-X)) :=
    baileyPair_B two_pos (pairP2 (t := -X) (by ring))
  have hC := baileyPairTw_chain (s := 0 + 2) (d := 2) two_pos hB
  have hL := bailey_lemma (s := 0 + 2) (d := 2) two_pos hC
  have e : (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fV3 c) = fun n : ℕ ↦
      (X : ℤ⟦X⟧) ^ ((0 + 2) * n + 2 * n ^ 2) *
      ∑ k ∈ range (n + 1), X ^ ((0 + 2) * k + 2 * 2 * tri k) * betaP2 (-X) k *
        Ring.inverse (fp (-1) 2 2 (n - k)) := by
    funext n
    rw [Finset.sum_coe_sort (antidiagonal n) fV3, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    simp only [fV3]
    rw [show k + (n - k) = n by omega, pow_add]
    ring
  rw [e] at h3
  have hv : ∑' q, fV3 q = Ring.inverse (ip (-1) (0 + 2 + 2) 2) *
      (Ring.inverse (1 - X ^ (0 + 2)) * (∑' n, t2a n + ∑' n, t2b n)) := by
    rw [h3.unique hL]; congr 1; exact sum_gamV_theta.tsum_eq
  have hW := hasSum_v3T
  rw [h1.unique h2, hv] at hW
  convert hW using 1
  have hip : ip (-1) 2 2 = (1 - X ^ (0 + 2)) * ip (-1) (0 + 2 + 2) 2 := by
    rw [ip_eq_mul (-1) 2 two_pos]; simp only [zero_add]; ring
  rw [hip, Ring.mul_inverse_rev]
  ring

/-! ### Assembly -/

/-- **(C₃,T₁), `B = (1,-1,2)`**, in `ip`-form, for `q f`:
`(q;q)_∞ · q f = q (q²(-q;q²)³_∞ Θ₁(q⁴) + 2(-q²;q²)³_∞ Θ₂(-q))`. -/
theorem c3t1_a1_ip :
    ip (-1) 1 1 * ∑' x, f0E x =
      X * (X ^ 2 * ip 1 1 2 ^ 3 * (ip (-1) 32 36 * ip (-1) 4 36 * ip (-1) 36 36) +
        2 * ip 1 2 2 ^ 3 * (∑' n, t2a n + ∑' n, t2b n)) := by
  rw [f0E_durfee, U3_product.tsum_eq, V3_product.tsum_eq, psiS_product]
  have hphi : phiS = ip 1 1 2 * ip 1 1 2 * ip (-1) 2 2 := gauss_phi.symm
  rw [hphi]
  have hu : ip (-1) 2 2 * Ring.inverse (ip (-1) 2 2) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_ip _ (by norm_num) (by norm_num))
  linear_combination (X ^ 3 * ip 1 1 2 ^ 3 * (ip (-1) 32 36 * ip (-1) 4 36 * ip (-1) 36 36) +
    2 * X * ip 1 2 2 ^ 3 * (∑' n, t2a n + ∑' n, t2b n)) * hu

/-- The `(C₃,T₁)`, `B = (1,-1,2)` summand, indexed by `(n₁, n₂, n₃)`. -/
noncomputable def nE (n : ℕ × ℕ × ℕ) : ℤ⟦X⟧ :=
  (X : ℤ⟦X⟧) ^ ((n.1 : ℤ) ^ 2 + (n.2.1 : ℤ) ^ 2 + 2 * (n.2.2 : ℤ) ^ 2 - n.1 * n.2.1 -
      2 * n.2.1 * n.2.2 + n.1 - n.2.1 + 2 * n.2.2).toNat *
    Ring.inverse ((∏ i ∈ range n.1, (1 - X ^ (i + 1))) * (∏ i ∈ range n.2.1, (1 - X ^ (i + 1))) *
      (∏ i ∈ range n.2.2, (1 - X ^ (2 * (i + 1)))))

lemma zle_sqE (z : ℤ) : z ≤ z ^ 2 := by
  rcases le_or_gt z 0 with h | h <;> nlinarith

lemma f0E_eq (n1 n2 n3 : ℕ) : f0E (n3, n1, n2) = X * nE (n1, n2, n3) := by
  simp only [f0E, pFE, nE, Xz]
  rw [fp_neg_one_eq 1, fp_neg_one_eq 1, fp_neg_one_eq 2]
  simp only [one_mul]
  have h0 := two_pFE_exp n3 n1 n2
  have hE : 0 ≤ (n1 : ℤ) ^ 2 + (n2 : ℤ) ^ 2 + 2 * (n3 : ℤ) ^ 2 - n1 * n2 - 2 * n2 * n3 + n1 - n2 +
      2 * n3 := by
    have hx := zle_sqE ((n1 : ℤ) - n2 + 1)
    have hy := zle_sqE ((n2 : ℤ) - 2 * n3)
    have h1 := sq_nonneg (n1 : ℤ)
    have h2 : (0 : ℤ) ≤ n1 := by positivity
    have h3 : (0 : ℤ) ≤ n3 := by positivity
    nlinarith
  have hq : (n1 : ℤ) ^ 2 - n1 * n2 + (n2 : ℤ) ^ 2 - 2 * n3 * n2 + 2 * (n3 : ℤ) ^ 2 + n1 - n2 +
      2 * n3 + 1 =
      ((n1 : ℤ) ^ 2 + (n2 : ℤ) ^ 2 + 2 * (n3 : ℤ) ^ 2 - n1 * n2 - 2 * n2 * n3 + n1 - n2 + 2 * n3) + 1 := by
    ring
  have ex : ((n1 : ℤ) ^ 2 - n1 * n2 + (n2 : ℤ) ^ 2 - 2 * n3 * n2 + 2 * (n3 : ℤ) ^ 2 + n1 - n2 +
      2 * n3 + 1).toNat =
      1 + ((n1 : ℤ) ^ 2 + (n2 : ℤ) ^ 2 + 2 * (n3 : ℤ) ^ 2 - n1 * n2 - 2 * n2 * n3 + n1 - n2 +
        2 * n3).toNat := by
    rw [hq]; omega
  rw [ex, pow_add, pow_one, Ring.mul_inverse_rev ((∏ i ∈ range n1, (1 - (X : ℤ⟦X⟧) ^ (i + 1))) *
      ∏ i ∈ range n2, (1 - (X : ℤ⟦X⟧) ^ (i + 1)))]
  ring

lemma summable_nE : Summable nE := by
  let e : ℕ × ℕ × ℕ ≃ ℕ × ℕ × ℕ :=
    { toFun := fun n ↦ (n.2.2, n.1, n.2.1), invFun := fun x ↦ (x.2.1, x.2.2, x.1),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have h : Summable (fun n ↦ X ^ 1 * nE n) := by
    rw [← e.symm.summable_iff]
    refine (congrArg Summable ?_).mp summable_f0E
    funext x; obtain ⟨n3, n1, n2⟩ := x
    show f0E (n3, n1, n2) = X ^ 1 * nE (n1, n2, n3)
    rw [pow_one]; exact f0E_eq n1 n2 n3
  rw [summable_iff_summable_coeff] at h ⊢
  intro d
  have := h (d + 1)
  refine (congrArg Summable ?_).mp this
  funext n
  rw [show d + 1 = 1 + d by ring, coeff_X_pow_mul']
  simp

lemma t2a_explicit (n : ℕ) :
    t2a n = (-1) ^ ((n ^ 2 - n) / 2) * (X : ℤ⟦X⟧) ^ ((9 * n ^ 2 + 5 * n) / 2) := by
  unfold t2a
  have h := two_tri_add n
  rw [show 7 * n + 9 * tri n = (9 * n ^ 2 + 5 * n) / 2 by omega,
    show tri n = (n ^ 2 - n) / 2 by omega]

lemma t2b_explicit (r : ℕ) :
    t2b r = (-1) ^ (((r + 1) ^ 2 + (r + 1)) / 2) *
      (X : ℤ⟦X⟧) ^ ((9 * (r + 1) ^ 2 - 5 * (r + 1)) / 2) := by
  unfold t2b
  have h := two_tri_add (r + 1)
  have h' := tri_succ (r + 1)
  rw [show 2 * (r + 1) + 9 * tri (r + 1) = (9 * (r + 1) ^ 2 - 5 * (r + 1)) / 2 by omega,
    show tri (r + 1 + 1) = ((r + 1) ^ 2 + (r + 1)) / 2 by omega]

/-- **(C₃,T₁), `B = (1,-1,2)`** (G8 Theorems 1–2, `a = 1`), fully explicit. With `q = X`:
`(q;q)_∞ ∑_{n∈ℕ³} q^{n₁²+n₂²+2n₃²-n₁n₂-2n₂n₃+n₁-n₂+2n₃}/((q;q)_{n₁}(q;q)_{n₂}(q²;q²)_{n₃})
  = q²(-q;q²)³_∞ (q⁴;q³⁶)_∞(q³²;q³⁶)_∞(q³⁶;q³⁶)_∞ + 2(-q²;q²)³_∞ Θ₂(-q)`,
`Θ₂(-q) = ∑_{n∈ℤ}(-1)^{n(n-1)/2}q^{(9n²+5n)/2}`, written as the `n ≥ 0` and `n = -(r+1)` halves. -/
theorem c3t1_a1 :
    (∏' i, (1 - (X : ℤ⟦X⟧) ^ (i + 1))) * ∑' n : ℕ × ℕ × ℕ,
        (X : ℤ⟦X⟧) ^ ((n.1 : ℤ) ^ 2 + (n.2.1 : ℤ) ^ 2 + 2 * (n.2.2 : ℤ) ^ 2 - n.1 * n.2.1 -
          2 * n.2.1 * n.2.2 + n.1 - n.2.1 + 2 * n.2.2).toNat *
        Ring.inverse ((∏ i ∈ range n.1, (1 - X ^ (i + 1))) *
          (∏ i ∈ range n.2.1, (1 - X ^ (i + 1))) * (∏ i ∈ range n.2.2, (1 - X ^ (2 * (i + 1)))))
      = X ^ 2 * (∏' i, (1 + (X : ℤ⟦X⟧) ^ (1 + 2 * i))) ^ 3 *
          ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (4 + 36 * i))) *
            (∏' i, (1 - (X : ℤ⟦X⟧) ^ (32 + 36 * i))) * (∏' i, (1 - (X : ℤ⟦X⟧) ^ (36 + 36 * i)))) +
        2 * (∏' i, (1 + (X : ℤ⟦X⟧) ^ (2 + 2 * i))) ^ 3 *
          ((∑' n : ℕ, (-1) ^ ((n ^ 2 - n) / 2) * (X : ℤ⟦X⟧) ^ ((9 * n ^ 2 + 5 * n) / 2)) +
            ∑' r : ℕ, (-1) ^ (((r + 1) ^ 2 + (r + 1)) / 2) *
              (X : ℤ⟦X⟧) ^ ((9 * (r + 1) ^ 2 - 5 * (r + 1)) / 2)) := by
  simp only [← ip_one_eq_tprod', ← ip_neg_one_eq_tprod', ← ip_neg_one_one_one, ← t2a_explicit,
    ← t2b_explicit]
  change ip (-1) 1 1 * ∑' n, nE n = _
  have hS : ∑' x, f0E x = X * ∑' n, nE n := by
    let e : ℕ × ℕ × ℕ ≃ ℕ × ℕ × ℕ :=
      { toFun := fun n ↦ (n.2.2, n.1, n.2.1), invFun := fun x ↦ (x.2.1, x.2.2, x.1),
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← e.tsum_eq f0E, ← summable_nE.tsum_mul_left]
    congr 1; funext n; obtain ⟨n1, n2, n3⟩ := n; exact f0E_eq n1 n2 n3
  have h := c3t1_a1_ip
  rw [hS] at h
  apply mul_left_cancel₀ (X_ne_zero : (X : ℤ⟦X⟧) ≠ 0)
  linear_combination h

end QSeries
end Ramanujan
