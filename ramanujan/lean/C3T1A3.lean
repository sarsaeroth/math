import F0C4

/-!
# (C3,T1), `B = (0,-1,2)`, two-term form, end to end (G8 Theorem 2, `a = 3`)

With `q = X` and
`f(q) = ∑_{n∈ℕ³} q^{n₁²+n₂²+2n₃²-n₁n₂-2n₂n₃-n₂+2n₃}/((q;q)_{n₁}(q;q)_{n₂}(q²;q²)_{n₃})`:

`(q;q)_∞ f(q) = (-q;q²)³_∞ (q¹²,q²⁴,q³⁶;q³⁶)_∞ + 2(-q²;q²)³_∞ Θ₃(-q)`,
`Θ₃(-q) = ∑_{n∈ℤ} (-1)^{n(n-1)/2} q^{(9n²-3n)/2}` (`c3t1_a3`).

* `U* = q U`: q-Chu–Vandermonde (`a = q`) after the shift `j + 1 = J` (the term `J = 0` vanishes), Euler,
  and the pair `αᶜ` = Lemma A applied to the chained (P1) (G3 Step 2.6, without Jackson); Θ₃(q⁴) by the
  triple product.
* `V* = q V`: the shift `l + 1 = L`, q-Chu–Vandermonde (`a = q`), Euler on a difference of two Euler sums,
  and the pair (P2″) = Lemma C applied to (P2′) = Lemma B applied to (P2) at `t = -q` (G8 §2.3), in
  twisted form, followed by the twisted chain step.
The Γ₀(12) single-product collapse (G3 Step 4) is not formalized.
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

lemma le_tri_add_one (n : ℕ) : n ≤ tri n + 1 := by
  cases n with
  | zero => simp
  | succ n => rw [tri_succ]; omega

/-! ### `U*` -/

/-- `U*` in the variables `(l, J)`, `J = j + 1`; it vanishes at `J = 0`. -/
noncomputable def u4T (p : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (4 * tri p.2 + p.1 ^ 2 + 1) * (1 - X ^ (2 * p.2)) *
    (fp (-1) 1 2 (p.1 + p.2) *
      Ring.inverse (fp (-1) 1 2 p.1 * fp (-1) 1 2 p.2 * fp (-1) 2 2 p.1 * fp (-1) 2 2 p.2))

lemma u4T_zero (l : ℕ) : u4T (l, 0) = 0 := by simp [u4T]

lemma u4T_succ (l j : ℕ) : u4T (l, j + 1) = u4D (l, j) := by
  unfold u4T u4D
  simp only
  rw [fp11_even, fp11_odd, fp_succ (-1) 2 2 j, show l + (j + 1) = j + l + 1 by ring]
  have ex : 4 * tri (j + 1) + l ^ 2 + 1 = 2 * j ^ 2 + 2 * j + l ^ 2 + 1 := by
    rw [tri_succ]; have := two_tri_add j; nlinarith
  rw [ex]
  have hw : IsUnit (1 + -1 * X ^ (2 + 2 * j) : ℤ⟦X⟧) := isUnit_one_add_X_pow (-1) (by omega)
  have hwi : (1 + -1 * X ^ (2 + 2 * j) : ℤ⟦X⟧) * Ring.inverse (1 + -1 * X ^ (2 + 2 * j)) = 1 :=
    Ring.mul_inverse_cancel _ hw
  simp only [Ring.mul_inverse_rev]
  linear_combination (X ^ (2 * j ^ 2 + 2 * j + l ^ 2 + 1) * fp (-1) 1 2 (j + l + 1) *
    Ring.inverse (fp (-1) 2 2 j) * Ring.inverse (fp (-1) 2 2 l) * Ring.inverse (fp (-1) 1 2 (j + 1)) *
    Ring.inverse (fp (-1) 1 2 l)) * hwi

noncomputable def tU4 (q : ℕ × ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (4 * tri (q.1 + q.2.2) + (q.1 + q.2.1) ^ 2 + 1) * (1 - X ^ (2 * (q.1 + q.2.2))) *
    cvU (q.1 + q.2.1) (q.1 + q.2.2) q.1

/-- The chain form of `U*` before the shift `n = N + 1`, indexed by `(k, b)`, `n = k + b`. -/
noncomputable def fU4 (q : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (4 * tri (q.1 + q.2) + 2 * q.1 ^ 2) * (1 - X ^ (2 * (q.1 + q.2))) * betaP1 q.1 *
    Ring.inverse (fp (-1) 2 2 q.2)

lemma summable_tU4 : Summable tU4 := by
  apply summable_of_exp_bound (fun q ↦ 4 * tri (q.1 + q.2.2) + (q.1 + q.2.1) ^ 2 + 1 +
      (q.1 + 4 * tri q.1))
    (fun q ↦ (1 - X ^ (2 * (q.1 + q.2.2))) * Ring.inverse (fp (-1) 2 2 q.1 * fp (-1) 1 2 q.1 *
      fp (-1) 2 2 (q.1 + q.2.1 - q.1) * fp (-1) 2 2 (q.1 + q.2.2 - q.1)))
  · intro q; unfold tU4 cvU; rw [pow_add]; ring
  · intro m
    apply (range (m + 2) ×ˢ range (m + 2) ×ˢ range (m + 2)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    have h1 := Nat.le_self_pow (n := 2) (by norm_num) (q.1 + q.2.1)
    have h2 := le_tri_add_one (q.1 + q.2.2)
    refine ⟨by omega, by omega, by omega⟩

lemma summable_fU4 : Summable fU4 := by
  apply summable_of_exp_bound (fun q ↦ 4 * tri (q.1 + q.2) + 2 * q.1 ^ 2)
    (fun q ↦ (1 - X ^ (2 * (q.1 + q.2))) * betaP1 q.1 * Ring.inverse (fp (-1) 2 2 q.2))
  · intro q; unfold fU4; ring
  · intro m
    apply (range (m + 2) ×ˢ range (m + 2)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    have h2 := le_tri_add_one (q.1 + q.2)
    refine ⟨by omega, by omega⟩

lemma hasSum_u4T : HasSum u4T (∑' q, tU4 q) := by
  have h1 := (eW.symm.hasSum_iff).mpr summable_tU4.hasSum
  have h2 := h1.sigma (fun p ↦ hasSum_fintype _)
  convert h2 using 1
  funext p
  obtain ⟨l, j⟩ := p
  show u4T (l, j) = ∑ b : ↥(range (min l j + 1)), tU4 ((b : ℕ), l - b, j - b)
  rw [Finset.sum_coe_sort (range (min l j + 1)) (fun i ↦ tU4 (i, l - i, j - i))]
  unfold u4T
  simp only
  rw [qcv_U, mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  unfold tU4
  simp only
  rw [show i + (l - i) = l by omega, show i + (j - i) = j by omega]

lemma hasSum_u4D : HasSum u4D (∑' q, tU4 q) := by
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.2 + 1)) := by
    intro a b h; simp only [Prod.mk.injEq] at h; ext <;> omega
  have hout : ∀ x ∉ Set.range (fun p : ℕ × ℕ ↦ (p.1, p.2 + 1)), u4T x = 0 := by
    intro x hx
    obtain ⟨l, J⟩ := x
    rcases J with _ | j
    · exact u4T_zero l
    · exact absurd ⟨(l, j), rfl⟩ hx
  have := (hinj.hasSum_iff hout).mpr hasSum_u4T
  refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
  funext p; obtain ⟨l, j⟩ := p; exact u4T_succ l j

lemma tU4_fiber (i : ℕ) :
    HasSum (fun ab : ℕ × ℕ ↦ tU4 (i, ab)) (X * ip 1 1 2 * ∑' b, fU4 (i, b)) := by
  set u : ℕ → ℤ⟦X⟧ := fun a ↦ X ^ ((2 * i + 1) * a + 2 * tri a) * Ring.inverse (fp (-1) 2 2 a)
    with hu
  have hU : HasSum u (ip 1 (2 * i + 1) 2) := euler (2 * i + 1) (b := 2) two_pos
  have hV : HasSum (fun b ↦ fU4 (i, b)) (∑' b, fU4 (i, b)) := (summable_fU4.prod_factor i).hasSum
  have hUV : Summable fun ab : ℕ × ℕ ↦ u ab.1 * fU4 (i, ab.2) := by
    apply summable_of_exp_bound (fun ab ↦ (2 * i + 1) * ab.1 + 2 * tri ab.1 +
        (4 * tri (i + ab.2) + 2 * i ^ 2))
      (fun ab ↦ Ring.inverse (fp (-1) 2 2 ab.1) *
        ((1 - X ^ (2 * (i + ab.2))) * betaP1 i * Ring.inverse (fp (-1) 2 2 ab.2)))
    · intro ab; simp only [hu, fU4]; rw [pow_add]; ring
    · intro m
      apply (range (m + 2) ×ˢ range (m + 2)).finite_toSet.subset
      intro ab hab
      simp only [Set.mem_setOf_eq] at hab
      have h2 := le_tri_add_one (i + ab.2)
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      refine ⟨by nlinarith, by omega⟩
  have hip : ip 1 1 2 = fp 1 1 2 i * ip 1 (2 * i + 1) 2 := by
    rw [ip_eq_fp_mul 1 1 two_pos i, show 1 + 2 * i = 2 * i + 1 by ring]
  convert (hU.mul hV hUV).mul_left (X * fp 1 1 2 i) using 1
  · funext ab
    obtain ⟨a, b⟩ := ab
    simp only [tU4, cvU, hu, fU4, betaP1]
    rw [show i + a - i = a by omega, show i + b - i = b by omega, fp24_split]
    have e : (X : ℤ⟦X⟧) ^ (4 * tri (i + b) + (i + a) ^ 2 + 1) * X ^ (i + 4 * tri i) =
        X * X ^ ((2 * i + 1) * a + 2 * tri a) * X ^ (4 * tri (i + b) + 2 * i ^ 2) * X ^ (2 * tri i) := by
      simp only [← pow_add, ← pow_succ']
      congr 1
      have := two_tri_add a; have := two_tri_add i
      nlinarith
    have hf : IsUnit (fp 1 1 2 i) := isUnit_fp _ one_pos _ _
    have hfi : fp 1 1 2 i * Ring.inverse (fp 1 1 2 i) = 1 := Ring.mul_inverse_cancel _ hf
    simp only [Ring.mul_inverse_rev]
    set I := Ring.inverse (fp (-1) 2 2 b) * Ring.inverse (fp (-1) 2 2 a) *
      Ring.inverse (fp (-1) 1 2 i) * Ring.inverse (fp (-1) 2 2 i) with hI
    set XR := (X : ℤ⟦X⟧) * X ^ ((2 * i + 1) * a + 2 * tri a) * X ^ (4 * tri (i + b) + 2 * i ^ 2) *
      X ^ (2 * tri i) with hXR
    linear_combination ((1 - X ^ (2 * (i + b))) * I) * e -
      ((1 - X ^ (2 * (i + b))) * I * XR) * hfi
  · rw [hip]; ring

/-- `αᶜ` = Lemma A applied to the chained (P1). -/
noncomputable def alphaC (r : ℕ) : ℤ⟦X⟧ :=
  Ring.inverse (1 - X ^ 2) * (cSh 2 r * (X ^ (0 * r + 2 * r ^ 2) * alphaP1 r) +
    Ring.inverse (1 + X ^ (2 * (r + 1))) * (X ^ (0 * (r + 1) + 2 * (r + 1) ^ 2) * alphaP1 (r + 1)))

lemma alphaC_even_term (K : ℕ) (hK : 0 < K) :
    (X : ℤ⟦X⟧) ^ (2 * (2 * K) + 2 * (2 * K) ^ 2) * alphaC (2 * K) =
      Ring.inverse (1 - X ^ 2) * ((-1) ^ K * X ^ (24 * K + 36 * tri K)) := by
  unfold alphaC
  rw [alphaP1_even, alphaP1_odd]
  simp only [cSh, if_neg (show 2 * K ≠ 0 by omega), alphaP2, wt, if_neg (show K ≠ 0 by omega)]
  rw [← pow_mul, ← pow_mul]
  have e4 : (X : ℤ⟦X⟧) ^ (4 * K) = X ^ (2 * (2 * K)) := by ring
  rw [e4]
  have hw : IsUnit (1 + X ^ (2 * (2 * K)) : ℤ⟦X⟧) := isUnit_one_add_X_pow' (by omega)
  have hwi : (1 + X ^ (2 * (2 * K)) : ℤ⟦X⟧) * Ring.inverse (1 + X ^ (2 * (2 * K))) = 1 :=
    Ring.mul_inverse_cancel _ hw
  have e : (X : ℤ⟦X⟧) ^ (2 * (2 * K) + 2 * (2 * K) ^ 2) * X ^ (2 * (2 * K)) *
      X ^ (0 * (2 * K) + 2 * (2 * K) ^ 2) * X ^ (4 * tri K) = X ^ (24 * K + 36 * tri K) := by
    simp only [← pow_add]
    congr 1
    have := two_tri_add K
    nlinarith
  linear_combination (Ring.inverse (1 - X ^ 2) * (-1) ^ K * (X ^ (2 * (2 * K) + 2 * (2 * K) ^ 2) *
    X ^ (2 * (2 * K)) * X ^ (0 * (2 * K) + 2 * (2 * K) ^ 2) * X ^ (4 * tri K))) * hwi +
    (Ring.inverse (1 - X ^ 2) * (-1) ^ K) * e

lemma alphaC_odd_term (k : ℕ) :
    (X : ℤ⟦X⟧) ^ (2 * (2 * k + 1) + 2 * (2 * k + 1) ^ 2) * alphaC (2 * k + 1) =
      Ring.inverse (1 - X ^ 2) * ((-1) ^ (k + 1) * X ^ (12 * (k + 1) + 36 * tri (k + 1))) := by
  unfold alphaC
  rw [alphaP1_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, alphaP1_even]
  simp only [alphaP2, wt, if_neg (Nat.succ_ne_zero k)]
  rw [← pow_mul, ← pow_mul]
  have e4 : (X : ℤ⟦X⟧) ^ (4 * (k + 1)) = X ^ (2 * (2 * (k + 1))) := by ring
  rw [e4]
  have hw : IsUnit (1 + X ^ (2 * (2 * (k + 1))) : ℤ⟦X⟧) := isUnit_one_add_X_pow' (by omega)
  have hwi : (1 + X ^ (2 * (2 * (k + 1))) : ℤ⟦X⟧) * Ring.inverse (1 + X ^ (2 * (2 * (k + 1)))) = 1 :=
    Ring.mul_inverse_cancel _ hw
  have e : (X : ℤ⟦X⟧) ^ (2 * (2 * k + 1) + 2 * (2 * k + 1) ^ 2) *
      X ^ (0 * (2 * (k + 1)) + 2 * (2 * (k + 1)) ^ 2) * X ^ (4 * tri (k + 1)) =
      X ^ (12 * (k + 1) + 36 * tri (k + 1)) := by
    simp only [← pow_add]
    congr 1
    have := two_tri_add (k + 1)
    nlinarith
  linear_combination (Ring.inverse (1 - X ^ 2) * (-1) ^ (k + 1) *
    (X ^ (2 * (2 * k + 1) + 2 * (2 * k + 1) ^ 2) * X ^ (0 * (2 * (k + 1)) + 2 * (2 * (k + 1)) ^ 2) *
      X ^ (4 * tri (k + 1)))) * hwi + (Ring.inverse (1 - X ^ 2) * (-1) ^ (k + 1)) * e

/-- `∑_n x^{n²+n} αᶜ_n = Θ₃(q⁴)/(1-x)`, `Θ₃(q⁴) = (q¹²,q²⁴,q³⁶;q³⁶)_∞`. -/
theorem sum_alphaC_theta :
    HasSum (fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (2 * n + 2 * n ^ 2) * alphaC n)
      (Ring.inverse (1 - X ^ 2) * (ip (-1) 12 36 * ip (-1) 24 36 * ip (-1) 36 36)) := by
  have hJ := jacobiTripleProduct (-1) (by ring) 12 24 (by norm_num)
  rw [show (12 + 24 : ℕ) = 36 by norm_num] at hJ
  rw [hJ]
  set F : ℕ → ℤ⟦X⟧ := fun n ↦ (-1) ^ n * X ^ (12 * n + 36 * tri n) with hF
  set G : ℕ → ℤ⟦X⟧ := fun m ↦ (-1) ^ (m + 1) * X ^ (24 * (m + 1) + 36 * tri (m + 1)) with hG
  have hsF : Summable F := summable_sign_pow (fun n ↦ 12 * n + 36 * tri n) (fun n ↦ by omega)
  have hsG : Summable G := by
    have := summable_sign_pow (fun m ↦ 24 * (m + 1) + 36 * tri (m + 1)) (fun n ↦ by omega)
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
  set f : ℕ → ℤ⟦X⟧ := fun n ↦ (X : ℤ⟦X⟧) ^ (2 * n + 2 * n ^ 2) * alphaC n with hf
  have he : HasSum (fun k ↦ f (2 * k)) (Ring.inverse (1 - X ^ 2) * (∑' n, G n + F 0)) := by
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp (hgs.mul_left (Ring.inverse (1 - X ^ 2)))
    funext k
    simp only [hf, hg]
    rcases k with _ | k
    · simp [hF, alphaC, cSh, alphaP1, alphaP2, wt, tri]
    · rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel, alphaC_even_term (k + 1) (by omega)]
  have ho : HasSum (fun k ↦ f (2 * k + 1)) (Ring.inverse (1 - X ^ 2) * (∑' n, F n - F 0)) := by
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp (hF1.mul_left (Ring.inverse (1 - X ^ 2)))
    funext k
    simp only [hf]
    rw [alphaC_odd_term k]
  have := HasSum.even_add_odd he ho
  convert this using 1
  ring

/-- **`U*` as a product**: `U* = q(-q;q²)_∞ Θ₃(q⁴)/(q²;q²)_∞` (G3 Step 2). -/
theorem U4_product :
    HasSum u4D (X * ip 1 1 2 * ((ip (-1) 12 36 * ip (-1) 24 36 * ip (-1) 36 36) *
      Ring.inverse (ip (-1) 2 2))) := by
  have h1 : HasSum (fun i ↦ X * ip 1 1 2 * ∑' b, fU4 (i, b)) (∑' q, tU4 q) := by
    have hsum : Summable (fun q : ℕ × (ℕ × ℕ) ↦ tU4 q) := summable_tU4
    exact hsum.hasSum.prod_fiberwise tU4_fiber
  have h2 : HasSum (fun i ↦ X * ip 1 1 2 * ∑' b, fU4 (i, b)) (X * ip 1 1 2 * ∑' q, fU4 q) :=
    (summable_fU4.hasSum.prod_fiberwise (fun i ↦ (summable_fU4.prod_factor i).hasSum)).mul_left _
  have h3 : HasSum (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fU4 c) (∑' q, fU4 q) :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      summable_fU4.hasSum).sigma (fun n ↦ hasSum_fintype _)
  have h0 : ∑ c : ↥(antidiagonal 0), fU4 c = 0 := by
    rw [Finset.sum_coe_sort (antidiagonal 0) fU4]; simp [fU4]
  have h4 : HasSum (fun N : ℕ ↦ ∑ c : ↥(antidiagonal (N + 1)), fU4 c) (∑' q, fU4 q) := by
    have := (hasSum_nat_add_iff' 1).mpr h3
    simp only [sum_range_one] at this
    rwa [h0, sub_zero] at this
  have hL := bailey_lemma (s := 2) (d := 2) two_pos
    (baileyPair_shift two_pos (baileyPair_chain (s := 0) (d := 2) two_pos pairP1))
  have e : (fun N : ℕ ↦ ∑ c : ↥(antidiagonal (N + 1)), fU4 c) = fun N : ℕ ↦
      (X : ℤ⟦X⟧) ^ (2 * N + 2 * N ^ 2) * ((1 - X ^ (2 + 2 * N)) *
        ∑ k ∈ range (N + 1 + 1), X ^ (0 * k + 2 * k ^ 2) * betaP1 k *
          Ring.inverse (fp (-1) 2 2 (N + 1 - k))) := by
    funext N
    rw [Finset.sum_coe_sort (antidiagonal (N + 1)) fU4,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum, mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    simp only [fU4]
    have h2 := two_tri_add N
    rw [show k + (N + 1 - k) = N + 1 by omega,
      show 4 * tri (N + 1) = 2 * N + 2 * N ^ 2 by rw [tri_succ]; omega]
    ring
  rw [e] at h4
  have hv : ∑' q, fU4 q = Ring.inverse (ip (-1) (2 + 2) 2) *
      (Ring.inverse (1 - X ^ 2) * (ip (-1) 12 36 * ip (-1) 24 36 * ip (-1) 36 36)) := by
    rw [h4.unique hL]; congr 1; exact sum_alphaC_theta.tsum_eq
  have hW := hasSum_u4D
  rw [h1.unique h2, hv] at hW
  convert hW using 1
  have hip2 : ip (-1) 2 2 = (1 - X ^ 2) * ip (-1) (2 + 2) 2 := by
    rw [ip_eq_mul (-1) 2 two_pos]; ring
  rw [hip2, Ring.mul_inverse_rev]
  ring

/-! ### `V*` -/

/-- `V*` in the variables `(L, j)`, `L = l + 1`; it vanishes at `L = 0`. -/
noncomputable def v4T (p : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * p.2 ^ 2 + 2 * tri p.1 + 1) * (1 - X ^ (2 * p.1)) *
    (fp (-1) 1 2 (p.1 + p.2) *
      Ring.inverse (fp (-1) 1 2 p.1 * fp (-1) 1 2 p.2 * fp (-1) 2 2 p.1 * fp (-1) 2 2 p.2))

lemma v4T_zero (j : ℕ) : v4T (0, j) = 0 := by simp [v4T]

lemma v4T_succ (l j : ℕ) : v4T (l + 1, j) = v4D (l, j) := by
  unfold v4T v4D
  simp only
  rw [fp11_odd, fp11_even, fp_succ (-1) 2 2 l, show l + 1 + j = j + l + 1 by ring]
  have ex : 2 * j ^ 2 + 2 * tri (l + 1) + 1 = 2 * j ^ 2 + l ^ 2 + l + 1 := by
    rw [tri_succ]; have := two_tri_add l; nlinarith
  rw [ex]
  have hw : IsUnit (1 + -1 * X ^ (2 + 2 * l) : ℤ⟦X⟧) := isUnit_one_add_X_pow (-1) (by omega)
  have hwi : (1 + -1 * X ^ (2 + 2 * l) : ℤ⟦X⟧) * Ring.inverse (1 + -1 * X ^ (2 + 2 * l)) = 1 :=
    Ring.mul_inverse_cancel _ hw
  simp only [Ring.mul_inverse_rev]
  linear_combination (X ^ (2 * j ^ 2 + l ^ 2 + l + 1) * fp (-1) 1 2 (j + l + 1) *
    Ring.inverse (fp (-1) 2 2 j) * Ring.inverse (fp (-1) 2 2 l) * Ring.inverse (fp (-1) 1 2 (l + 1)) *
    Ring.inverse (fp (-1) 1 2 j)) * hwi

noncomputable def tV4 (q : ℕ × ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * (q.1 + q.2.2) ^ 2 + 2 * tri (q.1 + q.2.1) + 1) * (1 - X ^ (2 * (q.1 + q.2.1))) *
    cvU (q.1 + q.2.1) (q.1 + q.2.2) q.1

/-- The chain form of `V*` (pair (P2″), twisted, relative to `1`). -/
noncomputable def fV4 (q : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * (q.1 + q.2) ^ 2 + 2 * 2 * tri q.1) * betaP2 (-X) q.1 * Ring.inverse (fp (-1) 2 2 q.2)

lemma summable_tV4 : Summable tV4 := by
  apply summable_of_exp_bound (fun q ↦ 2 * (q.1 + q.2.2) ^ 2 + 2 * tri (q.1 + q.2.1) + 1 +
      (q.1 + 4 * tri q.1))
    (fun q ↦ (1 - X ^ (2 * (q.1 + q.2.1))) * Ring.inverse (fp (-1) 2 2 q.1 * fp (-1) 1 2 q.1 *
      fp (-1) 2 2 (q.1 + q.2.1 - q.1) * fp (-1) 2 2 (q.1 + q.2.2 - q.1)))
  · intro q; unfold tV4 cvU; rw [pow_add]; ring
  · intro m
    apply (range (m + 2) ×ˢ range (m + 2) ×ˢ range (m + 2)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    have h1 := Nat.le_self_pow (n := 2) (by norm_num) (q.1 + q.2.2)
    have h2 := le_tri_add_one (q.1 + q.2.1)
    refine ⟨by omega, by omega, by omega⟩

lemma summable_fV4 : Summable fV4 := by
  apply summable_of_exp_bound (fun q ↦ 2 * (q.1 + q.2) ^ 2 + 2 * 2 * tri q.1)
    (fun q ↦ betaP2 (-X) q.1 * Ring.inverse (fp (-1) 2 2 q.2))
  · intro q; unfold fV4; ring
  · intro m
    apply (range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    have h2 := Nat.le_self_pow (n := 2) (by norm_num) (q.1 + q.2)
    refine ⟨by omega, by omega⟩

lemma hasSum_v4T : HasSum v4T (∑' q, tV4 q) := by
  have h1 := (eW.symm.hasSum_iff).mpr summable_tV4.hasSum
  have h2 := h1.sigma (fun p ↦ hasSum_fintype _)
  convert h2 using 1
  funext p
  obtain ⟨l, j⟩ := p
  show v4T (l, j) = ∑ b : ↥(range (min l j + 1)), tV4 ((b : ℕ), l - b, j - b)
  rw [Finset.sum_coe_sort (range (min l j + 1)) (fun i ↦ tV4 (i, l - i, j - i))]
  unfold v4T
  simp only
  rw [qcv_U, mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  unfold tV4
  simp only
  rw [show i + (l - i) = l by omega, show i + (j - i) = j by omega]

lemma hasSum_v4D : HasSum v4D (∑' q, tV4 q) := by
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) := by
    intro a b h; simp only [Prod.mk.injEq] at h; ext <;> omega
  have hout : ∀ x ∉ Set.range (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)), v4T x = 0 := by
    intro x hx
    obtain ⟨L, j⟩ := x
    rcases L with _ | l
    · exact v4T_zero j
    · exact absurd ⟨(l, j), rfl⟩ hx
  have := (hinj.hasSum_iff hout).mpr hasSum_v4T
  refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
  funext p; obtain ⟨l, j⟩ := p; exact v4T_succ l j

lemma tV4_fiber (i : ℕ) :
    HasSum (fun ab : ℕ × ℕ ↦ tV4 (i, ab)) (X * ip 1 2 2 * ∑' b, fV4 (i, b)) := by
  set u : ℕ → ℤ⟦X⟧ := fun a ↦ X ^ (2 * i * a + 2 * tri a) * (1 - X ^ (2 * i) * X ^ (2 * a)) *
    Ring.inverse (fp (-1) 2 2 a) with hu
  have hU : HasSum u (ip 1 (2 * i + 2) 2) := by
    have h1 := euler (2 * i) (b := 2) two_pos
    have h2 := (euler (2 * i + 2) (b := 2) two_pos).mul_left (X ^ (2 * i))
    have h := h1.sub h2
    have hv : ip 1 (2 * i) 2 - X ^ (2 * i) * ip 1 (2 * i + 2) 2 = ip 1 (2 * i + 2) 2 := by
      rw [ip_eq_mul 1 (2 * i) two_pos]; ring
    rw [hv] at h
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp h
    funext a; simp only [hu]; ring
  have hV : HasSum (fun b ↦ fV4 (i, b)) (∑' b, fV4 (i, b)) := (summable_fV4.prod_factor i).hasSum
  have hUV : Summable fun ab : ℕ × ℕ ↦ u ab.1 * fV4 (i, ab.2) := by
    apply summable_of_exp_bound (fun ab ↦ 2 * i * ab.1 + 2 * tri ab.1 +
        (2 * (i + ab.2) ^ 2 + 2 * 2 * tri i))
      (fun ab ↦ (1 - X ^ (2 * i) * X ^ (2 * ab.1)) * Ring.inverse (fp (-1) 2 2 ab.1) *
        (betaP2 (-X) i * Ring.inverse (fp (-1) 2 2 ab.2)))
    · intro ab; simp only [hu, fV4]; rw [pow_add]; ring
    · intro m
      apply (range (m + 2) ×ˢ range (m + 2)).finite_toSet.subset
      intro ab hab
      simp only [Set.mem_setOf_eq] at hab
      have h1 := le_tri_add_one ab.1
      have h2 := Nat.le_self_pow (n := 2) (by norm_num) (i + ab.2)
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      refine ⟨by omega, by omega⟩
  have hip : ip 1 2 2 = fp 1 2 2 i * ip 1 (2 * i + 2) 2 := by
    rw [ip_eq_fp_mul 1 2 two_pos i, show 2 + 2 * i = 2 * i + 2 by ring]
  convert (hU.mul hV hUV).mul_left (X * fp 1 2 2 i) using 1
  · funext ab
    obtain ⟨a, b⟩ := ab
    simp only [tV4, cvU, hu, fV4, betaP2_negX]
    rw [show i + a - i = a by omega, show i + b - i = b by omega, fp44_split]
    have e : (X : ℤ⟦X⟧) ^ (2 * (i + b) ^ 2 + 2 * tri (i + a) + 1) * X ^ (i + 4 * tri i) =
        X * X ^ (2 * i * a + 2 * tri a) * X ^ (2 * (i + b) ^ 2 + 2 * 2 * tri i) * X ^ (i ^ 2) := by
      simp only [← pow_add, ← pow_succ']
      congr 1
      have := two_tri_add a; have := two_tri_add i; have := two_tri_add (i + a)
      nlinarith
    have hf : IsUnit (fp 1 2 2 i) := isUnit_fp _ two_pos _ _
    have hfi : fp 1 2 2 i * Ring.inverse (fp 1 2 2 i) = 1 := Ring.mul_inverse_cancel _ hf
    simp only [Ring.mul_inverse_rev]
    set I := Ring.inverse (fp (-1) 2 2 b) * Ring.inverse (fp (-1) 2 2 a) *
      Ring.inverse (fp (-1) 1 2 i) * Ring.inverse (fp (-1) 2 2 i) with hI
    set XR := (X : ℤ⟦X⟧) * X ^ (2 * i * a + 2 * tri a) * X ^ (2 * (i + b) ^ 2 + 2 * 2 * tri i) *
      X ^ (i ^ 2) with hXR
    linear_combination ((1 - X ^ (2 * (i + a))) * I) * e -
      ((1 - X ^ (2 * (i + a))) * I * XR) * hfi
  · rw [hip]; ring

/-- `c̃` of Lemma C applied to (P2′) = Lemma B on (P2) at `t = -q`. -/
lemma cTil_gamV (r : ℕ) : cTil 2 gamV r = (-1) ^ r * (-X) ^ tri (r + 1) := by
  unfold cTil gamV
  rw [sum_alphaP2, show (0 + 2 : ℕ) = 2 from rfl]
  have u1 : (1 - X ^ 2 : ℤ⟦X⟧) * Ring.inverse (1 - X ^ 2) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_one_sub_X_pow (by norm_num))
  have u2 : (1 - X ^ (2 + 2 * 2 * r) : ℤ⟦X⟧) * Ring.inverse (1 - X ^ (2 + 2 * 2 * r)) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_one_sub_X_pow (by omega))
  linear_combination ((-1) ^ r * (-X) ^ tri (r + 1) * (1 - X ^ (2 + 2 * 2 * r)) *
    Ring.inverse (1 - X ^ (2 + 2 * 2 * r))) * u1 + ((-1) ^ r * (-X) ^ tri (r + 1)) * u2

/-- `Θ₃(-q)`, part 1: `(-1)^{n(n-1)/2} q^{(9n²-3n)/2}`, `n ≥ 0`. -/
noncomputable def t3a (n : ℕ) : ℤ⟦X⟧ := (-1) ^ tri n * X ^ (3 * n + 9 * tri n)

/-- `Θ₃(-q)`, part 2: the terms `n = -(r+1)`: `(-1)^{(r+1)(r+2)/2} q^{(9(r+1)²+3(r+1))/2}`. -/
noncomputable def t3b (r : ℕ) : ℤ⟦X⟧ := (-1) ^ tri (r + 1 + 1) * X ^ (6 * (r + 1) + 9 * tri (r + 1))

lemma summable_t3a : Summable t3a := by
  apply summable_of_dvd; intro N
  filter_upwards [eventually_ge_atTop N] with n hn
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

lemma summable_t3b : Summable t3b := by
  apply summable_of_dvd; intro N
  filter_upwards [eventually_ge_atTop N] with n hn
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

/-- `∑_n x^{2n²} α*_n = Θ₃(-q)` for the pair (P2″) (G8 Theorem 4(i), G3 Step 3.4). -/
theorem sum_deltaC_theta :
    HasSum (fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (0 * n + 2 * n ^ 2) *
        (X ^ (0 * n + 2 * 2 * tri n) * deltaC 2 gamV n))
      (∑' n, t3a n + ∑' n, t3b n) := by
  set g : ℕ → ℤ⟦X⟧ := fun n ↦ if n = 0 then 0 else t3b (n - 1) with hg
  have hgs : HasSum g (∑' m, t3b m) := by
    have e : (fun n ↦ g (n + 1)) = t3b := by
      funext n; simp only [hg]; rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    have h1 : HasSum (fun n ↦ g (n + 1)) (∑' m, t3b m) := by rw [e]; exact summable_t3b.hasSum
    have h0 : g 0 = 0 := by simp only [hg, ite_true]
    have := (hasSum_nat_add_iff 1).mp h1
    rwa [sum_range_one, h0, add_zero] at this
  convert summable_t3a.hasSum.add hgs using 1
  funext n
  rcases n with _ | n
  · simp [hg, deltaC, cTil_gamV, t3a, tri]
  · simp only [hg, deltaC, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel, cTil_gamV, t3a, t3b]
    have h2 := two_tri_add n
    rw [show 0 * (n + 1) + 2 * (n + 1) ^ 2 = 4 * tri n + 6 * n + 2 by nlinarith]
    simp only [tri_succ, neg_pow X, pow_add, pow_one]
    have s1 : ((-1 : ℤ⟦X⟧)) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    linear_combination ((-1) ^ tri n * X ^ (3 * (n + 1) + 9 * (tri n + n)) * (-1) ^ n) * s1

/-- **`V*` as a product**: `V* = q(-q²;q²)_∞ Θ₃(-q)/(q²;q²)_∞` (G3 Step 3 without Andrews' (Ba)). -/
theorem V4_product :
    HasSum v4D (X * ip 1 2 2 * ((∑' n, t3a n + ∑' n, t3b n) * Ring.inverse (ip (-1) 2 2))) := by
  have h1 : HasSum (fun i ↦ X * ip 1 2 2 * ∑' b, fV4 (i, b)) (∑' q, tV4 q) := by
    have hsum : Summable (fun q : ℕ × (ℕ × ℕ) ↦ tV4 q) := summable_tV4
    exact hsum.hasSum.prod_fiberwise tV4_fiber
  have h2 : HasSum (fun i ↦ X * ip 1 2 2 * ∑' b, fV4 (i, b)) (X * ip 1 2 2 * ∑' q, fV4 q) :=
    (summable_fV4.hasSum.prod_fiberwise (fun i ↦ (summable_fV4.prod_factor i).hasSum)).mul_left _
  have h3 : HasSum (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fV4 c) (∑' q, fV4 q) :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      summable_fV4.hasSum).sigma (fun n ↦ hasSum_fintype _)
  have hB : IsBaileyPairTw (0 + 2) 2 gamV (betaP2 (-X)) :=
    baileyPair_B two_pos (pairP2 (t := -X) (by ring))
  have hCv : IsBaileyPairTw 0 2 (deltaC 2 gamV) (betaP2 (-X)) := baileyPairTw_C (d := 2) two_pos hB
  have hC := baileyPairTw_chain (s := 0) (d := 2) two_pos hCv
  have hL := bailey_lemma (s := 0) (d := 2) two_pos hC
  have e : (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fV4 c) = fun n : ℕ ↦
      (X : ℤ⟦X⟧) ^ (0 * n + 2 * n ^ 2) *
      ∑ k ∈ range (n + 1), X ^ (0 * k + 2 * 2 * tri k) * betaP2 (-X) k *
        Ring.inverse (fp (-1) 2 2 (n - k)) := by
    funext n
    rw [Finset.sum_coe_sort (antidiagonal n) fV4, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    simp only [fV4]
    rw [show k + (n - k) = n by omega, pow_add]
    ring
  rw [e] at h3
  have hv : ∑' q, fV4 q = Ring.inverse (ip (-1) (0 + 2) 2) * (∑' n, t3a n + ∑' n, t3b n) := by
    rw [h3.unique hL]; congr 1; exact sum_deltaC_theta.tsum_eq
  have hW := hasSum_v4D
  rw [h1.unique h2, hv, show (0 + 2 : ℕ) = 2 from rfl] at hW
  convert hW using 1
  ring

/-! ### Assembly -/

/-- **(C₃,T₁), `B = (0,-1,2)`**, two-term form, in `ip`-form, for `q f`:
`(q;q)_∞ · q f = q ((-q;q²)³_∞ Θ₃(q⁴) + 2(-q²;q²)³_∞ Θ₃(-q))`. -/
theorem c3t1_a3_ip :
    ip (-1) 1 1 * ∑' x, f0F x =
      X * (ip 1 1 2 ^ 3 * (ip (-1) 12 36 * ip (-1) 24 36 * ip (-1) 36 36) +
        2 * ip 1 2 2 ^ 3 * (∑' n, t3a n + ∑' n, t3b n)) := by
  rw [f0F_durfee, U4_product.tsum_eq, V4_product.tsum_eq, psiS_product]
  have hphi : phiS = ip 1 1 2 * ip 1 1 2 * ip (-1) 2 2 := gauss_phi.symm
  rw [hphi]
  have hu : ip (-1) 2 2 * Ring.inverse (ip (-1) 2 2) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_ip _ (by norm_num) (by norm_num))
  linear_combination (X * ip 1 1 2 ^ 3 * (ip (-1) 12 36 * ip (-1) 24 36 * ip (-1) 36 36) +
    2 * X * ip 1 2 2 ^ 3 * (∑' n, t3a n + ∑' n, t3b n)) * hu

/-- The `(C₃,T₁)`, `B = (0,-1,2)` summand, indexed by `(n₁, n₂, n₃)`. -/
noncomputable def nF (n : ℕ × ℕ × ℕ) : ℤ⟦X⟧ :=
  (X : ℤ⟦X⟧) ^ ((n.1 : ℤ) ^ 2 + (n.2.1 : ℤ) ^ 2 + 2 * (n.2.2 : ℤ) ^ 2 - n.1 * n.2.1 -
      2 * n.2.1 * n.2.2 - n.2.1 + 2 * n.2.2).toNat *
    Ring.inverse ((∏ i ∈ range n.1, (1 - X ^ (i + 1))) * (∏ i ∈ range n.2.1, (1 - X ^ (i + 1))) *
      (∏ i ∈ range n.2.2, (1 - X ^ (2 * (i + 1)))))

lemma f0F_eq (n1 n2 n3 : ℕ) : f0F (n3, n1, n2) = X * nF (n1, n2, n3) := by
  simp only [f0F, pFF, nF, Xz]
  rw [fp_neg_one_eq 1, fp_neg_one_eq 1, fp_neg_one_eq 2]
  simp only [one_mul]
  have h0 := two_pFF_exp n3 n1 n2
  have hE : 0 ≤ (n1 : ℤ) ^ 2 + (n2 : ℤ) ^ 2 + 2 * (n3 : ℤ) ^ 2 - n1 * n2 - 2 * n2 * n3 - n2 +
      2 * n3 := by
    have hx := zle_sqE (2 * (n3 : ℤ) + 1 - n2)
    have hy := zle_sqE ((n2 : ℤ) - n1)
    have hz := zle_sqE (n1 : ℤ)
    have h3 : (0 : ℤ) ≤ n3 := by positivity
    nlinarith
  have hq : (n1 : ℤ) ^ 2 - n1 * n2 + (n2 : ℤ) ^ 2 - 2 * n3 * n2 + 2 * (n3 : ℤ) ^ 2 - n2 + 2 * n3 + 1 =
      ((n1 : ℤ) ^ 2 + (n2 : ℤ) ^ 2 + 2 * (n3 : ℤ) ^ 2 - n1 * n2 - 2 * n2 * n3 - n2 + 2 * n3) + 1 := by
    ring
  have ex : ((n1 : ℤ) ^ 2 - n1 * n2 + (n2 : ℤ) ^ 2 - 2 * n3 * n2 + 2 * (n3 : ℤ) ^ 2 - n2 + 2 * n3 +
      1).toNat =
      1 + ((n1 : ℤ) ^ 2 + (n2 : ℤ) ^ 2 + 2 * (n3 : ℤ) ^ 2 - n1 * n2 - 2 * n2 * n3 - n2 + 2 * n3).toNat := by
    rw [hq]; omega
  rw [ex, pow_add, pow_one, Ring.mul_inverse_rev ((∏ i ∈ range n1, (1 - (X : ℤ⟦X⟧) ^ (i + 1))) *
      ∏ i ∈ range n2, (1 - (X : ℤ⟦X⟧) ^ (i + 1)))]
  ring

lemma summable_nF : Summable nF := by
  let e : ℕ × ℕ × ℕ ≃ ℕ × ℕ × ℕ :=
    { toFun := fun n ↦ (n.2.2, n.1, n.2.1), invFun := fun x ↦ (x.2.1, x.2.2, x.1),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have h : Summable (fun n ↦ X ^ 1 * nF n) := by
    rw [← e.symm.summable_iff]
    refine (congrArg Summable ?_).mp summable_f0F
    funext x; obtain ⟨n3, n1, n2⟩ := x
    show f0F (n3, n1, n2) = X ^ 1 * nF (n1, n2, n3)
    rw [pow_one]; exact f0F_eq n1 n2 n3
  rw [summable_iff_summable_coeff] at h ⊢
  intro d
  have := h (d + 1)
  refine (congrArg Summable ?_).mp this
  funext n
  rw [show d + 1 = 1 + d by ring, coeff_X_pow_mul']
  simp

lemma t3a_explicit (n : ℕ) :
    t3a n = (-1) ^ ((n ^ 2 - n) / 2) * (X : ℤ⟦X⟧) ^ ((9 * n ^ 2 - 3 * n) / 2) := by
  unfold t3a
  have h := two_tri_add n
  rw [show 3 * n + 9 * tri n = (9 * n ^ 2 - 3 * n) / 2 by omega,
    show tri n = (n ^ 2 - n) / 2 by omega]

lemma t3b_explicit (r : ℕ) :
    t3b r = (-1) ^ (((r + 1) ^ 2 + (r + 1)) / 2) *
      (X : ℤ⟦X⟧) ^ ((9 * (r + 1) ^ 2 + 3 * (r + 1)) / 2) := by
  unfold t3b
  have h := two_tri_add (r + 1)
  have h' := tri_succ (r + 1)
  rw [show 6 * (r + 1) + 9 * tri (r + 1) = (9 * (r + 1) ^ 2 + 3 * (r + 1)) / 2 by omega,
    show tri (r + 1 + 1) = ((r + 1) ^ 2 + (r + 1)) / 2 by omega]

/-- **(C₃,T₁), `B = (0,-1,2)`**, two-term form (G8 Theorem 2, `a = 3`; G3 Steps 1–3), fully explicit.
With `q = X`:
`(q;q)_∞ ∑_{n∈ℕ³} q^{n₁²+n₂²+2n₃²-n₁n₂-2n₂n₃-n₂+2n₃}/((q;q)_{n₁}(q;q)_{n₂}(q²;q²)_{n₃})
  = (-q;q²)³_∞ (q¹²;q³⁶)_∞(q²⁴;q³⁶)_∞(q³⁶;q³⁶)_∞ + 2(-q²;q²)³_∞ Θ₃(-q)`,
`Θ₃(-q) = ∑_{n∈ℤ}(-1)^{n(n-1)/2}q^{(9n²-3n)/2}`, written as the `n ≥ 0` and `n = -(r+1)` halves. -/
theorem c3t1_a3 :
    (∏' i, (1 - (X : ℤ⟦X⟧) ^ (i + 1))) * ∑' n : ℕ × ℕ × ℕ,
        (X : ℤ⟦X⟧) ^ ((n.1 : ℤ) ^ 2 + (n.2.1 : ℤ) ^ 2 + 2 * (n.2.2 : ℤ) ^ 2 - n.1 * n.2.1 -
          2 * n.2.1 * n.2.2 - n.2.1 + 2 * n.2.2).toNat *
        Ring.inverse ((∏ i ∈ range n.1, (1 - X ^ (i + 1))) *
          (∏ i ∈ range n.2.1, (1 - X ^ (i + 1))) * (∏ i ∈ range n.2.2, (1 - X ^ (2 * (i + 1)))))
      = (∏' i, (1 + (X : ℤ⟦X⟧) ^ (1 + 2 * i))) ^ 3 *
          ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (12 + 36 * i))) *
            (∏' i, (1 - (X : ℤ⟦X⟧) ^ (24 + 36 * i))) * (∏' i, (1 - (X : ℤ⟦X⟧) ^ (36 + 36 * i)))) +
        2 * (∏' i, (1 + (X : ℤ⟦X⟧) ^ (2 + 2 * i))) ^ 3 *
          ((∑' n : ℕ, (-1) ^ ((n ^ 2 - n) / 2) * (X : ℤ⟦X⟧) ^ ((9 * n ^ 2 - 3 * n) / 2)) +
            ∑' r : ℕ, (-1) ^ (((r + 1) ^ 2 + (r + 1)) / 2) *
              (X : ℤ⟦X⟧) ^ ((9 * (r + 1) ^ 2 + 3 * (r + 1)) / 2)) := by
  simp only [← ip_one_eq_tprod', ← ip_neg_one_eq_tprod', ← ip_neg_one_one_one, ← t3a_explicit,
    ← t3b_explicit]
  change ip (-1) 1 1 * ∑' n, nF n = _
  have hS : ∑' x, f0F x = X * ∑' n, nF n := by
    let e : ℕ × ℕ × ℕ ≃ ℕ × ℕ × ℕ :=
      { toFun := fun n ↦ (n.2.2, n.1, n.2.1), invFun := fun x ↦ (x.2.1, x.2.2, x.1),
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← e.tsum_eq f0F, ← summable_nF.tsum_mul_left]
    congr 1; funext n; obtain ⟨n1, n2, n3⟩ := n; exact f0F_eq n1 n2 n3
  have h := c3t1_a3_ip
  rw [hS] at h
  apply mul_left_cancel₀ (X_ne_zero : (X : ℤ⟦X⟧) ≠ 0)
  linear_combination h

end QSeries
end Ramanujan
