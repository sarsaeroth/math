import F0C

/-!
# (C3,T1), `B = 0`: the two Durfee pieces `U` and `V` as products

With `q = X`, `x = Q = q²`:
* `U = ∑_{l,j} q^{2j²+l²}(q;Q)_{j+l}/((q;q)_{2l}(q;q)_{2j}) = (-q;Q)_∞ Θ₄(q⁴)/(Q;Q)_∞`, where
  `Θ₄(q⁴) = (q¹⁶,q²⁰,q³⁶;q³⁶)_∞` (`U_product`);
* `V = ∑_{l,j} q^{2j²+2j+1+l²+l}(q;Q)_{j+l+1}/((q;q)_{2l+1}(q;q)_{2j+1})
     = q(-Q;Q)_∞ T(q)/(Q;Q)_∞`, where
  `T(q) = ∑_{m∈ℤ} (-1)^{m(m+1)/2} q^{(9m²+7m)/2} = ∑_{n≥0} (-1)^{n(n+1)/2}(q^{(9n²+7n)/2} + q^{(9n²+11n+2)/2})`
  (`V_product`).

Proof (preprint `prop:chain` and `thm:C3T1`): q-Chu–Vandermonde in base `Q` (`a = q`, resp. `a = q³`),
Euler's identity on the `l`-sum, one Bailey chain step and Bailey's lemma for the base pair (P1)
(resp. (P3) at `t = -q`), and Jacobi's triple product.
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

lemma fpqX1 (n : ℕ) : fp (-1) 1 2 n = qpo (X ^ 2) X n := by
  unfold fp qpo; exact prod_congr rfl fun i _ ↦ by ring
lemma fpqX3 (n : ℕ) : fp (-1) 3 2 n = qpo (X ^ 2) (X ^ 3) n := by
  unfold fp qpo; exact prod_congr rfl fun i _ ↦ by ring
lemma fp24_split (n : ℕ) : fp (-1) 2 4 n = fp (-1) 1 2 n * fp 1 1 2 n := by
  unfold fp; rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ ↦ by ring

/-! ### `U` -/

/-- The q-Chu–Vandermonde term at `t = Q = X²`, `a = q = X`. -/
noncomputable def cvU (l j i : ℕ) : ℤ⟦X⟧ :=
  X ^ (i + 4 * tri i) *
    Ring.inverse (fp (-1) 2 2 i * fp (-1) 1 2 i * fp (-1) 2 2 (l - i) * fp (-1) 2 2 (j - i))

lemma cvT_U (l j i : ℕ) : cvT (X ^ 2) X l j i = cvU l j i := by
  unfold cvT cvU
  rw [← fpq2, ← fpqX1, ← fpq2, ← fpq2, ← pow_mul, ← pow_add]
  ring_nf

lemma qcv_U (l j : ℕ) :
    fp (-1) 1 2 (l + j) * Ring.inverse (fp (-1) 1 2 l * fp (-1) 1 2 j * fp (-1) 2 2 l * fp (-1) 2 2 j) =
      ∑ i ∈ range (min l j + 1), cvU l j i := by
  have ht : constantCoeff (X ^ 2 : ℤ⟦X⟧) = 0 := by simp
  have ha : constantCoeff (X : ℤ⟦X⟧) = 0 := by simp
  have key : ∀ m n, n ≤ m → fp (-1) 1 2 (m + n) *
      Ring.inverse (fp (-1) 1 2 m * fp (-1) 1 2 n * fp (-1) 2 2 m * fp (-1) 2 2 n) =
      ∑ i ∈ range (n + 1), cvU m n i := by
    intro m n hnm
    have h := qChuVandermonde ht ha m n hnm
    simp only [cvT_U] at h
    rw [h, ← fpqX1, ← fpqX1, ← fpqX1, ← fpq2, ← fpq2]
  rcases le_total j l with h | h
  · rw [min_eq_right h]; exact key l j h
  · rw [min_eq_left h, add_comm l j]
    rw [show fp (-1) 1 2 l * fp (-1) 1 2 j * fp (-1) 2 2 l * fp (-1) 2 2 j =
      fp (-1) 1 2 j * fp (-1) 1 2 l * fp (-1) 2 2 j * fp (-1) 2 2 l by ring, key j l h]
    apply sum_congr rfl; intro i _; unfold cvU; ring

/-- The triple sum after q-Chu–Vandermonde, indexed by `(i, a, b)`, `l = i + a`, `j = i + b`. -/
noncomputable def tU (q : ℕ × ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * (q.1 + q.2.2) ^ 2 + (q.1 + q.2.1) ^ 2) * cvU (q.1 + q.2.1) (q.1 + q.2.2) q.1

/-- The chain form of `U`, indexed by `(k, b)`, `n = k + b`. -/
noncomputable def fU (q : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * (q.1 + q.2) ^ 2 + 2 * q.1 ^ 2) * betaP1 q.1 * Ring.inverse (fp (-1) 2 2 q.2)

lemma summable_tU : Summable tU := by
  apply summable_of_exp_bound (fun q ↦ 2 * (q.1 + q.2.2) ^ 2 + (q.1 + q.2.1) ^ 2 + (q.1 + 4 * tri q.1))
    (fun q ↦ Ring.inverse (fp (-1) 2 2 q.1 * fp (-1) 1 2 q.1 *
      fp (-1) 2 2 (q.1 + q.2.1 - q.1) * fp (-1) 2 2 (q.1 + q.2.2 - q.1)))
  · intro q; unfold tU cvU; rw [pow_add]; ring
  · intro m
    apply (range (m + 1) ×ˢ range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    have h1 := Nat.le_self_pow (n := 2) (by norm_num) (q.1 + q.2.1)
    have h2 := Nat.le_self_pow (n := 2) (by norm_num) (q.1 + q.2.2)
    refine ⟨by omega, by omega, by omega⟩

lemma summable_fU : Summable fU := by
  apply summable_of_exp_bound (fun q ↦ 2 * (q.1 + q.2) ^ 2 + 2 * q.1 ^ 2)
    (fun q ↦ betaP1 q.1 * Ring.inverse (fp (-1) 2 2 q.2))
  · intro q; unfold fU; ring
  · intro m
    apply (range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    have h2 := Nat.le_self_pow (n := 2) (by norm_num) (q.1 + q.2)
    refine ⟨by omega, by omega⟩

lemma uT_eq (l j : ℕ) : uT (l, j) = X ^ (2 * j ^ 2 + l ^ 2) *
    (fp (-1) 1 2 (l + j) * Ring.inverse (fp (-1) 1 2 l * fp (-1) 1 2 j * fp (-1) 2 2 l * fp (-1) 2 2 j)) := by
  unfold uT
  simp only
  rw [fp11_even, fp11_even, add_comm j l, show fp (-1) 1 2 l * fp (-1) 2 2 l * (fp (-1) 1 2 j * fp (-1) 2 2 j) =
    fp (-1) 1 2 l * fp (-1) 1 2 j * fp (-1) 2 2 l * fp (-1) 2 2 j by ring]
  ring

lemma hasSum_uT : HasSum uT (∑' q, tU q) := by
  have h1 := (eW.symm.hasSum_iff).mpr summable_tU.hasSum
  have h2 := h1.sigma (fun p ↦ hasSum_fintype _)
  convert h2 using 1
  funext p
  obtain ⟨l, j⟩ := p
  show uT (l, j) = ∑ b : ↥(range (min l j + 1)), tU ((b : ℕ), l - b, j - b)
  rw [Finset.sum_coe_sort (range (min l j + 1)) (fun i ↦ tU (i, l - i, j - i))]
  rw [uT_eq, qcv_U, mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  unfold tU
  simp only
  rw [show i + (l - i) = l by omega, show i + (j - i) = j by omega]

lemma tU_fiber (i : ℕ) :
    HasSum (fun ab : ℕ × ℕ ↦ tU (i, ab)) (ip 1 1 2 * ∑' b, fU (i, b)) := by
  set u : ℕ → ℤ⟦X⟧ := fun a ↦ X ^ ((2 * i + 1) * a + 2 * tri a) * Ring.inverse (fp (-1) 2 2 a)
    with hu
  have hU : HasSum u (ip 1 (2 * i + 1) 2) := euler (2 * i + 1) (b := 2) two_pos
  have hV : HasSum (fun b ↦ fU (i, b)) (∑' b, fU (i, b)) := (summable_fU.prod_factor i).hasSum
  have hUV : Summable fun ab : ℕ × ℕ ↦ u ab.1 * fU (i, ab.2) := by
    apply summable_of_exp_bound (fun ab ↦ (2 * i + 1) * ab.1 + 2 * tri ab.1 +
        (2 * (i + ab.2) ^ 2 + 2 * i ^ 2))
      (fun ab ↦ Ring.inverse (fp (-1) 2 2 ab.1) * (betaP1 i * Ring.inverse (fp (-1) 2 2 ab.2)))
    · intro ab; simp only [hu, fU]; rw [pow_add]; ring
    · intro m
      apply (range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
      intro ab hab
      simp only [Set.mem_setOf_eq] at hab
      have h2 := Nat.le_self_pow (n := 2) (by norm_num) (i + ab.2)
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      refine ⟨by nlinarith, by omega⟩
  have hip : ip 1 1 2 = fp 1 1 2 i * ip 1 (2 * i + 1) 2 := by
    rw [ip_eq_fp_mul 1 1 two_pos i, show 1 + 2 * i = 2 * i + 1 by ring]
  convert (hU.mul hV hUV).mul_left (fp 1 1 2 i) using 1
  · funext ab
    obtain ⟨a, b⟩ := ab
    simp only [tU, cvU, hu, fU, betaP1]
    rw [show i + a - i = a by omega, show i + b - i = b by omega, fp24_split]
    have ee : 2 * (i + b) ^ 2 + (i + a) ^ 2 + (i + 4 * tri i) =
        (2 * i + 1) * a + 2 * tri a + (2 * (i + b) ^ 2 + 2 * i ^ 2 + 2 * tri i) := by
      have := two_mul_tri_add a; have := two_mul_tri_add i; rw [sq, sq] at *; nlinarith
    have e : (X : ℤ⟦X⟧) ^ (2 * (i + b) ^ 2 + (i + a) ^ 2) * X ^ (i + 4 * tri i) =
        X ^ ((2 * i + 1) * a + 2 * tri a) * X ^ (2 * (i + b) ^ 2 + 2 * i ^ 2) * X ^ (2 * tri i) := by
      rw [← pow_add, ← pow_add, ← pow_add, ee]; ring_nf
    have hf : IsUnit (fp 1 1 2 i) := isUnit_fp _ one_pos _ _
    have hfi : fp 1 1 2 i * Ring.inverse (fp 1 1 2 i) = 1 := Ring.mul_inverse_cancel _ hf
    simp only [Ring.mul_inverse_rev]
    linear_combination (Ring.inverse (fp (-1) 2 2 b) * Ring.inverse (fp (-1) 2 2 a) *
      Ring.inverse (fp (-1) 1 2 i) * Ring.inverse (fp (-1) 2 2 i)) * e -
      (Ring.inverse (fp (-1) 2 2 b) * Ring.inverse (fp (-1) 2 2 a) *
        Ring.inverse (fp (-1) 1 2 i) * Ring.inverse (fp (-1) 2 2 i) *
        X ^ ((2 * i + 1) * a + 2 * tri a) * X ^ (2 * (i + b) ^ 2 + 2 * i ^ 2) * X ^ (2 * tri i)) * hfi
  · rw [hip]; ring

/-- `∑_m Q^{8m²} α^{(2)}_m(Q²) = Θ₄(q⁴) = (q¹⁶,q²⁰,q³⁶;q³⁶)_∞`. -/
theorem sum_alphaP1_theta_half :
    HasSum (fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (16 * n ^ 2) * alphaP2 (X ^ 4) n)
      (ip (-1) 16 36 * ip (-1) 20 36 * ip (-1) 36 36) := by
  rw [jacobiTripleProduct (-1) (by ring) 16 20 (by norm_num)]
  set a : ℕ → ℤ⟦X⟧ := fun n ↦ (-1) ^ n * X ^ (16 * n + (16 + 20) * tri n) with ha
  set b : ℕ → ℤ⟦X⟧ := fun m ↦ (-1) ^ (m + 1) * X ^ (20 * (m + 1) + (16 + 20) * tri (m + 1)) with hb
  have hsa : Summable a := by
    apply summable_of_dvd; intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  have hsb : Summable b := by
    apply summable_of_dvd; intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  set g : ℕ → ℤ⟦X⟧ := fun n ↦ if n = 0 then 0 else b (n - 1) with hg
  have hgs : HasSum g (∑' m, b m) := by
    have e : (fun n ↦ g (n + 1)) = b := by
      funext n; simp only [hg]; rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    have h1 : HasSum (fun n ↦ g (n + 1)) (∑' m, b m) := by rw [e]; exact hsb.hasSum
    have h0 : g 0 = 0 := by simp only [hg, ite_true]
    have := (hasSum_nat_add_iff 1).mp h1
    rwa [sum_range_one, h0, add_zero] at this
  convert hsa.hasSum.add hgs using 1
  funext n
  simp only [ha, hg, hb, alphaP2, wt]
  rcases n with _ | n
  · simp
  · simp only [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    have h2' := two_tri_add (n + 1)
    have e1 : 16 * (n + 1) ^ 2 + 4 * tri (n + 1) = 16 * (n + 1) + (16 + 20) * tri (n + 1) := by
      nlinarith
    have e2 : 16 * (n + 1) ^ 2 + (4 * tri (n + 1) + 4 * (n + 1)) =
        20 * (n + 1) + (16 + 20) * tri (n + 1) := by nlinarith
    rw [← e1, ← e2, ← pow_mul, ← pow_mul]
    ring

theorem sum_alphaP1_theta :
    HasSum (fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (0 * n + 2 * n ^ 2) * (X ^ (0 * n + 2 * n ^ 2) * alphaP1 n))
      (ip (-1) 16 36 * ip (-1) 20 36 * ip (-1) 36 36) := by
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b h ↦ by simp at h; omega
  have hout : ∀ n ∉ Set.range (fun m : ℕ ↦ 2 * m),
      (X : ℤ⟦X⟧) ^ (0 * n + 2 * n ^ 2) * (X ^ (0 * n + 2 * n ^ 2) * alphaP1 n) = 0 := by
    intro n hn
    have : n % 2 = 1 := by
      by_contra h
      exact hn ⟨n / 2, by simp only; omega⟩
    simp [alphaP1, this]
  rw [← hinj.hasSum_iff hout]
  refine (congrArg (fun f ↦ HasSum f _) ?_).mpr sum_alphaP1_theta_half
  funext m
  simp only [Function.comp, alphaP1, Nat.mul_mod_right, if_true,
    Nat.mul_div_cancel_left m two_pos]
  rw [← mul_assoc, ← pow_add]
  ring_nf

/-- **`U` as a product** (preprint `thm:C3T1`, `a = 4`): `U = (-q;q²)_∞ Θ₄(q⁴)/(q²;q²)_∞`. -/
theorem U_product :
    HasSum uT (ip 1 1 2 * ((ip (-1) 16 36 * ip (-1) 20 36 * ip (-1) 36 36) * Ring.inverse (ip (-1) 2 2))) := by
  have h1 : HasSum (fun i ↦ ip 1 1 2 * ∑' b, fU (i, b)) (∑' q, tU q) := by
    have hsum : Summable (fun q : ℕ × (ℕ × ℕ) ↦ tU q) := summable_tU
    exact hsum.hasSum.prod_fiberwise tU_fiber
  have h2 : HasSum (fun i ↦ ip 1 1 2 * ∑' b, fU (i, b)) (ip 1 1 2 * ∑' q, fU q) :=
    (summable_fU.hasSum.prod_fiberwise (fun i ↦ (summable_fU.prod_factor i).hasSum)).mul_left _
  have h3 : HasSum (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fU c) (∑' q, fU q) :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      summable_fU.hasSum).sigma (fun n ↦ hasSum_fintype _)
  have hC := baileyPair_chain (s := 0) (d := 2) two_pos pairP1
  have hL := bailey_lemma (s := 0) (d := 2) two_pos hC
  rw [sum_alphaP1_theta.tsum_eq] at hL
  have e : (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fU c) = fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (0 * n + 2 * n ^ 2) *
      ∑ k ∈ range (n + 1), X ^ (0 * k + 2 * k ^ 2) * betaP1 k * Ring.inverse (fp (-1) 2 2 (n - k)) := by
    funext n
    rw [Finset.sum_coe_sort (antidiagonal n) fU, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    simp only [fU]
    rw [show k + (n - k) = n by omega]
    rw [show (X : ℤ⟦X⟧) ^ (2 * n ^ 2 + 2 * k ^ 2) = X ^ (0 * n + 2 * n ^ 2) * X ^ (0 * k + 2 * k ^ 2) by
      rw [← pow_add]; ring_nf]
    ring
  rw [e] at h3
  have hv : ∑' q, fU q = Ring.inverse (ip (-1) (0 + 2) 2) *
      (ip (-1) 16 36 * ip (-1) 20 36 * ip (-1) 36 36) := h3.unique hL
  have this := hasSum_uT
  rw [h1.unique h2, hv] at this
  rw [show (0 + 2 : ℕ) = 2 from rfl] at this
  convert this using 1
  ring

/-! ### `V` -/

/-- The q-Chu–Vandermonde term at `t = Q = X²`, `a = q³ = X³`. -/
noncomputable def cvV (l j i : ℕ) : ℤ⟦X⟧ :=
  X ^ (3 * i + 4 * tri i) *
    Ring.inverse (fp (-1) 2 2 i * fp (-1) 3 2 i * fp (-1) 2 2 (l - i) * fp (-1) 2 2 (j - i))

lemma cvT_V (l j i : ℕ) : cvT (X ^ 2) (X ^ 3) l j i = cvV l j i := by
  unfold cvT cvV
  rw [← fpq2, ← fpqX3, ← fpq2, ← fpq2, ← pow_mul, ← pow_mul, ← pow_add]
  ring_nf

lemma qcv_V (l j : ℕ) :
    fp (-1) 3 2 (l + j) * Ring.inverse (fp (-1) 3 2 l * fp (-1) 3 2 j * fp (-1) 2 2 l * fp (-1) 2 2 j) =
      ∑ i ∈ range (min l j + 1), cvV l j i := by
  have ht : constantCoeff (X ^ 2 : ℤ⟦X⟧) = 0 := by simp
  have ha : constantCoeff (X ^ 3 : ℤ⟦X⟧) = 0 := by simp
  have key : ∀ m n, n ≤ m → fp (-1) 3 2 (m + n) *
      Ring.inverse (fp (-1) 3 2 m * fp (-1) 3 2 n * fp (-1) 2 2 m * fp (-1) 2 2 n) =
      ∑ i ∈ range (n + 1), cvV m n i := by
    intro m n hnm
    have h := qChuVandermonde ht ha m n hnm
    simp only [cvT_V] at h
    rw [h, ← fpqX3, ← fpqX3, ← fpqX3, ← fpq2, ← fpq2]
  rcases le_total j l with h | h
  · rw [min_eq_right h]; exact key l j h
  · rw [min_eq_left h, add_comm l j]
    rw [show fp (-1) 3 2 l * fp (-1) 3 2 j * fp (-1) 2 2 l * fp (-1) 2 2 j =
      fp (-1) 3 2 j * fp (-1) 3 2 l * fp (-1) 2 2 j * fp (-1) 2 2 l by ring, key j l h]
    apply sum_congr rfl; intro i _; unfold cvV; ring

noncomputable def tV (q : ℕ × ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * (q.1 + q.2.2) ^ 2 + 2 * (q.1 + q.2.2) + 1 + (q.1 + q.2.1) ^ 2 + (q.1 + q.2.1)) *
    Ring.inverse (1 - X) * cvV (q.1 + q.2.1) (q.1 + q.2.2) q.1

noncomputable def fV (q : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * (q.1 + q.2) + 2 * (q.1 + q.2) ^ 2 + (2 * q.1 + 2 * q.1 ^ 2)) * betaP3 (-X) q.1 *
    Ring.inverse (fp (-1) 2 2 q.2)

lemma summable_tV : Summable tV := by
  apply summable_of_exp_bound (fun q ↦ 2 * (q.1 + q.2.2) ^ 2 + 2 * (q.1 + q.2.2) + 1 +
      (q.1 + q.2.1) ^ 2 + (q.1 + q.2.1) + (3 * q.1 + 4 * tri q.1))
    (fun q ↦ Ring.inverse (1 - X) * Ring.inverse (fp (-1) 2 2 q.1 * fp (-1) 3 2 q.1 *
      fp (-1) 2 2 (q.1 + q.2.1 - q.1) * fp (-1) 2 2 (q.1 + q.2.2 - q.1)))
  · intro q; unfold tV cvV; rw [pow_add]; ring
  · intro m
    apply (range (m + 1) ×ˢ range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    refine ⟨by omega, by omega, by omega⟩

lemma summable_fV : Summable fV := by
  apply summable_of_exp_bound (fun q ↦ 2 * (q.1 + q.2) + 2 * (q.1 + q.2) ^ 2 + (2 * q.1 + 2 * q.1 ^ 2))
    (fun q ↦ betaP3 (-X) q.1 * Ring.inverse (fp (-1) 2 2 q.2))
  · intro q; unfold fV; ring
  · intro m
    apply (range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    refine ⟨by omega, by omega⟩

lemma fp12_succ (n : ℕ) : fp (-1) 1 2 (n + 1) = (1 - X) * fp (-1) 3 2 n := by
  rw [fp_succ']; ring_nf

lemma vT_eq (l j : ℕ) : vT (l, j) = X ^ (2 * j ^ 2 + 2 * j + 1 + l ^ 2 + l) * Ring.inverse (1 - X) *
    (fp (-1) 3 2 (l + j) * Ring.inverse (fp (-1) 3 2 l * fp (-1) 3 2 j * fp (-1) 2 2 l * fp (-1) 2 2 j)) := by
  unfold vT
  simp only
  rw [fp11_odd, fp11_odd, fp12_succ, fp12_succ, fp12_succ, add_comm j l]
  have hu : IsUnit (1 - X : ℤ⟦X⟧) := by simpa using isUnit_one_sub_X_pow (e := 1) one_pos
  have h1 : (1 - X : ℤ⟦X⟧) * Ring.inverse (1 - X) = 1 := Ring.mul_inverse_cancel _ hu
  simp only [Ring.mul_inverse_rev]
  linear_combination (X ^ (2 * j ^ 2 + 2 * j + 1 + l ^ 2 + l) * fp (-1) 3 2 (l + j) *
    Ring.inverse (fp (-1) 2 2 j) * Ring.inverse (fp (-1) 3 2 j) * Ring.inverse (1 - X) *
    Ring.inverse (fp (-1) 2 2 l) * Ring.inverse (fp (-1) 3 2 l)) * h1

lemma hasSum_vT : HasSum vT (∑' q, tV q) := by
  have h1 := (eW.symm.hasSum_iff).mpr summable_tV.hasSum
  have h2 := h1.sigma (fun p ↦ hasSum_fintype _)
  convert h2 using 1
  funext p
  obtain ⟨l, j⟩ := p
  show vT (l, j) = ∑ b : ↥(range (min l j + 1)), tV ((b : ℕ), l - b, j - b)
  rw [Finset.sum_coe_sort (range (min l j + 1)) (fun i ↦ tV (i, l - i, j - i))]
  rw [vT_eq, qcv_V, mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  unfold tV
  simp only
  rw [show i + (l - i) = l by omega, show i + (j - i) = j by omega]

lemma betaP3_negX (i : ℕ) :
    betaP3 (-X) i = X ^ (i ^ 2) * Ring.inverse (fp (-1) 4 4 i * fp (-1) 3 2 i) := by
  unfold betaP3
  have hq : qpo ((-X : ℤ⟦X⟧) ^ 2) (-(-X) ^ 3) i = fp (-1) 3 2 i := by
    rw [fpqX3]; congr 1 <;> ring
  rw [hq, show (-X : ℤ⟦X⟧) ^ (i ^ 2) = (-1) ^ (i ^ 2) * X ^ (i ^ 2) from neg_pow X (i ^ 2),
    neg_one_pow_sq]
  have : ((-1 : ℤ⟦X⟧)) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; simp
  linear_combination (X ^ (i ^ 2) * Ring.inverse (fp (-1) 4 4 i * fp (-1) 3 2 i)) * this

lemma tV_fiber (i : ℕ) :
    HasSum (fun ab : ℕ × ℕ ↦ tV (i, ab)) (X * Ring.inverse (1 - X) * ip 1 2 2 * ∑' b, fV (i, b)) := by
  set u : ℕ → ℤ⟦X⟧ := fun a ↦ X ^ ((2 * i + 2) * a + 2 * tri a) * Ring.inverse (fp (-1) 2 2 a)
    with hu
  have hU : HasSum u (ip 1 (2 * i + 2) 2) := euler (2 * i + 2) (b := 2) two_pos
  have hV : HasSum (fun b ↦ fV (i, b)) (∑' b, fV (i, b)) := (summable_fV.prod_factor i).hasSum
  have hUV : Summable fun ab : ℕ × ℕ ↦ u ab.1 * fV (i, ab.2) := by
    apply summable_of_exp_bound (fun ab ↦ (2 * i + 2) * ab.1 + 2 * tri ab.1 +
        (2 * (i + ab.2) + 2 * (i + ab.2) ^ 2 + (2 * i + 2 * i ^ 2)))
      (fun ab ↦ Ring.inverse (fp (-1) 2 2 ab.1) * (betaP3 (-X) i * Ring.inverse (fp (-1) 2 2 ab.2)))
    · intro ab; simp only [hu, fV]; rw [pow_add]; ring
    · intro m
      apply (range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
      intro ab hab
      simp only [Set.mem_setOf_eq] at hab
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      refine ⟨by nlinarith, by nlinarith⟩
  have hip : ip 1 2 2 = fp 1 2 2 i * ip 1 (2 * i + 2) 2 := by
    rw [ip_eq_fp_mul 1 2 two_pos i, show 2 + 2 * i = 2 * i + 2 by ring]
  convert (hU.mul hV hUV).mul_left (X * Ring.inverse (1 - X) * fp 1 2 2 i) using 1
  · funext ab
    obtain ⟨a, b⟩ := ab
    simp only [tV, cvV, hu, fV, betaP3_negX]
    rw [show i + a - i = a by omega, show i + b - i = b by omega, fp44_split]
    have ee : 2 * (i + b) ^ 2 + 2 * (i + b) + 1 + (i + a) ^ 2 + (i + a) + (3 * i + 4 * tri i) =
        1 + ((2 * i + 2) * a + 2 * tri a) + (2 * (i + b) + 2 * (i + b) ^ 2 + (2 * i + 2 * i ^ 2)) +
          i ^ 2 := by
      have := two_mul_tri_add a; have := two_mul_tri_add i; rw [sq, sq, sq] at *; nlinarith
    have e : (X : ℤ⟦X⟧) ^ (2 * (i + b) ^ 2 + 2 * (i + b) + 1 + (i + a) ^ 2 + (i + a)) *
        X ^ (3 * i + 4 * tri i) = X * X ^ ((2 * i + 2) * a + 2 * tri a) *
          X ^ (2 * (i + b) + 2 * (i + b) ^ 2 + (2 * i + 2 * i ^ 2)) * X ^ (i ^ 2) := by
      rw [← pow_add, ← pow_succ', ← pow_add, ← pow_add, ee]; ring_nf
    have hf : IsUnit (fp 1 2 2 i) := isUnit_fp _ two_pos _ _
    have hfi : fp 1 2 2 i * Ring.inverse (fp 1 2 2 i) = 1 := Ring.mul_inverse_cancel _ hf
    simp only [Ring.mul_inverse_rev]
    linear_combination (Ring.inverse (1 - X) * Ring.inverse (fp (-1) 2 2 b) * Ring.inverse (fp (-1) 2 2 a) *
      Ring.inverse (fp (-1) 3 2 i) * Ring.inverse (fp (-1) 2 2 i)) * e -
      (Ring.inverse (1 - X) * Ring.inverse (fp (-1) 2 2 b) * Ring.inverse (fp (-1) 2 2 a) *
        Ring.inverse (fp (-1) 3 2 i) * Ring.inverse (fp (-1) 2 2 i) *
        X * X ^ ((2 * i + 2) * a + 2 * tri a) *
          X ^ (2 * (i + b) + 2 * (i + b) ^ 2 + (2 * i + 2 * i ^ 2)) * X ^ (i ^ 2)) * hfi
  · rw [hip]; ring

/-- `T(q) = ∑_{n ≥ 0} (-1)^{n(n+1)/2} (q^{(9n²+7n)/2} + q^{(9n²+11n+2)/2})`, in `tri` form. -/
noncomputable def tT (n : ℕ) : ℤ⟦X⟧ :=
  (-1) ^ tri (n + 1) * (X ^ (4 * n + 4 * n ^ 2 + tri n) + X ^ (4 * n + 4 * n ^ 2 + tri n + (2 * n + 1)))

lemma summable_tT : Summable tT := by
  apply summable_of_dvd; intro N
  filter_upwards [eventually_ge_atTop N] with n hn
  apply dvd_mul_of_dvd_right
  exact dvd_add (pow_dvd_pow _ (by nlinarith)) (pow_dvd_pow _ (by nlinarith))

lemma sum_alphaP3_negX :
    HasSum (fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (2 * n + 2 * n ^ 2) * (X ^ (2 * n + 2 * n ^ 2) * alphaP3 (-X) n))
      ((∑' n, tT n) * Ring.inverse (1 + X)) := by
  refine (congrArg (fun f ↦ HasSum f _) ?_).mp (summable_tT.hasSum.mul_right (Ring.inverse (1 + X)))
  funext n
  unfold tT alphaP3
  rw [tri_succ, neg_pow, show (1 : ℤ⟦X⟧) - -X = 1 + X by ring, pow_add (-1 : ℤ⟦X⟧) (tri n) n]
  have h2 : (-X : ℤ⟦X⟧) ^ (2 * n) = X ^ (2 * n) := by rw [pow_mul, neg_sq, ← pow_mul]
  rw [h2]
  rw [show (X : ℤ⟦X⟧) ^ (4 * n + 4 * n ^ 2 + tri n + (2 * n + 1)) =
    X ^ (4 * n + 4 * n ^ 2 + tri n) * (X * X ^ (2 * n)) by ring]
  rw [show (X : ℤ⟦X⟧) ^ (4 * n + 4 * n ^ 2 + tri n) =
    X ^ (2 * n + 2 * n ^ 2) * X ^ (2 * n + 2 * n ^ 2) * X ^ tri n by ring]
  ring

/-- **`V` as a product** (preprint `thm:C3T1`, `a = 4`): `V = q(-q²;q²)_∞ T(q)/(q²;q²)_∞`. -/
theorem V_product :
    HasSum vT (X * ip 1 2 2 * (∑' n, tT n) * Ring.inverse (ip (-1) 2 2)) := by
  have h1 : HasSum (fun i ↦ X * Ring.inverse (1 - X) * ip 1 2 2 * ∑' b, fV (i, b)) (∑' q, tV q) := by
    have hsum : Summable (fun q : ℕ × (ℕ × ℕ) ↦ tV q) := summable_tV
    exact hsum.hasSum.prod_fiberwise tV_fiber
  have h2 : HasSum (fun i ↦ X * Ring.inverse (1 - X) * ip 1 2 2 * ∑' b, fV (i, b))
      (X * Ring.inverse (1 - X) * ip 1 2 2 * ∑' q, fV q) :=
    (summable_fV.hasSum.prod_fiberwise (fun i ↦ (summable_fV.prod_factor i).hasSum)).mul_left _
  have h3 : HasSum (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fV c) (∑' q, fV q) :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      summable_fV.hasSum).sigma (fun n ↦ hasSum_fintype _)
  have hC := baileyPair_chain (s := 2) (d := 2) two_pos (pairP3 (t := -X) (by ring))
  have hL := bailey_lemma (s := 2) (d := 2) two_pos hC
  rw [sum_alphaP3_negX.tsum_eq] at hL
  have e : (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fV c) = fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (2 * n + 2 * n ^ 2) *
      ∑ k ∈ range (n + 1), X ^ (2 * k + 2 * k ^ 2) * betaP3 (-X) k * Ring.inverse (fp (-1) 2 2 (n - k)) := by
    funext n
    rw [Finset.sum_coe_sort (antidiagonal n) fV, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    simp only [fV]
    rw [show k + (n - k) = n by omega, pow_add]
    ring
  rw [e] at h3
  have hv : ∑' q, fV q = Ring.inverse (ip (-1) (2 + 2) 2) * ((∑' n, tT n) * Ring.inverse (1 + X)) :=
    h3.unique hL
  have hW := hasSum_vT
  rw [h1.unique h2, hv] at hW
  convert hW using 1
  -- `(1 - X)(1 + X)(X⁴;X²)_∞ = (X²;X²)_∞`
  have hip : ip (-1) 2 2 = (1 - X) * (1 + X) * ip (-1) (2 + 2) 2 := by
    rw [ip_eq_mul (-1) 2 two_pos]; ring
  have u1 : IsUnit (1 - X : ℤ⟦X⟧) := by simpa using isUnit_one_sub_X_pow (e := 1) one_pos
  have u2 : IsUnit (1 + X : ℤ⟦X⟧) := by simpa using isUnit_one_add_X_pow' (e := 1) one_pos
  have u3 : IsUnit (ip (-1) (2 + 2) 2) := isUnit_ip _ (by norm_num) two_pos
  rw [hip, Ring.mul_inverse_rev, Ring.mul_inverse_rev]
  ring

end QSeries
end Ramanujan
