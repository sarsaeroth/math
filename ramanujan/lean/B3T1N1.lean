import C3T1

/-!
# (B3,T1), `B = (0,0,1)` (the companion `N₁`, preprint `thm:B3T1`)

With `p = X`, `q = p²`, `G₁(p) = (-p;p²)³_∞ (p,p⁸,p⁹;p⁹)_∞` and
`N₁(q) = ∑_{n∈ℕ³} q^{2n₁²+2n₂²+n₃²-2n₁n₂-2n₂n₃+n₃}/((q²;q²)_{n₁}(q²;q²)_{n₂}(q;q)_{n₃})`:
`2 (p⁴;p⁴)_∞ N₁(p²) = G₁(p) + G₁(-p)` (`b3t1_N1`), i.e. `N₁(q)` is the even part of
`G₁(p)/(p⁴;p⁴)_∞`.

Proof: the Durfee reduction of round 3 with the weight `q^{n₃} = q^{k+j}` (`f1_durfee`), the chain
form of `W_{2,2}` (`W22_product`, from `b3t1_W22_doubleSum`), and a generic even-part assembly
(`even_assembly`).
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

/-! ### Generic even-part assembly -/

/-- If `W = ∑ p^{k²} R_{kj}` and `F = ∑ R_{kj} ∑_m q^{m²+(k+m)²}` with every `R_{kj}` even in `p`,
then `2F = W φ + (W φ)(-p)`. -/
lemma even_assembly {R : ℕ × ℕ → ℤ⟦X⟧} (hR : ∀ x, rescale (-1 : ℤ) (R x) = R x) {Wv F : ℤ⟦X⟧}
    (hW : HasSum (fun x ↦ X ^ (x.1 ^ 2) * R x) Wv)
    (hF : HasSum (fun x ↦ R x * ∑' m, thT x.1 m) F) :
    2 * F = Wv * phiS + rescale (-1 : ℤ) (Wv * phiS) := by
  have hrW := hasSum_rescale hW (-1)
  have H := (hW.mul_right phiS).add (hrW.mul_right (rescale (-1 : ℤ) phiS))
  have e : (fun x : ℕ × ℕ ↦ X ^ (x.1 ^ 2) * R x * phiS +
      rescale (-1 : ℤ) (X ^ (x.1 ^ 2) * R x) * rescale (-1 : ℤ) phiS) =
      fun x ↦ 2 * (R x * ∑' m, thT x.1 m) := by
    funext x
    rw [map_mul, hR, rescale_X_pow, neg_one_pow_sq]
    linear_combination (-R x) * two_theta x.1
  rw [e] at H
  rw [(hF.mul_left 2).unique H, ← map_mul]

/-! ### Durfee reduction with the weight `q^{n₃}` -/

/-- The `N₁` summand, indexed by `(n₃, (n₁, n₂))`. -/
noncomputable def f1C (x : ℕ × ℕ × ℕ) : ℤ⟦X⟧ := f0C x * X ^ (2 * x.1)

/-- The `(k, j)` family of `N₁`. -/
noncomputable def f1G (x : ℕ × ℕ) : ℤ⟦X⟧ := f0G x * X ^ (2 * (x.1 + x.2))

lemma summable_f1C : Summable f1C := by
  apply summable_of_exp_bound
    (fun x ↦ (2 * ((x.2.1 : ℤ) ^ 2 + ((x.2.1 : ℤ) - x.2.2) ^ 2 + ((x.2.2 : ℤ) - x.1) ^ 2)).toNat + 2 * x.1)
    (fun x ↦ Ring.inverse (fp (-1) 4 4 x.2.1 * fp (-1) 4 4 x.2.2) * Ring.inverse (fp (-1) 2 2 x.1))
  · intro x; simp only [f1C, f0C, pF, Xz]; rw [pow_add]; ring
  · intro M
    apply (range (M + 1) ×ˢ range (M + 1) ×ˢ range (M + 1)).finite_toSet.subset
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    have hE : 2 * ((x.2.1 : ℤ) ^ 2 + ((x.2.1 : ℤ) - x.2.2) ^ 2 + ((x.2.2 : ℤ) - x.1) ^ 2) ≤ M := by omega
    have a1 : (x.2.1 : ℤ) ≤ (x.2.1 : ℤ) ^ 2 := by nlinarith
    have a2 : (x.2.2 : ℤ) - x.2.1 ≤ ((x.2.1 : ℤ) - x.2.2) ^ 2 := by nlinarith
    have a3 : (x.1 : ℤ) - x.2.2 ≤ ((x.2.2 : ℤ) - x.1) ^ 2 := by nlinarith
    have s1 := sq_nonneg ((x.2.1 : ℤ) - x.2.2)
    have s2 := sq_nonneg ((x.2.2 : ℤ) - x.1)
    have s3 := sq_nonneg (x.2.1 : ℤ)
    have b1 : (x.1 : ℤ) < M + 1 := by linarith
    have b2 : (x.2.1 : ℤ) < M + 1 := by linarith
    have b3 : (x.2.2 : ℤ) < M + 1 := by linarith
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨by exact_mod_cast b1, by exact_mod_cast b2, by exact_mod_cast b3⟩

lemma summable_f1G : Summable f1G := by
  choose y hy using fun k ↦ X_pow_dvd_theta k
  apply summable_of_exp_bound (fun x ↦ 2 * x.2 ^ 2 + x.1 ^ 2 + 2 * (x.1 + x.2))
    (fun x ↦ fp 1 2 2 (x.1 + x.2) * Ring.inverse (fp (-1) 4 4 x.1 * fp (-1) 4 4 x.2) * y x.1)
  · intro x; simp only [f1G, f0G]; rw [hy x.1, pow_add, pow_add]; ring
  · intro M
    apply (range (M + 1) ×ˢ range (M + 1)).finite_toSet.subset
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    omega

/-- **Durfee reduction of `N₁`**: `(Q;Q)_∞ N₁(q) = ∑_{k,j} q^{j²+k+j}(-q;q)_{k+j}/((Q;Q)_k(Q;Q)_j)
∑_{m∈ℤ} q^{m²+(k+m)²}`. -/
theorem f1_durfee : HasSum f1G (ip (-1) 4 4 * ∑' x, f1C x) := by
  have hA : HasSum (fun c ↦ (∑' p, pF c p) * (Ring.inverse (fp (-1) 2 2 c) * X ^ (2 * c)))
      (∑' x, f1C x) :=
    summable_f1C.hasSum.prod_fiberwise (fun c ↦ by
      simp only [f1C, f0C, mul_assoc]
      exact (summable_pF c).hasSum.mul_right _)
  have hB : HasSum (fun c ↦ Ring.inverse (fp (-1) 2 2 c) * X ^ (2 * c) *
      ∑ k ∈ range (c + 1), gq c k * Xz (2 * ((c : ℤ) - k) ^ 2) * ∑' m, thT k m)
      (ip (-1) 4 4 * ∑' x, f1C x) := by
    have := hA.mul_left (ip (-1) 4 4)
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
    funext c; rw [← pF_durfee]; ring
  have hC := ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
    summable_f1G.hasSum).sigma (fun n ↦ hasSum_fintype _)
  have e : (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), (f1G ∘
      Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) ⟨n, c⟩) = fun c ↦
      Ring.inverse (fp (-1) 2 2 c) * X ^ (2 * c) *
      ∑ k ∈ range (c + 1), gq c k * Xz (2 * ((c : ℤ) - k) ^ 2) * ∑' m, thT k m := by
    funext n
    simp only [Function.comp, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [Finset.sum_coe_sort (antidiagonal n) f1G, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    simp only [f1G, f0G]
    rw [show k + (n - k) = n by omega]
    unfold gq
    have hX : Xz (2 * ((n : ℤ) - k) ^ 2) = X ^ (2 * (n - k) ^ 2) := by
      have h' : ((n : ℤ) - k) = ((n - k : ℕ) : ℤ) := by omega
      unfold Xz
      rw [h', show (2 * ((n - k : ℕ) : ℤ) ^ 2) = ((2 * (n - k) ^ 2 : ℕ) : ℤ) by push_cast; ring,
        Int.toNat_natCast]
    rw [hX, fp44_split n]
    have hu : fp (-1) 2 2 n * Ring.inverse (fp (-1) 2 2 n) = 1 :=
      Ring.mul_inverse_cancel _ (isUnit_fp _ (by norm_num) _ _)
    linear_combination (-(X ^ (2 * (n - k) ^ 2) * fp 1 2 2 n * X ^ (2 * n) *
      Ring.inverse (fp (-1) 4 4 k * fp (-1) 4 4 (n - k)) * ∑' m, thT k m)) * hu
  rw [e] at hC
  rw [hB.unique hC]
  exact summable_f1G.hasSum

/-! ### The chain form of `W_{2,2}` -/

/-- `W_{2,2}` summand `p^{k²+2j²+2k+2j}(-p²;p²)_{k+j}/((p⁴;p⁴)_k(p⁴;p⁴)_j)`. -/
noncomputable def wTerm22 (q : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (q.1 ^ 2 + 2 * q.2 ^ 2 + 2 * q.1 + 2 * q.2) * fp 1 2 2 (q.1 + q.2) *
    Ring.inverse (fp (-1) 4 4 q.1 * fp (-1) 4 4 q.2)

noncomputable def tW22 (q : ℕ × ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ ((q.1 + q.2.1) ^ 2 + 2 * (q.1 + q.2.2) ^ 2 + 2 * (q.1 + q.2.1) + 2 * (q.1 + q.2.2)) *
    cvW (q.1 + q.2.1) (q.1 + q.2.2) q.1

noncomputable def fW22 (q : ℕ × ℕ) : ℤ⟦X⟧ :=
  (-1) ^ q.1 * X ^ (3 * q.1 ^ 2 + 2 * q.1 + 2 * (q.1 + q.2) ^ 2 + 2 * (q.1 + q.2)) *
    Ring.inverse (fp (-1) 4 4 q.1 * fp 1 3 2 q.1 * fp (-1) 2 2 q.2)

lemma summable_tW22 : Summable tW22 := by
  apply summable_of_exp_bound (fun q ↦ (q.1 + q.2.1) ^ 2 + 2 * (q.1 + q.2.2) ^ 2 +
      2 * (q.1 + q.2.1) + 2 * (q.1 + q.2.2) + 2 * q.1 ^ 2)
    (fun q ↦ (-1) ^ q.1 * Ring.inverse (fp (-1) 2 2 q.1 * fp 1 2 2 q.1 *
      fp (-1) 2 2 (q.1 + q.2.1 - q.1) * fp (-1) 2 2 (q.1 + q.2.2 - q.1)))
  · intro q; unfold tW22 cvW; rw [pow_add]; ring
  · intro m
    apply (range (m + 1) ×ˢ range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    refine ⟨by omega, by omega, by omega⟩

lemma summable_fW22 : Summable fW22 := by
  apply summable_of_exp_bound (fun q ↦ 3 * q.1 ^ 2 + 2 * q.1 + 2 * (q.1 + q.2) ^ 2 + 2 * (q.1 + q.2))
    (fun q ↦ (-1) ^ q.1 * Ring.inverse (fp (-1) 4 4 q.1 * fp 1 3 2 q.1 * fp (-1) 2 2 q.2))
  · intro q; unfold fW22; ring
  · intro m
    apply (range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    refine ⟨by omega, by omega⟩

lemma hasSum_wTerm22 : HasSum wTerm22 (∑' q, tW22 q) := by
  have h1 := (eW.symm.hasSum_iff).mpr summable_tW22.hasSum
  have h2 := h1.sigma (fun p ↦ hasSum_fintype _)
  convert h2 using 1
  funext p
  obtain ⟨k, j⟩ := p
  show wTerm22 (k, j) = ∑ b : ↥(range (min k j + 1)), tW22 ((b : ℕ), k - b, j - b)
  rw [Finset.sum_coe_sort (range (min k j + 1)) (fun i ↦ tW22 (i, k - i, j - i))]
  unfold wTerm22
  rw [mul_assoc, qcv_W, mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  unfold tW22
  simp only
  rw [show i + (k - i) = k by omega, show i + (j - i) = j by omega]

lemma tW22_fiber (i : ℕ) :
    HasSum (fun ab : ℕ × ℕ ↦ tW22 (i, ab)) (ip 1 3 2 * ∑' b, fW22 (i, b)) := by
  set u : ℕ → ℤ⟦X⟧ := fun a ↦ X ^ ((2 * i + 3) * a + 2 * tri a) * Ring.inverse (fp (-1) 2 2 a)
    with hu
  have hU : HasSum u (ip 1 (2 * i + 3) 2) := euler (2 * i + 3) (b := 2) two_pos
  have hV : HasSum (fun b ↦ fW22 (i, b)) (∑' b, fW22 (i, b)) := (summable_fW22.prod_factor i).hasSum
  have hUV : Summable fun ab : ℕ × ℕ ↦ u ab.1 * fW22 (i, ab.2) := by
    apply summable_of_exp_bound (fun ab ↦ (2 * i + 3) * ab.1 + 2 * tri ab.1 +
        (3 * i ^ 2 + 2 * i + 2 * (i + ab.2) ^ 2 + 2 * (i + ab.2)))
      (fun ab ↦ Ring.inverse (fp (-1) 2 2 ab.1) * ((-1) ^ i *
        Ring.inverse (fp (-1) 4 4 i * fp 1 3 2 i * fp (-1) 2 2 ab.2)))
    · intro ab; simp only [hu, fW22]; rw [pow_add]; ring
    · intro m
      apply (range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
      intro ab hab
      simp only [Set.mem_setOf_eq] at hab
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      refine ⟨by nlinarith, by nlinarith⟩
  have hip : ip 1 3 2 = fp 1 3 2 i * ip 1 (2 * i + 3) 2 := by
    rw [ip_eq_fp_mul 1 3 two_pos i, show 3 + 2 * i = 2 * i + 3 by ring]
  convert (hU.mul hV hUV).mul_left (fp 1 3 2 i) using 1
  · funext ab
    obtain ⟨a, b⟩ := ab
    simp only [tW22, cvW, hu, fW22]
    rw [show i + a - i = a by omega, show i + b - i = b by omega, fp44_split]
    have ee : (i + a) ^ 2 + 2 * (i + b) ^ 2 + 2 * (i + a) + 2 * (i + b) + 2 * i ^ 2 =
        (2 * i + 3) * a + 2 * tri a + (3 * i ^ 2 + 2 * i + 2 * (i + b) ^ 2 + 2 * (i + b)) := by
      have := two_mul_tri_add a; rw [sq] at *; nlinarith
    have e : (X : ℤ⟦X⟧) ^ ((i + a) ^ 2 + 2 * (i + b) ^ 2 + 2 * (i + a) + 2 * (i + b)) * X ^ (2 * i ^ 2) =
        X ^ ((2 * i + 3) * a + 2 * tri a) * X ^ (3 * i ^ 2 + 2 * i + 2 * (i + b) ^ 2 + 2 * (i + b)) := by
      rw [← pow_add, ← pow_add, ee]
    have hf : IsUnit (fp 1 3 2 i) := isUnit_fp _ (by norm_num) _ _
    have hfi : fp 1 3 2 i * Ring.inverse (fp 1 3 2 i) = 1 := Ring.mul_inverse_cancel _ hf
    simp only [Ring.mul_inverse_rev]
    linear_combination ((-1) ^ i * Ring.inverse (fp (-1) 2 2 b) * Ring.inverse (fp (-1) 2 2 a) *
      Ring.inverse (fp 1 2 2 i) * Ring.inverse (fp (-1) 2 2 i)) * e -
      ((-1) ^ i * Ring.inverse (fp (-1) 2 2 b) * Ring.inverse (fp (-1) 2 2 a) *
        Ring.inverse (fp 1 2 2 i) * Ring.inverse (fp (-1) 2 2 i) *
        X ^ ((2 * i + 3) * a + 2 * tri a) * X ^ (3 * i ^ 2 + 2 * i + 2 * (i + b) ^ 2 + 2 * (i + b))) * hfi
  · rw [hip]; ring

lemma qpo_negX3 (k : ℕ) : qpo (X ^ 2) (-X ^ 3) k = fp 1 3 2 k := by
  unfold qpo fp; exact prod_congr rfl fun i _ ↦ by ring

/-- **`W_{2,2}`** (preprint Theorem `thm:W`): `W_{2,2} = (-p;p²)_∞ (p,p⁸,p⁹;p⁹)_∞/(p²;p²)_∞`. -/
theorem W22_product :
    HasSum wTerm22 (ip 1 1 2 * (ip (-1) 1 9 * ip (-1) 8 9 * ip (-1) 9 9 * Ring.inverse (ip (-1) 2 2))) := by
  have h1 : HasSum (fun i ↦ ip 1 3 2 * ∑' b, fW22 (i, b)) (∑' q, tW22 q) := by
    have hsum : Summable (fun q : ℕ × (ℕ × ℕ) ↦ tW22 q) := summable_tW22
    exact hsum.hasSum.prod_fiberwise tW22_fiber
  have h2 : HasSum (fun i ↦ ip 1 3 2 * ∑' b, fW22 (i, b)) (ip 1 3 2 * ∑' q, fW22 q) :=
    (summable_fW22.hasSum.prod_fiberwise (fun i ↦ (summable_fW22.prod_factor i).hasSum)).mul_left _
  have h3 : HasSum (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fW22 c) (∑' q, fW22 q) :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      summable_fW22.hasSum).sigma (fun n ↦ hasSum_fintype _)
  have h4 := b3t1_W22_doubleSum
  have e : (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fW22 c) = fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (2 * n + 2 * n ^ 2) *
      ∑ k ∈ range (n + 1), X ^ (2 * k + 2 * k ^ 2) * betaP3 X k * Ring.inverse (fp (-1) 2 2 (n - k)) := by
    funext n
    rw [Finset.sum_coe_sort (antidiagonal n) fW22, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    simp only [fW22, betaP3, qpo_negX3]
    rw [show k + (n - k) = n by omega]
    simp only [Ring.mul_inverse_rev]
    rw [show (X : ℤ⟦X⟧) ^ (3 * k ^ 2 + 2 * k + 2 * n ^ 2 + 2 * n) =
      X ^ (2 * n + 2 * n ^ 2) * X ^ (2 * k + 2 * k ^ 2) * X ^ (k ^ 2) by ring]
    ring
  rw [e] at h3
  have hv := h3.unique h4
  have hW := hasSum_wTerm22
  rw [h1.unique h2, hv] at hW
  convert hW using 1
  have hip1 : ip 1 1 2 = (1 + X) * ip 1 3 2 := by rw [ip_eq_mul 1 1 two_pos]; ring
  have hip2 : ip (-1) 2 2 = (1 - X) * (1 + X) * ip (-1) (2 + 2) 2 := by
    rw [ip_eq_mul (-1) 2 two_pos]; ring
  have u2 : IsUnit (1 + X : ℤ⟦X⟧) := by simpa using isUnit_one_add_X_pow' (e := 1) one_pos
  have hu2 : (1 + X : ℤ⟦X⟧) * Ring.inverse (1 + X) = 1 := Ring.mul_inverse_cancel _ u2
  rw [hip1, hip2, Ring.mul_inverse_rev, Ring.mul_inverse_rev]
  linear_combination (ip 1 3 2 * (ip (-1) 1 9 * ip (-1) 8 9 * ip (-1) 9 9) *
    Ring.inverse (ip (-1) (2 + 2) 2) * Ring.inverse (1 - X)) * hu2

/-! ### Assembly -/

lemma rescale_even_pow (n : ℕ) : rescale (-1 : ℤ) (X ^ (2 * n) : ℤ⟦X⟧) = X ^ (2 * n) := by
  rw [rescale_X_pow, (even_two_mul n).neg_one_pow, one_mul]

/-- **(B₃,T₁), `B = (0,0,1)`**, in `ip`-form: `2 (p⁴;p⁴)_∞ N₁(p²) = G₁(p) + G₁(-p)`. -/
theorem b3t1_N1_ip :
    2 * (ip (-1) 4 4 * ∑' x, f1C x) =
      ip 1 1 2 ^ 3 * (ip (-1) 1 9 * ip (-1) 8 9 * ip (-1) 9 9) +
        rescale (-1 : ℤ) (ip 1 1 2 ^ 3 * (ip (-1) 1 9 * ip (-1) 8 9 * ip (-1) 9 9)) := by
  set Th := ip (-1) 1 9 * ip (-1) 8 9 * ip (-1) 9 9
  set Wv := ip 1 1 2 * (Th * Ring.inverse (ip (-1) 2 2)) with hWv
  have hR : ∀ x : ℕ × ℕ, rescale (-1 : ℤ) (rKJ x * X ^ (2 * (x.1 + x.2))) =
      rKJ x * X ^ (2 * (x.1 + x.2)) := fun x ↦ by rw [map_mul, rescale_rKJ, rescale_even_pow]
  have hW : HasSum (fun x : ℕ × ℕ ↦ X ^ (x.1 ^ 2) * (rKJ x * X ^ (2 * (x.1 + x.2)))) Wv := by
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp W22_product
    funext x; unfold wTerm22 rKJ; ring
  have hF : HasSum (fun x : ℕ × ℕ ↦ (rKJ x * X ^ (2 * (x.1 + x.2))) * ∑' m, thT x.1 m)
      (ip (-1) 4 4 * ∑' x, f1C x) := by
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp f1_durfee
    funext x; unfold f1G; rw [f0G_eq]; ring
  rw [even_assembly hR hW hF]
  have hphi : phiS = ip 1 1 2 * ip 1 1 2 * ip (-1) 2 2 := gauss_phi.symm
  have hG : Wv * phiS = ip 1 1 2 ^ 3 * Th := by
    rw [hphi, hWv]
    have hu : ip (-1) 2 2 * Ring.inverse (ip (-1) 2 2) = 1 :=
      Ring.mul_inverse_cancel _ (isUnit_ip _ (by norm_num) (by norm_num))
    linear_combination (ip 1 1 2 ^ 3 * Th) * hu
  rw [hG]

/-- **(B₃,T₁), `B = (0,0,1)`** (preprint Theorem `thm:B3T1`, `N₁`), explicit form. With `p = X`:
`2 (p⁴;p⁴)_∞ ∑_{n∈ℕ³} p^{2(2n₁²+2n₂²+n₃²-2n₁n₂-2n₂n₃+n₃)}/((p⁴;p⁴)_{n₁}(p⁴;p⁴)_{n₂}(p²;p²)_{n₃})
  = G₁(p) + G₁(-p)`, `G₁(p) = (-p;p²)_∞³ (p,p⁸,p⁹;p⁹)_∞`. -/
theorem b3t1_N1 :
    2 * ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (4 + 4 * i))) * ∑' n : ℕ × ℕ × ℕ,
        (X : ℤ⟦X⟧) ^ (2 * (2 * (n.1 : ℤ) ^ 2 + 2 * (n.2.1 : ℤ) ^ 2 + (n.2.2 : ℤ) ^ 2 -
          2 * n.1 * n.2.1 - 2 * n.2.1 * n.2.2 + n.2.2)).toNat *
        Ring.inverse ((∏ i ∈ range n.1, (1 - X ^ (4 * (i + 1)))) *
          (∏ i ∈ range n.2.1, (1 - X ^ (4 * (i + 1)))) * (∏ i ∈ range n.2.2, (1 - X ^ (2 * (i + 1))))))
      = (∏' i, (1 + (X : ℤ⟦X⟧) ^ (1 + 2 * i))) ^ 3 * ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (1 + 9 * i))) *
          (∏' i, (1 - (X : ℤ⟦X⟧) ^ (8 + 9 * i))) * (∏' i, (1 - (X : ℤ⟦X⟧) ^ (9 + 9 * i)))) +
        rescale (-1 : ℤ) ((∏' i, (1 + (X : ℤ⟦X⟧) ^ (1 + 2 * i))) ^ 3 *
          ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (1 + 9 * i))) * (∏' i, (1 - (X : ℤ⟦X⟧) ^ (8 + 9 * i))) *
            (∏' i, (1 - (X : ℤ⟦X⟧) ^ (9 + 9 * i))))) := by
  simp only [← ip_one_eq_tprod', ← ip_neg_one_eq_tprod']
  rw [← b3t1_N1_ip]
  congr 2
  let e : ℕ × ℕ × ℕ ≃ ℕ × ℕ × ℕ :=
    { toFun := fun n ↦ (n.2.2, n.1, n.2.1), invFun := fun x ↦ (x.2.1, x.2.2, x.1),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← e.tsum_eq f1C]
  congr 1
  funext n
  obtain ⟨n1, n2, n3⟩ := n
  simp only [e, Equiv.coe_fn_mk, f1C, f0C, pF, Xz]
  rw [fp_neg_one_eq 4, fp_neg_one_eq 4, fp_neg_one_eq 2]
  have h0 : 0 ≤ 2 * ((n1 : ℤ) ^ 2 + ((n1 : ℤ) - n2) ^ 2 + ((n2 : ℤ) - n3) ^ 2) := by positivity
  have ex : (2 * (2 * (n1 : ℤ) ^ 2 + 2 * (n2 : ℤ) ^ 2 + (n3 : ℤ) ^ 2 - 2 * n1 * n2 - 2 * n2 * n3 +
      n3)).toNat = (2 * ((n1 : ℤ) ^ 2 + ((n1 : ℤ) - n2) ^ 2 + ((n2 : ℤ) - n3) ^ 2)).toNat + 2 * n3 := by
    have : 2 * (2 * (n1 : ℤ) ^ 2 + 2 * (n2 : ℤ) ^ 2 + (n3 : ℤ) ^ 2 - 2 * n1 * n2 - 2 * n2 * n3 + n3) =
        2 * ((n1 : ℤ) ^ 2 + ((n1 : ℤ) - n2) ^ 2 + ((n2 : ℤ) - n3) ^ 2) + ((2 * n3 : ℕ) : ℤ) := by
      push_cast; ring
    rw [this]; omega
  rw [ex, pow_add, Ring.mul_inverse_rev ((∏ i ∈ range n1, (1 - (X : ℤ⟦X⟧) ^ (4 * (i + 1)))) *
    ∏ i ∈ range n2, (1 - (X : ℤ⟦X⟧) ^ (4 * (i + 1))))]
  ring

end QSeries
end Ramanujan
