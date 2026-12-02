import B3T1N1

/-!
# (B3,T1), `B = (2,-2,1)` (the companion `N₂`, preprint `thm:B3T1`)

With `p = X`, `q = p²`, `G₂(p) = (-p;p²)³_∞ (p²,p⁷,p⁹;p⁹)_∞` and
`N₂(q) = ∑_{n∈ℕ³} q^{2n₁²+2n₂²+n₃²-2n₁n₂-2n₂n₃+2n₁-2n₂+n₃}/((q²;q²)_{n₁}(q²;q²)_{n₂}(q;q)_{n₃})`:
`2p (p⁴;p⁴)_∞ N₂(p²) = G₂(p) - G₂(-p)` (`b3t1_N2`), i.e. `N₂(q)` is `p⁻¹` times the odd part of
`G₂(p)/(p⁴;p⁴)_∞`.

Proof: the Durfee reduction with the linear term `Q^{n₁-n₂}` (it shifts the theta index:
`∑_m q^{(m+1)²+(k+m)²} = ∑_m q^{m²+(k-1+m)²}`), the chain form of `W_{0,2}`
(`W02_product`, from `b3t1_W02_doubleSum`), and an odd-part assembly.
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

/-! ### The shifted theta sum -/

/-- `q^{(m+1)² + (k+m)²}`. -/
noncomputable def thT2 (k : ℕ) (m : ℤ) : ℤ⟦X⟧ := Xz (2 * ((m + 1) ^ 2 + ((k : ℤ) + m) ^ 2))

lemma summable_thT2 (k : ℕ) : Summable (thT2 k) := by
  apply summable_of_exp_bound (fun m ↦ (2 * ((m + 1) ^ 2 + ((k : ℤ) + m) ^ 2)).toNat) (fun _ ↦ 1)
  · intro m; simp [thT2, Xz]
  · intro M
    apply (Finset.Icc (-(M + 1 : ℤ)) M).finite_toSet.subset
    intro m hm
    simp only [Set.mem_setOf_eq] at hm
    simp only [coe_Icc, Set.mem_Icc]
    have hE := Int.toNat_le.mp hm
    have h1 : (m + 1) ^ 2 ≤ 2 * ((m + 1) ^ 2 + ((k : ℤ) + m) ^ 2) := by nlinarith [sq_nonneg ((k : ℤ) + m)]
    constructor <;> nlinarith

/-- `2 q^k ∑_m q^{(m+1)²+(k+m)²} = p^{k²+1}(φ(p) - (-1)^k φ(-p))`. -/
lemma two_theta2 (k : ℕ) :
    X ^ (2 * k) * (2 * ∑' m, thT2 k m) = X ^ (k ^ 2 + 1) * (phiS - (-1) ^ k * rescale (-1 : ℤ) phiS) := by
  rcases k with _ | k
  · have e : thT2 0 = thT 1 := by
      funext m; unfold thT2 thT; congr 1; push_cast; ring
    rw [e, two_theta 1]
    ring
  · have e : ∑' m, thT2 (k + 1) m = ∑' m, thT k m := by
      rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (thT k)]
      congr 1; funext m
      unfold thT2 thT
      simp only [Equiv.coe_addRight]
      congr 1; push_cast; ring
    rw [e, two_theta k]
    ring

/-! ### Durfee reduction with the linear term -/

/-- `q^{n₁² + (n₁-n₂+1)² + (n₂-c)²}/((Q;Q)_{n₁}(Q;Q)_{n₂})`. -/
noncomputable def pF2 (c : ℕ) (p : ℕ × ℕ) : ℤ⟦X⟧ :=
  Xz (2 * ((p.1 : ℤ) ^ 2 + ((p.1 : ℤ) - p.2 + 1) ^ 2 + ((p.2 : ℤ) - c) ^ 2)) *
    Ring.inverse (fp (-1) 4 4 p.1 * fp (-1) 4 4 p.2)

noncomputable def gZ2 (c : ℕ) (x : ℤ × ℕ) : ℤ⟦X⟧ := Xz (2 * (x.1 + 1) ^ 2) * gt x.1 c x.2

lemma gZ2_comp (c : ℕ) : gZ2 c ∘ ιD = pF2 c := by
  funext p
  obtain ⟨n1, n2⟩ := p
  change gZ2 c ((n1 : ℤ) - n2, n2) = _
  unfold gZ2 gt pF2
  rw [if_pos (by omega), show ((n2 : ℤ) + ((n1 : ℤ) - n2)).toNat = n1 by omega,
    ← mul_assoc, ← Xz_add (by positivity) (by positivity), mul_comm (fp (-1) 4 4 n2)]
  congr 2; ring

lemma gZ2_out (c : ℕ) (x : ℤ × ℕ) (hx : x ∉ Set.range ιD) : gZ2 c x = 0 := by
  obtain ⟨m, n⟩ := x
  unfold gZ2 gt
  rw [if_neg, mul_zero]
  intro h
  apply hx
  refine ⟨(((n : ℤ) + m).toNat, n), ?_⟩
  show (((((n : ℤ) + m).toNat : ℕ) : ℤ) - n, n) = (m, n)
  rw [Int.toNat_of_nonneg h]
  simp

lemma summable_pF2 (c : ℕ) : Summable (pF2 c) := by
  apply summable_of_exp_bound
    (fun p ↦ (2 * ((p.1 : ℤ) ^ 2 + ((p.1 : ℤ) - p.2 + 1) ^ 2 + ((p.2 : ℤ) - c) ^ 2)).toNat)
    (fun p ↦ Ring.inverse (fp (-1) 4 4 p.1 * fp (-1) 4 4 p.2))
  · intro p; rfl
  · intro M
    apply (range (2 * M + 2) ×ˢ range (2 * M + 2)).finite_toSet.subset
    intro p hp
    have hE := Int.toNat_le.mp hp
    have h1 := sq_nonneg ((p.1 : ℤ) - p.2 + 1)
    have h3 : (p.1 : ℤ) ≤ (p.1 : ℤ) ^ 2 := by nlinarith
    have h4 : (p.2 : ℤ) - p.1 - 1 ≤ ((p.1 : ℤ) - p.2 + 1) ^ 2 := by nlinarith
    have h5 := sq_nonneg ((p.2 : ℤ) - c)
    have h6 := sq_nonneg (p.1 : ℤ)
    have b1 : (p.1 : ℤ) < 2 * M + 2 := by linarith
    have b2 : (p.2 : ℤ) < 2 * M + 2 := by linarith
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨by exact_mod_cast b1, by exact_mod_cast b2⟩

lemma pF2_durfee (c : ℕ) :
    ip (-1) 4 4 * ∑' p, pF2 c p =
      ∑ k ∈ range (c + 1), gq c k * Xz (2 * ((c : ℤ) - k) ^ 2) * ∑' m, thT2 k m := by
  have h1 : HasSum (gZ2 c) (∑' p, pF2 c p) := by
    rw [← ιD_inj.hasSum_iff (gZ2_out c), gZ2_comp]; exact (summable_pF2 c).hasSum
  have hf : ∀ m : ℤ, HasSum (fun n ↦ gZ2 c (m, n)) (Xz (2 * (m + 1) ^ 2) * gD m c) := fun m ↦ by
    simp only [gZ2]; exact (summable_gt m c).hasSum.mul_left (Xz (2 * (m + 1) ^ 2))
  have h2 : HasSum (fun m : ℤ ↦ Xz (2 * (m + 1) ^ 2) * gD m c) (∑' p, pF2 c p) := h1.prod_fiberwise hf
  have h3 : HasSum (fun m : ℤ ↦ Xz (2 * (m + 1) ^ 2) * hq m c) (ip (-1) 4 4 * ∑' p, pF2 c p) := by
    have := h2.mul_left (ip (-1) 4 4)
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
    funext m; rw [← durfee_general]; ring
  have h4 : HasSum (fun m : ℤ ↦ ∑ k ∈ range (c + 1),
      gq c k * Xz (2 * ((c : ℤ) - k) ^ 2) * thT2 k m)
      (∑ k ∈ range (c + 1), gq c k * Xz (2 * ((c : ℤ) - k) ^ 2) * ∑' m, thT2 k m) :=
    hasSum_sum (fun k _ ↦ (summable_thT2 k).hasSum.mul_left _)
  refine h3.unique ((congrArg (fun f ↦ HasSum f _) ?_).mp h4)
  funext m
  unfold hq
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  unfold thT2
  have e : Xz (2 * ((c : ℤ) - k) ^ 2) * Xz (2 * ((m + 1) ^ 2 + ((k : ℤ) + m) ^ 2)) =
      Xz (2 * (m + 1) ^ 2) * Xz (2 * (((c : ℤ) - k) ^ 2 + ((k : ℤ) + m) ^ 2)) := by
    rw [← Xz_add (by positivity) (by positivity), ← Xz_add (by positivity) (by positivity)]
    congr 1; ring
  linear_combination gq c k * e

/-- `q · (N₂ summand)`, indexed by `(n₃, (n₁, n₂))`. -/
noncomputable def f2C (x : ℕ × ℕ × ℕ) : ℤ⟦X⟧ :=
  pF2 x.1 x.2 * Ring.inverse (fp (-1) 2 2 x.1) * X ^ (2 * x.1)

lemma summable_f2C : Summable f2C := by
  apply summable_of_exp_bound
    (fun x ↦ (2 * ((x.2.1 : ℤ) ^ 2 + ((x.2.1 : ℤ) - x.2.2 + 1) ^ 2 + ((x.2.2 : ℤ) - x.1) ^ 2)).toNat +
      2 * x.1)
    (fun x ↦ Ring.inverse (fp (-1) 4 4 x.2.1 * fp (-1) 4 4 x.2.2) * Ring.inverse (fp (-1) 2 2 x.1))
  · intro x; simp only [f2C, pF2, Xz]; rw [pow_add]; ring
  · intro M
    apply (range (2 * M + 2) ×ˢ range (2 * M + 2) ×ˢ range (2 * M + 2)).finite_toSet.subset
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    have hE : 2 * ((x.2.1 : ℤ) ^ 2 + ((x.2.1 : ℤ) - x.2.2 + 1) ^ 2 + ((x.2.2 : ℤ) - x.1) ^ 2) ≤ M := by
      omega
    have h3 : (x.1 : ℤ) ≤ M := by omega
    have a1 : (x.2.1 : ℤ) ≤ (x.2.1 : ℤ) ^ 2 := by nlinarith
    have a2 : (x.2.2 : ℤ) - x.2.1 - 1 ≤ ((x.2.1 : ℤ) - x.2.2 + 1) ^ 2 := by nlinarith
    have s1 := sq_nonneg ((x.2.1 : ℤ) - x.2.2 + 1)
    have s2 := sq_nonneg ((x.2.2 : ℤ) - x.1)
    have s3 := sq_nonneg (x.2.1 : ℤ)
    have b1 : (x.1 : ℤ) < 2 * M + 2 := by linarith
    have b2 : (x.2.1 : ℤ) < 2 * M + 2 := by linarith
    have b3 : (x.2.2 : ℤ) < 2 * M + 2 := by linarith
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨by exact_mod_cast b1, by exact_mod_cast b2, by exact_mod_cast b3⟩

/-- The `(k, j)` family of `q N₂`. -/
noncomputable def f2G (x : ℕ × ℕ) : ℤ⟦X⟧ := rKJ x * X ^ (2 * (x.1 + x.2)) * ∑' m, thT2 x.1 m

lemma summable_f2G : Summable f2G := by
  apply summable_of_exp_bound (fun x ↦ 2 * x.2 ^ 2 + 2 * (x.1 + x.2))
    (fun x ↦ fp 1 2 2 (x.1 + x.2) * Ring.inverse (fp (-1) 4 4 x.1 * fp (-1) 4 4 x.2) *
      ∑' m, thT2 x.1 m)
  · intro x; simp only [f2G, rKJ]; rw [pow_add]; ring
  · intro M
    apply (range (M + 1) ×ˢ range (M + 1)).finite_toSet.subset
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    omega

theorem f2_durfee : HasSum f2G (ip (-1) 4 4 * ∑' x, f2C x) := by
  have hA : HasSum (fun c ↦ (∑' p, pF2 c p) * (Ring.inverse (fp (-1) 2 2 c) * X ^ (2 * c)))
      (∑' x, f2C x) :=
    summable_f2C.hasSum.prod_fiberwise (fun c ↦ by
      simp only [f2C, mul_assoc]
      exact (summable_pF2 c).hasSum.mul_right _)
  have hB : HasSum (fun c ↦ Ring.inverse (fp (-1) 2 2 c) * X ^ (2 * c) *
      ∑ k ∈ range (c + 1), gq c k * Xz (2 * ((c : ℤ) - k) ^ 2) * ∑' m, thT2 k m)
      (ip (-1) 4 4 * ∑' x, f2C x) := by
    have := hA.mul_left (ip (-1) 4 4)
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
    funext c; rw [← pF2_durfee]; ring
  have hC := ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
    summable_f2G.hasSum).sigma (fun n ↦ hasSum_fintype _)
  have e : (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), (f2G ∘
      Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) ⟨n, c⟩) = fun c ↦
      Ring.inverse (fp (-1) 2 2 c) * X ^ (2 * c) *
      ∑ k ∈ range (c + 1), gq c k * Xz (2 * ((c : ℤ) - k) ^ 2) * ∑' m, thT2 k m := by
    funext n
    simp only [Function.comp, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [Finset.sum_coe_sort (antidiagonal n) f2G, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    simp only [f2G, rKJ]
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
      Ring.inverse (fp (-1) 4 4 k * fp (-1) 4 4 (n - k)) * ∑' m, thT2 k m)) * hu
  rw [e] at hC
  rw [hB.unique hC]
  exact summable_f2G.hasSum

/-! ### The chain form of `W_{0,2}` -/

/-- `W_{0,2}` summand `p^{k²+2j²+2j}(-p²;p²)_{k+j}/((p⁴;p⁴)_k(p⁴;p⁴)_j)`. -/
noncomputable def wTerm02 (q : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (q.1 ^ 2 + 2 * q.2 ^ 2 + 2 * q.2) * fp 1 2 2 (q.1 + q.2) *
    Ring.inverse (fp (-1) 4 4 q.1 * fp (-1) 4 4 q.2)

noncomputable def tW02 (q : ℕ × ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ ((q.1 + q.2.1) ^ 2 + 2 * (q.1 + q.2.2) ^ 2 + 2 * (q.1 + q.2.2)) *
    cvW (q.1 + q.2.1) (q.1 + q.2.2) q.1

noncomputable def fW02 (q : ℕ × ℕ) : ℤ⟦X⟧ :=
  (-1) ^ q.1 * X ^ (3 * q.1 ^ 2 + 2 * (q.1 + q.2) ^ 2 + 2 * (q.1 + q.2)) *
    Ring.inverse (fp (-1) 4 4 q.1 * fp 1 1 2 q.1 * fp (-1) 2 2 q.2)

lemma summable_tW02 : Summable tW02 := by
  apply summable_of_exp_bound (fun q ↦ (q.1 + q.2.1) ^ 2 + 2 * (q.1 + q.2.2) ^ 2 +
      2 * (q.1 + q.2.2) + 2 * q.1 ^ 2)
    (fun q ↦ (-1) ^ q.1 * Ring.inverse (fp (-1) 2 2 q.1 * fp 1 2 2 q.1 *
      fp (-1) 2 2 (q.1 + q.2.1 - q.1) * fp (-1) 2 2 (q.1 + q.2.2 - q.1)))
  · intro q; unfold tW02 cvW; rw [pow_add]; ring
  · intro m
    apply (range (m + 1) ×ˢ range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    have h1 := Nat.le_self_pow (n := 2) (by norm_num) (q.1 + q.2.1)
    refine ⟨by omega, by omega, by omega⟩

lemma summable_fW02 : Summable fW02 := by
  apply summable_of_exp_bound (fun q ↦ 3 * q.1 ^ 2 + 2 * (q.1 + q.2) ^ 2 + 2 * (q.1 + q.2))
    (fun q ↦ (-1) ^ q.1 * Ring.inverse (fp (-1) 4 4 q.1 * fp 1 1 2 q.1 * fp (-1) 2 2 q.2))
  · intro q; unfold fW02; ring
  · intro m
    apply (range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    refine ⟨by omega, by omega⟩

lemma hasSum_wTerm02 : HasSum wTerm02 (∑' q, tW02 q) := by
  have h1 := (eW.symm.hasSum_iff).mpr summable_tW02.hasSum
  have h2 := h1.sigma (fun p ↦ hasSum_fintype _)
  convert h2 using 1
  funext p
  obtain ⟨k, j⟩ := p
  show wTerm02 (k, j) = ∑ b : ↥(range (min k j + 1)), tW02 ((b : ℕ), k - b, j - b)
  rw [Finset.sum_coe_sort (range (min k j + 1)) (fun i ↦ tW02 (i, k - i, j - i))]
  unfold wTerm02
  rw [mul_assoc, qcv_W, mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  unfold tW02
  simp only
  rw [show i + (k - i) = k by omega, show i + (j - i) = j by omega]

lemma tW02_fiber (i : ℕ) :
    HasSum (fun ab : ℕ × ℕ ↦ tW02 (i, ab)) (ip 1 1 2 * ∑' b, fW02 (i, b)) := by
  set u : ℕ → ℤ⟦X⟧ := fun a ↦ X ^ ((2 * i + 1) * a + 2 * tri a) * Ring.inverse (fp (-1) 2 2 a)
    with hu
  have hU : HasSum u (ip 1 (2 * i + 1) 2) := euler (2 * i + 1) (b := 2) two_pos
  have hV : HasSum (fun b ↦ fW02 (i, b)) (∑' b, fW02 (i, b)) := (summable_fW02.prod_factor i).hasSum
  have hUV : Summable fun ab : ℕ × ℕ ↦ u ab.1 * fW02 (i, ab.2) := by
    apply summable_of_exp_bound (fun ab ↦ (2 * i + 1) * ab.1 + 2 * tri ab.1 +
        (3 * i ^ 2 + 2 * (i + ab.2) ^ 2 + 2 * (i + ab.2)))
      (fun ab ↦ Ring.inverse (fp (-1) 2 2 ab.1) * ((-1) ^ i *
        Ring.inverse (fp (-1) 4 4 i * fp 1 1 2 i * fp (-1) 2 2 ab.2)))
    · intro ab; simp only [hu, fW02]; rw [pow_add]; ring
    · intro m
      apply (range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
      intro ab hab
      simp only [Set.mem_setOf_eq] at hab
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      refine ⟨by nlinarith, by nlinarith⟩
  have hip : ip 1 1 2 = fp 1 1 2 i * ip 1 (2 * i + 1) 2 := by
    rw [ip_eq_fp_mul 1 1 two_pos i, show 1 + 2 * i = 2 * i + 1 by ring]
  convert (hU.mul hV hUV).mul_left (fp 1 1 2 i) using 1
  · funext ab
    obtain ⟨a, b⟩ := ab
    simp only [tW02, cvW, hu, fW02]
    rw [show i + a - i = a by omega, show i + b - i = b by omega, fp44_split]
    have ee : (i + a) ^ 2 + 2 * (i + b) ^ 2 + 2 * (i + b) + 2 * i ^ 2 =
        (2 * i + 1) * a + 2 * tri a + (3 * i ^ 2 + 2 * (i + b) ^ 2 + 2 * (i + b)) := by
      have := two_mul_tri_add a; rw [sq] at *; nlinarith
    have e : (X : ℤ⟦X⟧) ^ ((i + a) ^ 2 + 2 * (i + b) ^ 2 + 2 * (i + b)) * X ^ (2 * i ^ 2) =
        X ^ ((2 * i + 1) * a + 2 * tri a) * X ^ (3 * i ^ 2 + 2 * (i + b) ^ 2 + 2 * (i + b)) := by
      rw [← pow_add, ← pow_add, ee]
    have hf : IsUnit (fp 1 1 2 i) := isUnit_fp _ one_pos _ _
    have hfi : fp 1 1 2 i * Ring.inverse (fp 1 1 2 i) = 1 := Ring.mul_inverse_cancel _ hf
    simp only [Ring.mul_inverse_rev]
    linear_combination ((-1) ^ i * Ring.inverse (fp (-1) 2 2 b) * Ring.inverse (fp (-1) 2 2 a) *
      Ring.inverse (fp 1 2 2 i) * Ring.inverse (fp (-1) 2 2 i)) * e -
      ((-1) ^ i * Ring.inverse (fp (-1) 2 2 b) * Ring.inverse (fp (-1) 2 2 a) *
        Ring.inverse (fp 1 2 2 i) * Ring.inverse (fp (-1) 2 2 i) *
        X ^ ((2 * i + 1) * a + 2 * tri a) * X ^ (3 * i ^ 2 + 2 * (i + b) ^ 2 + 2 * (i + b))) * hfi
  · rw [hip]; ring

/-- **`W_{0,2}`** (preprint Theorem `thm:W`): `W_{0,2} = (-p;p²)_∞ (p²,p⁷,p⁹;p⁹)_∞/(p²;p²)_∞`. -/
theorem W02_product :
    HasSum wTerm02 (ip 1 1 2 * (ip (-1) 2 9 * ip (-1) 7 9 * ip (-1) 9 9 * Ring.inverse (ip (-1) 2 2))) := by
  have h1 : HasSum (fun i ↦ ip 1 1 2 * ∑' b, fW02 (i, b)) (∑' q, tW02 q) := by
    have hsum : Summable (fun q : ℕ × (ℕ × ℕ) ↦ tW02 q) := summable_tW02
    exact hsum.hasSum.prod_fiberwise tW02_fiber
  have h2 : HasSum (fun i ↦ ip 1 1 2 * ∑' b, fW02 (i, b)) (ip 1 1 2 * ∑' q, fW02 q) :=
    (summable_fW02.hasSum.prod_fiberwise (fun i ↦ (summable_fW02.prod_factor i).hasSum)).mul_left _
  have h3 : HasSum (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fW02 c) (∑' q, fW02 q) :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      summable_fW02.hasSum).sigma (fun n ↦ hasSum_fintype _)
  have h4 := b3t1_W02_doubleSum
  have e : (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fW02 c) = fun n : ℕ ↦
      (X : ℤ⟦X⟧) ^ ((0 + 2) * n + 2 * n ^ 2) *
      ∑ k ∈ range (n + 1), X ^ ((0 + 2) * k + 2 * 2 * tri k) * betaP2 X k *
        Ring.inverse (fp (-1) 2 2 (n - k)) := by
    funext n
    rw [Finset.sum_coe_sort (antidiagonal n) fW02, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    simp only [fW02, betaP2, qpo_negX]
    rw [show k + (n - k) = n by omega]
    simp only [Ring.mul_inverse_rev]
    have ee : 3 * k ^ 2 + 2 * n ^ 2 + 2 * n = (0 + 2) * n + 2 * n ^ 2 + ((0 + 2) * k + 2 * 2 * tri k) +
        k ^ 2 := by
      have := two_mul_tri_add k; rw [sq] at *; nlinarith
    rw [ee, pow_add, pow_add]
    ring
  rw [e] at h3
  have hv := h3.unique h4
  have hW := hasSum_wTerm02
  rw [h1.unique h2, hv] at hW
  convert hW using 1
  have hip2 : ip (-1) 2 2 = (1 - X ^ (0 + 2)) * ip (-1) (0 + 2 + 2) 2 := by
    rw [ip_eq_mul (-1) 2 two_pos]; ring
  rw [hip2, Ring.mul_inverse_rev]
  ring

/-! ### Assembly -/

/-- Odd-part assembly with the shifted theta sum. -/
lemma odd_assembly {R : ℕ × ℕ → ℤ⟦X⟧} (hR : ∀ x, rescale (-1 : ℤ) (R x) = R x) {Wv F : ℤ⟦X⟧}
    (hW : HasSum (fun x ↦ X ^ (x.1 ^ 2) * R x) Wv)
    (hF : HasSum (fun x ↦ R x * (X ^ (2 * x.1) * ∑' m, thT2 x.1 m)) F) :
    2 * F = X * (Wv * phiS - rescale (-1 : ℤ) (Wv * phiS)) := by
  have hrW := hasSum_rescale hW (-1)
  have H := ((hW.mul_right phiS).sub (hrW.mul_right (rescale (-1 : ℤ) phiS))).mul_left X
  have e : (fun x : ℕ × ℕ ↦ X * (X ^ (x.1 ^ 2) * R x * phiS -
      rescale (-1 : ℤ) (X ^ (x.1 ^ 2) * R x) * rescale (-1 : ℤ) phiS)) =
      fun x ↦ 2 * (R x * (X ^ (2 * x.1) * ∑' m, thT2 x.1 m)) := by
    funext x
    rw [map_mul, hR, rescale_X_pow, neg_one_pow_sq]
    have h := two_theta2 x.1
    rw [pow_succ] at h
    linear_combination (-R x) * h
  rw [e] at H
  rw [(hF.mul_left 2).unique H, ← map_mul]

/-- **(B₃,T₁), `B = (2,-2,1)`**, in `ip`-form: `2 (p⁴;p⁴)_∞ · q N₂(q) = p (G₂(p) - G₂(-p))`. -/
theorem b3t1_N2_ip :
    2 * (ip (-1) 4 4 * ∑' x, f2C x) =
      X * (ip 1 1 2 ^ 3 * (ip (-1) 2 9 * ip (-1) 7 9 * ip (-1) 9 9) -
        rescale (-1 : ℤ) (ip 1 1 2 ^ 3 * (ip (-1) 2 9 * ip (-1) 7 9 * ip (-1) 9 9))) := by
  set Th := ip (-1) 2 9 * ip (-1) 7 9 * ip (-1) 9 9
  set Wv := ip 1 1 2 * (Th * Ring.inverse (ip (-1) 2 2)) with hWv
  have hR : ∀ x : ℕ × ℕ, rescale (-1 : ℤ) (rKJ x * X ^ (2 * x.2)) = rKJ x * X ^ (2 * x.2) :=
    fun x ↦ by rw [map_mul, rescale_rKJ, rescale_even_pow]
  have hW : HasSum (fun x : ℕ × ℕ ↦ X ^ (x.1 ^ 2) * (rKJ x * X ^ (2 * x.2))) Wv := by
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp W02_product
    funext x; unfold wTerm02 rKJ; ring
  have hF : HasSum (fun x : ℕ × ℕ ↦ (rKJ x * X ^ (2 * x.2)) * (X ^ (2 * x.1) * ∑' m, thT2 x.1 m))
      (ip (-1) 4 4 * ∑' x, f2C x) := by
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp f2_durfee
    funext x; unfold f2G; ring
  rw [odd_assembly hR hW hF]
  have hphi : phiS = ip 1 1 2 * ip 1 1 2 * ip (-1) 2 2 := gauss_phi.symm
  have hG : Wv * phiS = ip 1 1 2 ^ 3 * Th := by
    rw [hphi, hWv]
    have hu : ip (-1) 2 2 * Ring.inverse (ip (-1) 2 2) = 1 :=
      Ring.mul_inverse_cancel _ (isUnit_ip _ (by norm_num) (by norm_num))
    linear_combination (ip 1 1 2 ^ 3 * Th) * hu
  rw [hG]

/-- The `N₂` summand `p^{2E(n)}/((p⁴;p⁴)_{n₁}(p⁴;p⁴)_{n₂}(p²;p²)_{n₃})`, indexed by `(n₁, n₂, n₃)`. -/
noncomputable def n2T (n : ℕ × ℕ × ℕ) : ℤ⟦X⟧ :=
  (X : ℤ⟦X⟧) ^ (2 * (2 * (n.1 : ℤ) ^ 2 + 2 * (n.2.1 : ℤ) ^ 2 + (n.2.2 : ℤ) ^ 2 -
      2 * n.1 * n.2.1 - 2 * n.2.1 * n.2.2 + 2 * n.1 - 2 * n.2.1 + n.2.2)).toNat *
    Ring.inverse ((∏ i ∈ range n.1, (1 - X ^ (4 * (i + 1)))) *
      (∏ i ∈ range n.2.1, (1 - X ^ (4 * (i + 1)))) * (∏ i ∈ range n.2.2, (1 - X ^ (2 * (i + 1)))))

lemma n2_exp (n1 n2 n3 : ℕ) :
    2 * (2 * (n1 : ℤ) ^ 2 + 2 * (n2 : ℤ) ^ 2 + (n3 : ℤ) ^ 2 - 2 * n1 * n2 - 2 * n2 * n3 +
      2 * n1 - 2 * n2 + n3) + 2 =
    2 * ((n1 : ℤ) ^ 2 + ((n1 : ℤ) - n2 + 1) ^ 2 + ((n2 : ℤ) - n3) ^ 2) + 2 * n3 := by ring

lemma f2C_eq (n1 n2 n3 : ℕ) : f2C (n3, n1, n2) = X ^ 2 * n2T (n1, n2, n3) := by
  simp only [f2C, pF2, n2T, Xz]
  rw [fp_neg_one_eq 4, fp_neg_one_eq 4, fp_neg_one_eq 2]
  have h0 := n2_exp n1 n2 n3
  have hnn : 0 ≤ 2 * ((n1 : ℤ) ^ 2 + ((n1 : ℤ) - n2 + 1) ^ 2 + ((n2 : ℤ) - n3) ^ 2) := by positivity
  have hn3 : (0 : ℤ) ≤ n3 := by positivity
  have hE : 0 ≤ 2 * (2 * (n1 : ℤ) ^ 2 + 2 * (n2 : ℤ) ^ 2 + (n3 : ℤ) ^ 2 - 2 * n1 * n2 - 2 * n2 * n3 +
      2 * n1 - 2 * n2 + n3) := by
    rcases Nat.eq_zero_or_pos n1 with h1 | h1 <;> rcases Nat.eq_zero_or_pos n2 with h2 | h2 <;>
      rcases Nat.eq_zero_or_pos n3 with h3 | h3 <;> nlinarith
  have ex : (2 * ((n1 : ℤ) ^ 2 + ((n1 : ℤ) - n2 + 1) ^ 2 + ((n2 : ℤ) - n3) ^ 2)).toNat + 2 * n3 =
      2 + (2 * (2 * (n1 : ℤ) ^ 2 + 2 * (n2 : ℤ) ^ 2 + (n3 : ℤ) ^ 2 - 2 * n1 * n2 - 2 * n2 * n3 +
        2 * n1 - 2 * n2 + n3)).toNat := by omega
  have hp : (X : ℤ⟦X⟧) ^ (2 * ((n1 : ℤ) ^ 2 + ((n1 : ℤ) - n2 + 1) ^ 2 + ((n2 : ℤ) - n3) ^ 2)).toNat *
      X ^ (2 * n3) = X ^ 2 * X ^ (2 * (2 * (n1 : ℤ) ^ 2 + 2 * (n2 : ℤ) ^ 2 + (n3 : ℤ) ^ 2 -
        2 * n1 * n2 - 2 * n2 * n3 + 2 * n1 - 2 * n2 + n3)).toNat := by
    rw [← pow_add, ← pow_add, ex]
  rw [Ring.mul_inverse_rev ((∏ i ∈ range n1, (1 - (X : ℤ⟦X⟧) ^ (4 * (i + 1)))) *
      ∏ i ∈ range n2, (1 - (X : ℤ⟦X⟧) ^ (4 * (i + 1))))]
  linear_combination (Ring.inverse ((∏ i ∈ range n1, (1 - (X : ℤ⟦X⟧) ^ (4 * (i + 1)))) *
      ∏ i ∈ range n2, (1 - (X : ℤ⟦X⟧) ^ (4 * (i + 1)))) *
    Ring.inverse (∏ i ∈ range n3, (1 - (X : ℤ⟦X⟧) ^ (2 * (i + 1))))) * hp

lemma summable_n2T : Summable n2T := by
  let e : ℕ × ℕ × ℕ ≃ ℕ × ℕ × ℕ :=
    { toFun := fun n ↦ (n.2.2, n.1, n.2.1), invFun := fun x ↦ (x.2.1, x.2.2, x.1),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have h : Summable (fun n ↦ X ^ 2 * n2T n) := by
    rw [← e.symm.summable_iff]
    refine (congrArg Summable ?_).mp summable_f2C
    funext x; obtain ⟨n3, n1, n2⟩ := x
    show f2C (n3, n1, n2) = X ^ 2 * n2T (n1, n2, n3)
    exact f2C_eq n1 n2 n3
  rw [summable_iff_summable_coeff] at h ⊢
  intro d
  have := h (d + 2)
  refine (congrArg Summable ?_).mp this
  funext n
  rw [show d + 2 = 2 + d by ring, coeff_X_pow_mul']
  simp

/-- **(B₃,T₁), `B = (2,-2,1)`** (preprint Theorem `thm:B3T1`, `N₂`), explicit form. With `p = X`:
`2p (p⁴;p⁴)_∞ ∑_{n∈ℕ³} p^{2(2n₁²+2n₂²+n₃²-2n₁n₂-2n₂n₃+2n₁-2n₂+n₃)}/((p⁴;p⁴)_{n₁}(p⁴;p⁴)_{n₂}(p²;p²)_{n₃})
  = G₂(p) - G₂(-p)`, `G₂(p) = (-p;p²)_∞³ (p²,p⁷,p⁹;p⁹)_∞`. -/
theorem b3t1_N2 :
    2 * X * ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (4 + 4 * i))) * ∑' n : ℕ × ℕ × ℕ,
        (X : ℤ⟦X⟧) ^ (2 * (2 * (n.1 : ℤ) ^ 2 + 2 * (n.2.1 : ℤ) ^ 2 + (n.2.2 : ℤ) ^ 2 -
          2 * n.1 * n.2.1 - 2 * n.2.1 * n.2.2 + 2 * n.1 - 2 * n.2.1 + n.2.2)).toNat *
        Ring.inverse ((∏ i ∈ range n.1, (1 - X ^ (4 * (i + 1)))) *
          (∏ i ∈ range n.2.1, (1 - X ^ (4 * (i + 1)))) * (∏ i ∈ range n.2.2, (1 - X ^ (2 * (i + 1))))))
      = (∏' i, (1 + (X : ℤ⟦X⟧) ^ (1 + 2 * i))) ^ 3 * ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (2 + 9 * i))) *
          (∏' i, (1 - (X : ℤ⟦X⟧) ^ (7 + 9 * i))) * (∏' i, (1 - (X : ℤ⟦X⟧) ^ (9 + 9 * i)))) -
        rescale (-1 : ℤ) ((∏' i, (1 + (X : ℤ⟦X⟧) ^ (1 + 2 * i))) ^ 3 *
          ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (2 + 9 * i))) * (∏' i, (1 - (X : ℤ⟦X⟧) ^ (7 + 9 * i))) *
            (∏' i, (1 - (X : ℤ⟦X⟧) ^ (9 + 9 * i))))) := by
  simp only [← ip_one_eq_tprod', ← ip_neg_one_eq_tprod']
  have hS : ∑' x, f2C x = X ^ 2 * ∑' n, n2T n := by
    let e : ℕ × ℕ × ℕ ≃ ℕ × ℕ × ℕ :=
      { toFun := fun n ↦ (n.2.2, n.1, n.2.1), invFun := fun x ↦ (x.2.1, x.2.2, x.1),
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← e.tsum_eq f2C, ← summable_n2T.tsum_mul_left]
    congr 1; funext n; obtain ⟨n1, n2, n3⟩ := n; exact f2C_eq n1 n2 n3
  have h := b3t1_N2_ip
  rw [hS] at h
  have hX : (X : ℤ⟦X⟧) ≠ 0 := X_ne_zero
  apply mul_left_cancel₀ hX
  change X * (2 * X * (ip (-1) 4 4 * ∑' n, n2T n)) = _
  linear_combination h

end QSeries
end Ramanujan
