import B3T1N2
import C3T1A3

/-!
# (B3,T1): the fourth function `N₃ = f_{(-2,2,-1)} - f_{(2,-2,1)}` (G8 Theorem 4)

With `p = X`, `q = p²`, `G_c(p) = (-p;p²)³_∞ Θ_c(p)`, `Θ₂(p) = (p²,p⁷,p⁹;p⁹)_∞`, `Θ₃(p) = (p³,p⁶,p⁹;p⁹)_∞`:

* (i) `∑_{j≥k} (-1)^k x^{j²+k²} p^{k²-2k}/((x)_{j-k}(x²;x²)_k(-p;x)_k) = Θ₃(p)/(x;x)_∞` (`tsum_fW3`), from
  the pair (P2″) = Lemma C(Lemma B(P2)) at `t = p`;
* (ii) `W_{0,-2} = (-p;p²)_∞ (Θ₂(p) + Θ₃(p))/(p²;p²)_∞` (`W0m2_product`), via the splitting
  `x^{-m}/(x)_m = 1/(x)_m + x^{-m}/(x)_{m-1}`;
* (iii) `2p (p⁴;p⁴)_∞ f_{(-2,2,-1)}(p²) = (G₂+G₃)(p) - (G₂+G₃)(-p)` (`b3t1_N3m`), hence
  `2p (p⁴;p⁴)_∞ (f_{(-2,2,-1)} - f_{(2,-2,1)})(p²) = G₃(p) - G₃(-p)` (`b3t1_N3`).

The Durfee step for `B = (-2,2,-1)` carries the weight `q^{-n₃}`; it is proved after multiplying by
`q^{n₃}` and cancelling.
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

/-! ### `W_{0,-2}` -/

/-- `R'_{kj} = q^{j²-j}(-q;q)_{k+j}/((Q;Q)_k(Q;Q)_j)`, even in `p`. -/
noncomputable def rM (x : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (4 * tri x.2) * fp 1 2 2 (x.1 + x.2) * Ring.inverse (fp (-1) 4 4 x.1 * fp (-1) 4 4 x.2)

lemma rM_mul (x : ℕ × ℕ) : rM x * X ^ (2 * x.2) = rKJ x := by
  unfold rM rKJ
  rw [show 2 * x.2 ^ 2 = 4 * tri x.2 + 2 * x.2 by have := two_tri_add x.2; omega]
  ring

lemma rescale_rM (x : ℕ × ℕ) : rescale (-1 : ℤ) (rM x) = rM x := by
  have h := rescale_rKJ x
  rw [← rM_mul, map_mul, rescale_even_pow] at h
  exact mul_right_cancel₀ (pow_ne_zero _ X_ne_zero) h

/-- `W_{0,-2}` summand `p^{k²+2j²-2j}(-p²;p²)_{k+j}/((p⁴;p⁴)_k(p⁴;p⁴)_j)`. -/
noncomputable def wTermM (q : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (q.1 ^ 2 + 4 * tri q.2) * fp 1 2 2 (q.1 + q.2) * Ring.inverse (fp (-1) 4 4 q.1 * fp (-1) 4 4 q.2)

noncomputable def tWM (q : ℕ × ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ ((q.1 + q.2.1) ^ 2 + 4 * tri (q.1 + q.2.2)) * cvW (q.1 + q.2.1) (q.1 + q.2.2) q.1

noncomputable def fWM (q : ℕ × ℕ) : ℤ⟦X⟧ :=
  (-1) ^ q.1 * X ^ (3 * q.1 ^ 2 + 4 * tri (q.1 + q.2)) *
    Ring.inverse (fp (-1) 4 4 q.1 * fp 1 1 2 q.1 * fp (-1) 2 2 q.2)

/-- The double sum of (i), indexed by `(k, b)`, `j = k + b`. -/
noncomputable def fW3 (q : ℕ × ℕ) : ℤ⟦X⟧ :=
  (-1) ^ q.1 * X ^ (q.1 ^ 2 + 4 * tri q.1 + 2 * (q.1 + q.2) ^ 2) *
    Ring.inverse (fp (-1) 4 4 q.1 * fp 1 1 2 q.1 * fp (-1) 2 2 q.2)

lemma summable_tWM : Summable tWM := by
  apply summable_of_exp_bound (fun q ↦ (q.1 + q.2.1) ^ 2 + 4 * tri (q.1 + q.2.2) + 2 * q.1 ^ 2)
    (fun q ↦ (-1) ^ q.1 * Ring.inverse (fp (-1) 2 2 q.1 * fp 1 2 2 q.1 *
      fp (-1) 2 2 (q.1 + q.2.1 - q.1) * fp (-1) 2 2 (q.1 + q.2.2 - q.1)))
  · intro q; unfold tWM cvW; rw [pow_add]; ring
  · intro m
    apply (range (m + 2) ×ˢ range (m + 2) ×ˢ range (m + 2)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    have h1 := Nat.le_self_pow (n := 2) (by norm_num) (q.1 + q.2.1)
    have h2 := le_tri_add_one (q.1 + q.2.2)
    refine ⟨by omega, by omega, by omega⟩

lemma summable_fWM : Summable fWM := by
  apply summable_of_exp_bound (fun q ↦ 3 * q.1 ^ 2 + 4 * tri (q.1 + q.2))
    (fun q ↦ (-1) ^ q.1 * Ring.inverse (fp (-1) 4 4 q.1 * fp 1 1 2 q.1 * fp (-1) 2 2 q.2))
  · intro q; unfold fWM; ring
  · intro m
    apply (range (m + 2) ×ˢ range (m + 2)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    have h2 := le_tri_add_one (q.1 + q.2)
    refine ⟨by omega, by omega⟩

lemma summable_fW3 : Summable fW3 := by
  apply summable_of_exp_bound (fun q ↦ q.1 ^ 2 + 4 * tri q.1 + 2 * (q.1 + q.2) ^ 2)
    (fun q ↦ (-1) ^ q.1 * Ring.inverse (fp (-1) 4 4 q.1 * fp 1 1 2 q.1 * fp (-1) 2 2 q.2))
  · intro q; unfold fW3; ring
  · intro m
    apply (range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    have h2 := Nat.le_self_pow (n := 2) (by norm_num) (q.1 + q.2)
    refine ⟨by omega, by omega⟩

lemma hasSum_wTermM : HasSum wTermM (∑' q, tWM q) := by
  have h1 := (eW.symm.hasSum_iff).mpr summable_tWM.hasSum
  have h2 := h1.sigma (fun p ↦ hasSum_fintype _)
  convert h2 using 1
  funext p
  obtain ⟨k, j⟩ := p
  show wTermM (k, j) = ∑ b : ↥(range (min k j + 1)), tWM ((b : ℕ), k - b, j - b)
  rw [Finset.sum_coe_sort (range (min k j + 1)) (fun i ↦ tWM (i, k - i, j - i))]
  unfold wTermM
  rw [mul_assoc, qcv_W, mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  unfold tWM
  simp only
  rw [show i + (k - i) = k by omega, show i + (j - i) = j by omega]

lemma tWM_fiber (i : ℕ) :
    HasSum (fun ab : ℕ × ℕ ↦ tWM (i, ab)) (ip 1 1 2 * ∑' b, fWM (i, b)) := by
  set u : ℕ → ℤ⟦X⟧ := fun a ↦ X ^ ((2 * i + 1) * a + 2 * tri a) * Ring.inverse (fp (-1) 2 2 a)
    with hu
  have hU : HasSum u (ip 1 (2 * i + 1) 2) := euler (2 * i + 1) (b := 2) two_pos
  have hV : HasSum (fun b ↦ fWM (i, b)) (∑' b, fWM (i, b)) := (summable_fWM.prod_factor i).hasSum
  have hUV : Summable fun ab : ℕ × ℕ ↦ u ab.1 * fWM (i, ab.2) := by
    apply summable_of_exp_bound (fun ab ↦ (2 * i + 1) * ab.1 + 2 * tri ab.1 +
        (3 * i ^ 2 + 4 * tri (i + ab.2)))
      (fun ab ↦ Ring.inverse (fp (-1) 2 2 ab.1) * ((-1) ^ i *
        Ring.inverse (fp (-1) 4 4 i * fp 1 1 2 i * fp (-1) 2 2 ab.2)))
    · intro ab; simp only [hu, fWM]; rw [pow_add]; ring
    · intro m
      apply (range (m + 2) ×ˢ range (m + 2)).finite_toSet.subset
      intro ab hab
      simp only [Set.mem_setOf_eq] at hab
      have h2 := le_tri_add_one (i + ab.2)
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      refine ⟨by nlinarith, by omega⟩
  have hip : ip 1 1 2 = fp 1 1 2 i * ip 1 (2 * i + 1) 2 := by
    rw [ip_eq_fp_mul 1 1 two_pos i, show 1 + 2 * i = 2 * i + 1 by ring]
  convert (hU.mul hV hUV).mul_left (fp 1 1 2 i) using 1
  · funext ab
    obtain ⟨a, b⟩ := ab
    simp only [tWM, cvW, hu, fWM]
    rw [show i + a - i = a by omega, show i + b - i = b by omega, fp44_split]
    have ee : (i + a) ^ 2 + 4 * tri (i + b) + 2 * i ^ 2 =
        (2 * i + 1) * a + 2 * tri a + (3 * i ^ 2 + 4 * tri (i + b)) := by
      have := two_mul_tri_add a; rw [sq] at *; nlinarith
    have e : (X : ℤ⟦X⟧) ^ ((i + a) ^ 2 + 4 * tri (i + b)) * X ^ (2 * i ^ 2) =
        X ^ ((2 * i + 1) * a + 2 * tri a) * X ^ (3 * i ^ 2 + 4 * tri (i + b)) := by
      rw [← pow_add, ← pow_add, ee]
    have hf : IsUnit (fp 1 1 2 i) := isUnit_fp _ one_pos _ _
    have hfi : fp 1 1 2 i * Ring.inverse (fp 1 1 2 i) = 1 := Ring.mul_inverse_cancel _ hf
    simp only [Ring.mul_inverse_rev]
    linear_combination ((-1) ^ i * Ring.inverse (fp (-1) 2 2 b) * Ring.inverse (fp (-1) 2 2 a) *
      Ring.inverse (fp 1 2 2 i) * Ring.inverse (fp (-1) 2 2 i)) * e -
      ((-1) ^ i * Ring.inverse (fp (-1) 2 2 b) * Ring.inverse (fp (-1) 2 2 a) *
        Ring.inverse (fp 1 2 2 i) * Ring.inverse (fp (-1) 2 2 i) *
        X ^ ((2 * i + 1) * a + 2 * tri a) * X ^ (3 * i ^ 2 + 4 * tri (i + b))) * hfi
  · rw [hip]; ring

/-- The splitting `x^{(k+m)²-(k+m)}/(x)_m = x^{(k+m)²-k}/(x)_m + x^{(k+m-1)²+(k+m-1)}/(x)_{m-1}`, `m = 0`. -/
lemma fWM_zero (i : ℕ) : fWM (i, 0) = fW3 (i, 0) := by
  unfold fWM fW3
  simp only [add_zero]
  rw [show 3 * i ^ 2 + 4 * tri i = i ^ 2 + 4 * tri i + 2 * i ^ 2 by ring]

/-- The splitting, `m = b + 1`. -/
lemma fWM_succ (i b : ℕ) : fWM (i, b + 1) = fW3 (i, b + 1) + fW02 (i, b) := by
  unfold fWM fW3 fW02
  simp only
  rw [fp_succ (-1) 2 2 b]
  have hw : IsUnit (1 + -1 * X ^ (2 + 2 * b) : ℤ⟦X⟧) := isUnit_one_add_X_pow (-1) (by omega)
  have hwi : (1 + -1 * X ^ (2 + 2 * b) : ℤ⟦X⟧) * Ring.inverse (1 + -1 * X ^ (2 + 2 * b)) = 1 :=
    Ring.mul_inverse_cancel _ hw
  have eT : (X : ℤ⟦X⟧) ^ (3 * i ^ 2 + 4 * tri (i + (b + 1))) =
      X ^ (3 * i ^ 2 + 2 * (i + b) ^ 2 + 2 * (i + b)) := by
    congr 1
    rw [show i + (b + 1) = (i + b) + 1 by ring, tri_succ]
    have := two_tri_add (i + b)
    nlinarith
  have eA : (X : ℤ⟦X⟧) ^ (i ^ 2 + 4 * tri i + 2 * (i + (b + 1)) ^ 2) =
      X ^ (3 * i ^ 2 + 2 * (i + b) ^ 2 + 2 * (i + b)) * X ^ (2 + 2 * b) := by
    rw [← pow_add]
    congr 1
    have := two_tri_add i
    nlinarith
  simp only [Ring.mul_inverse_rev]
  set C := (-1 : ℤ⟦X⟧) ^ i * Ring.inverse (fp (-1) 4 4 i) * Ring.inverse (fp 1 1 2 i) *
    Ring.inverse (fp (-1) 2 2 b) with hC
  set iw := Ring.inverse (1 + -1 * X ^ (2 + 2 * b) : ℤ⟦X⟧) with hiw
  linear_combination (C * iw) * eT - (C * iw) * eA +
    (C * X ^ (3 * i ^ 2 + 2 * (i + b) ^ 2 + 2 * (i + b))) * hwi

lemma fWM_fiber (i : ℕ) :
    HasSum (fun b ↦ fWM (i, b)) (∑' b, fW3 (i, b) + ∑' b, fW02 (i, b)) := by
  have hA := (summable_fW3.prod_factor i).hasSum
  have hB := (summable_fW02.prod_factor i).hasSum
  set g : ℕ → ℤ⟦X⟧ := fun b ↦ if b = 0 then 0 else fW02 (i, b - 1) with hg
  have hgs : HasSum g (∑' b, fW02 (i, b)) := by
    have e : (fun n ↦ g (n + 1)) = fun b ↦ fW02 (i, b) := by
      funext n; simp only [hg]; rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    have h1 : HasSum (fun n ↦ g (n + 1)) (∑' b, fW02 (i, b)) := by rw [e]; exact hB
    have h0 : g 0 = 0 := by simp only [hg, ite_true]
    have := (hasSum_nat_add_iff 1).mp h1
    rwa [sum_range_one, h0, add_zero] at this
  convert hA.add hgs using 1
  funext b
  rcases b with _ | b
  · simp only [hg, ite_true, add_zero]; exact fWM_zero i
  · simp only [hg, if_neg (Nat.succ_ne_zero b), Nat.add_sub_cancel]; exact fWM_succ i b

lemma tsum_fWM : ∑' q, fWM q = ∑' q, fW3 q + ∑' q, fW02 q := by
  have h1 := summable_fWM.hasSum.prod_fiberwise (fun i ↦ (summable_fWM.prod_factor i).hasSum)
  have h2 := (summable_fW3.hasSum.prod_fiberwise (fun i ↦ (summable_fW3.prod_factor i).hasSum)).add
    (summable_fW02.hasSum.prod_fiberwise (fun i ↦ (summable_fW02.prod_factor i).hasSum))
  have e : (fun i ↦ ∑' b, fWM (i, b)) = fun i ↦ ∑' b, fW3 (i, b) + ∑' b, fW02 (i, b) :=
    funext fun i ↦ (fWM_fiber i).tsum_eq
  rw [e] at h1
  exact h1.unique h2

lemma tsum_fW02 : ∑' q, fW02 q = Ring.inverse (ip (-1) (0 + 2 + 2) 2) *
    (ip (-1) 2 9 * ip (-1) 7 9 * ip (-1) 9 9 * Ring.inverse (1 - X ^ (0 + 2))) := by
  have h3 : HasSum (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fW02 c) (∑' q, fW02 q) :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      summable_fW02.hasSum).sigma (fun n ↦ hasSum_fintype _)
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
  exact h3.unique b3t1_W02_doubleSum

/-- `γ` of (P2′) = Lemma B applied to (P2) at `t = p`. -/
noncomputable def gamX (r : ℕ) : ℤ⟦X⟧ :=
  (1 - X ^ (0 + 2 + 2 * 2 * r)) * Ring.inverse (1 - X ^ (0 + 2)) * ∑ j ∈ range (r + 1), alphaP2 X j

lemma cTil_gamX (r : ℕ) : cTil 2 gamX r = (-1) ^ r * X ^ tri (r + 1) := by
  unfold cTil gamX
  rw [sum_alphaP2, show (0 + 2 : ℕ) = 2 from rfl]
  have u1 : (1 - X ^ 2 : ℤ⟦X⟧) * Ring.inverse (1 - X ^ 2) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_one_sub_X_pow (by norm_num))
  have u2 : (1 - X ^ (2 + 2 * 2 * r) : ℤ⟦X⟧) * Ring.inverse (1 - X ^ (2 + 2 * 2 * r)) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_one_sub_X_pow (by omega))
  linear_combination ((-1) ^ r * X ^ tri (r + 1) * (1 - X ^ (2 + 2 * 2 * r)) *
    Ring.inverse (1 - X ^ (2 + 2 * 2 * r))) * u1 + ((-1) ^ r * X ^ tri (r + 1)) * u2

/-- `∑_n x^{2n²} α*_n(p) = Θ₃(p) = (p³,p⁶,p⁹;p⁹)_∞` for (P2″) at `t = p` (G8 Theorem 4(i)). -/
theorem sum_deltaCX_theta :
    HasSum (fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (0 * n + 2 * n ^ 2) *
        (X ^ (0 * n + 2 * 2 * tri n) * deltaC 2 gamX n))
      (ip (-1) 3 9 * ip (-1) 6 9 * ip (-1) 9 9) := by
  have hJ := jacobiTripleProduct (-1) (by ring) 3 6 (by norm_num)
  rw [show (3 + 6 : ℕ) = 9 by norm_num] at hJ
  rw [hJ]
  set F : ℕ → ℤ⟦X⟧ := fun n ↦ (-1) ^ n * X ^ (3 * n + 9 * tri n) with hF
  set G : ℕ → ℤ⟦X⟧ := fun m ↦ (-1) ^ (m + 1) * X ^ (6 * (m + 1) + 9 * tri (m + 1)) with hG
  have hsF : Summable F := summable_sign_pow (fun n ↦ 3 * n + 9 * tri n) (fun n ↦ by omega)
  have hsG : Summable G := by
    have := summable_sign_pow (fun m ↦ 6 * (m + 1) + 9 * tri (m + 1)) (fun n ↦ by omega)
    convert this.mul_left (-1) using 1; funext m; simp only [hG]; ring
  set g : ℕ → ℤ⟦X⟧ := fun n ↦ if n = 0 then 0 else G (n - 1) with hg
  have hgs : HasSum g (∑' m, G m) := by
    have e : (fun n ↦ g (n + 1)) = G := by
      funext n; simp only [hg]; rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    have h1 : HasSum (fun n ↦ g (n + 1)) (∑' m, G m) := by rw [e]; exact hsG.hasSum
    have h0 : g 0 = 0 := by simp only [hg, ite_true]
    have := (hasSum_nat_add_iff 1).mp h1
    rwa [sum_range_one, h0, add_zero] at this
  convert hsF.hasSum.add hgs using 1
  funext n
  rcases n with _ | n
  · simp [hF, hg, deltaC, cTil_gamX, tri]
  · simp only [hF, hG, hg, deltaC, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel, cTil_gamX]
    have h2 := two_tri_add n
    rw [show 0 * (n + 1) + 2 * (n + 1) ^ 2 = 4 * tri n + 6 * n + 2 by nlinarith]
    simp only [tri_succ, pow_add, pow_one]
    ring

/-- **G8 Theorem 4(i)** (chain form): `∑_{(k,b)} (-1)^k x^{(k+b)²} p^{3k²-2k}/((p⁴;p⁴)_k(-p;p²)_k(x)_b)
= Θ₃(p)/(x;x)_∞`. -/
theorem tsum_fW3 : ∑' q, fW3 q = Ring.inverse (ip (-1) (0 + 2) 2) * (ip (-1) 3 9 * ip (-1) 6 9 * ip (-1) 9 9) := by
  have h3 : HasSum (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fW3 c) (∑' q, fW3 q) :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      summable_fW3.hasSum).sigma (fun n ↦ hasSum_fintype _)
  have hB : IsBaileyPairTw (0 + 2) 2 gamX (betaP2 X) := baileyPair_B two_pos (pairP2 (t := X) rfl)
  have hCv : IsBaileyPairTw 0 2 (deltaC 2 gamX) (betaP2 X) := baileyPairTw_C (d := 2) two_pos hB
  have hC := baileyPairTw_chain (s := 0) (d := 2) two_pos hCv
  have hL := bailey_lemma (s := 0) (d := 2) two_pos hC
  have e : (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fW3 c) = fun n : ℕ ↦
      (X : ℤ⟦X⟧) ^ (0 * n + 2 * n ^ 2) *
      ∑ k ∈ range (n + 1), X ^ (0 * k + 2 * 2 * tri k) * betaP2 X k *
        Ring.inverse (fp (-1) 2 2 (n - k)) := by
    funext n
    rw [Finset.sum_coe_sort (antidiagonal n) fW3, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    simp only [fW3, betaP2, qpo_negX]
    rw [show k + (n - k) = n by omega]
    simp only [Ring.mul_inverse_rev]
    ring
  rw [e] at h3
  rw [h3.unique hL]
  congr 1
  exact sum_deltaCX_theta.tsum_eq

/-- **`W_{0,-2}`** (G8 Theorem 4(ii)): `W_{0,-2} = (-p;p²)_∞ (Θ₂(p) + Θ₃(p))/(p²;p²)_∞`. -/
theorem W0m2_product :
    HasSum wTermM (ip 1 1 2 * ((ip (-1) 2 9 * ip (-1) 7 9 * ip (-1) 9 9 +
      ip (-1) 3 9 * ip (-1) 6 9 * ip (-1) 9 9) * Ring.inverse (ip (-1) 2 2))) := by
  have h1 : HasSum (fun i ↦ ip 1 1 2 * ∑' b, fWM (i, b)) (∑' q, tWM q) := by
    have hsum : Summable (fun q : ℕ × (ℕ × ℕ) ↦ tWM q) := summable_tWM
    exact hsum.hasSum.prod_fiberwise tWM_fiber
  have h2 : HasSum (fun i ↦ ip 1 1 2 * ∑' b, fWM (i, b)) (ip 1 1 2 * ∑' q, fWM q) :=
    (summable_fWM.hasSum.prod_fiberwise (fun i ↦ (summable_fWM.prod_factor i).hasSum)).mul_left _
  have hW := hasSum_wTermM
  rw [h1.unique h2, tsum_fWM, tsum_fW3, tsum_fW02, show (0 + 2 : ℕ) = 2 from rfl] at hW
  convert hW using 1
  have hip2 : ip (-1) 2 2 = (1 - X ^ 2) * ip (-1) (2 + 2) 2 := by
    rw [ip_eq_mul (-1) 2 two_pos]; ring
  rw [hip2, Ring.mul_inverse_rev]
  ring

/-! ### Durfee reduction with the weight `q^{-n₃}` -/

/-- `q^{(m-1)² + (k+m)²}`. -/
noncomputable def thTm (k : ℕ) (m : ℤ) : ℤ⟦X⟧ := Xz (2 * ((m - 1) ^ 2 + ((k : ℤ) + m) ^ 2))

lemma summable_thTm (k : ℕ) : Summable (thTm k) := by
  apply summable_of_exp_bound (fun m ↦ (2 * ((m - 1) ^ 2 + ((k : ℤ) + m) ^ 2)).toNat) (fun _ ↦ 1)
  · intro m; simp [thTm, Xz]
  · intro M
    apply (Finset.Icc (-(M + 1 : ℤ)) (M + 1)).finite_toSet.subset
    intro m hm
    simp only [Set.mem_setOf_eq] at hm
    simp only [coe_Icc, Set.mem_Icc]
    have hE := Int.toNat_le.mp hm
    have h1 : (m - 1) ^ 2 ≤ 2 * ((m - 1) ^ 2 + ((k : ℤ) + m) ^ 2) := by
      nlinarith [sq_nonneg ((k : ℤ) + m)]
    constructor <;> nlinarith

lemma thTm_shift (k : ℕ) (m : ℤ) : thTm k (m + 1) = X ^ (4 * k) * thT2 k m := by
  unfold thTm thT2
  rw [← Xz_nat, ← Xz_add (by positivity) (by positivity)]
  congr 1; push_cast; ring

lemma tsum_thTm (k : ℕ) : ∑' m, thTm k m = X ^ (4 * k) * ∑' m, thT2 k m := by
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (thTm k)]
  simp only [Equiv.coe_addRight, thTm_shift]
  exact (summable_thT2 k).tsum_mul_left _

/-- `q^{n₁² + (n₁-n₂-1)² + (n₂-c)²}/((Q;Q)_{n₁}(Q;Q)_{n₂})`. -/
noncomputable def pFm (c : ℕ) (p : ℕ × ℕ) : ℤ⟦X⟧ :=
  Xz (2 * ((p.1 : ℤ) ^ 2 + ((p.1 : ℤ) - p.2 - 1) ^ 2 + ((p.2 : ℤ) - c) ^ 2)) *
    Ring.inverse (fp (-1) 4 4 p.1 * fp (-1) 4 4 p.2)

noncomputable def gZm (c : ℕ) (x : ℤ × ℕ) : ℤ⟦X⟧ := Xz (2 * (x.1 - 1) ^ 2) * gt x.1 c x.2

lemma gZm_comp (c : ℕ) : gZm c ∘ ιD = pFm c := by
  funext p
  obtain ⟨n1, n2⟩ := p
  change gZm c ((n1 : ℤ) - n2, n2) = _
  unfold gZm gt pFm
  rw [if_pos (by omega), show ((n2 : ℤ) + ((n1 : ℤ) - n2)).toNat = n1 by omega,
    ← mul_assoc, ← Xz_add (by positivity) (by positivity), mul_comm (fp (-1) 4 4 n2)]
  congr 2; ring

lemma gZm_out (c : ℕ) (x : ℤ × ℕ) (hx : x ∉ Set.range ιD) : gZm c x = 0 := by
  obtain ⟨m, n⟩ := x
  unfold gZm gt
  rw [if_neg, mul_zero]
  intro h
  apply hx
  refine ⟨(((n : ℤ) + m).toNat, n), ?_⟩
  show (((((n : ℤ) + m).toNat : ℕ) : ℤ) - n, n) = (m, n)
  rw [Int.toNat_of_nonneg h]
  simp

lemma summable_pFm (c : ℕ) : Summable (pFm c) := by
  apply summable_of_exp_bound
    (fun p ↦ (2 * ((p.1 : ℤ) ^ 2 + ((p.1 : ℤ) - p.2 - 1) ^ 2 + ((p.2 : ℤ) - c) ^ 2)).toNat)
    (fun p ↦ Ring.inverse (fp (-1) 4 4 p.1 * fp (-1) 4 4 p.2))
  · intro p; rfl
  · intro M
    apply (range (2 * M + 2) ×ˢ range (2 * M + 2)).finite_toSet.subset
    intro p hp
    have hE := Int.toNat_le.mp hp
    have h1 := sq_nonneg ((p.1 : ℤ) - p.2 - 1)
    have h3 : (p.1 : ℤ) ≤ (p.1 : ℤ) ^ 2 := by nlinarith
    have h4 : (p.2 : ℤ) - p.1 + 1 ≤ ((p.1 : ℤ) - p.2 - 1) ^ 2 := by nlinarith
    have h5 := sq_nonneg ((p.2 : ℤ) - c)
    have h6 := sq_nonneg (p.1 : ℤ)
    have b1 : (p.1 : ℤ) < 2 * M + 2 := by linarith
    have b2 : (p.2 : ℤ) < 2 * M + 2 := by linarith
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨by exact_mod_cast b1, by exact_mod_cast b2⟩

lemma pFm_durfee (c : ℕ) :
    ip (-1) 4 4 * ∑' p, pFm c p =
      ∑ k ∈ range (c + 1), gq c k * Xz (2 * ((c : ℤ) - k) ^ 2) * ∑' m, thTm k m := by
  have h1 : HasSum (gZm c) (∑' p, pFm c p) := by
    rw [← ιD_inj.hasSum_iff (gZm_out c), gZm_comp]; exact (summable_pFm c).hasSum
  have hf : ∀ m : ℤ, HasSum (fun n ↦ gZm c (m, n)) (Xz (2 * (m - 1) ^ 2) * gD m c) := fun m ↦ by
    simp only [gZm]; exact (summable_gt m c).hasSum.mul_left (Xz (2 * (m - 1) ^ 2))
  have h2 : HasSum (fun m : ℤ ↦ Xz (2 * (m - 1) ^ 2) * gD m c) (∑' p, pFm c p) := h1.prod_fiberwise hf
  have h3 : HasSum (fun m : ℤ ↦ Xz (2 * (m - 1) ^ 2) * hq m c) (ip (-1) 4 4 * ∑' p, pFm c p) := by
    have := h2.mul_left (ip (-1) 4 4)
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
    funext m; rw [← durfee_general]; ring
  have h4 : HasSum (fun m : ℤ ↦ ∑ k ∈ range (c + 1),
      gq c k * Xz (2 * ((c : ℤ) - k) ^ 2) * thTm k m)
      (∑ k ∈ range (c + 1), gq c k * Xz (2 * ((c : ℤ) - k) ^ 2) * ∑' m, thTm k m) :=
    hasSum_sum (fun k _ ↦ (summable_thTm k).hasSum.mul_left _)
  refine h3.unique ((congrArg (fun f ↦ HasSum f _) ?_).mp h4)
  funext m
  unfold hq
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  unfold thTm
  have e : Xz (2 * ((c : ℤ) - k) ^ 2) * Xz (2 * ((m - 1) ^ 2 + ((k : ℤ) + m) ^ 2)) =
      Xz (2 * (m - 1) ^ 2) * Xz (2 * (((c : ℤ) - k) ^ 2 + ((k : ℤ) + m) ^ 2)) := by
    rw [← Xz_add (by positivity) (by positivity), ← Xz_add (by positivity) (by positivity)]
    congr 1; ring
  linear_combination gq c k * e

/-- `q · (N₃′ summand)` for fixed `n₃ = c` (weight `q^{-c}` included). -/
noncomputable def pF3 (c : ℕ) (p : ℕ × ℕ) : ℤ⟦X⟧ :=
  Xz (2 * ((p.1 : ℤ) ^ 2 + ((p.1 : ℤ) - p.2 - 1) ^ 2 + ((p.2 : ℤ) - c) ^ 2) - 2 * c) *
    Ring.inverse (fp (-1) 4 4 p.1 * fp (-1) 4 4 p.2)

lemma pF3_exp_nonneg (c n1 n2 : ℕ) :
    0 ≤ 2 * ((n1 : ℤ) ^ 2 + ((n1 : ℤ) - n2 - 1) ^ 2 + ((n2 : ℤ) - c) ^ 2) - 2 * c := by
  have h1 := zle_sqE (n1 : ℤ)
  have h2 := zle_sqE ((n2 : ℤ) + 1 - n1)
  have h3 := zle_sqE ((c : ℤ) - n2)
  nlinarith

lemma pF3_mul (c : ℕ) (p : ℕ × ℕ) : X ^ (2 * c) * pF3 c p = pFm c p := by
  unfold pF3 pFm
  rw [← mul_assoc, ← Xz_nat, ← Xz_add (by positivity) (pF3_exp_nonneg c p.1 p.2)]
  congr 2; push_cast; ring

lemma summable_of_X_pow_mul {ι : Type*} {f : ι → ℤ⟦X⟧} (n : ℕ)
    (h : Summable (fun i ↦ X ^ n * f i)) : Summable f := by
  rw [summable_iff_summable_coeff] at h ⊢
  intro d
  have := h (d + n)
  refine (congrArg Summable ?_).mp this
  funext i
  rw [show d + n = n + d by ring, coeff_X_pow_mul']
  simp

lemma summable_pF3 (c : ℕ) : Summable (pF3 c) := by
  apply summable_of_X_pow_mul (2 * c)
  refine (congrArg Summable ?_).mpr (summable_pFm c)
  funext p; exact pF3_mul c p

lemma pF3_durfee (c : ℕ) :
    ip (-1) 4 4 * ∑' p, pF3 c p =
      ∑ k ∈ range (c + 1), gq c k * X ^ (4 * tri (c - k)) * (X ^ (2 * k) * ∑' m, thT2 k m) := by
  apply mul_left_cancel₀ (pow_ne_zero (2 * c) (X_ne_zero : (X : ℤ⟦X⟧) ≠ 0))
  have hL : X ^ (2 * c) * (ip (-1) 4 4 * ∑' p, pF3 c p) = ip (-1) 4 4 * ∑' p, pFm c p := by
    rw [mul_left_comm, ← (summable_pF3 c).tsum_mul_left]
    congr 2; funext p; exact pF3_mul c p
  rw [hL, pFm_durfee, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  obtain ⟨j, rfl⟩ : ∃ j, c = k + j := ⟨c - k, by omega⟩
  rw [tsum_thTm, show k + j - k = j by omega]
  have hX : Xz (2 * (((k + j : ℕ) : ℤ) - k) ^ 2) = X ^ (2 * j ^ 2) := by
    rw [show (2 * (((k + j : ℕ) : ℤ) - k) ^ 2) = ((2 * j ^ 2 : ℕ) : ℤ) by push_cast; ring, Xz_nat]
  rw [hX]
  have ex : (X : ℤ⟦X⟧) ^ (2 * j ^ 2) * X ^ (4 * k) = X ^ (2 * (k + j)) * X ^ (4 * tri j) * X ^ (2 * k) := by
    simp only [← pow_add]
    congr 1
    have := two_tri_add j
    nlinarith
  linear_combination (gq (k + j) k * ∑' m, thT2 k m) * ex

/-- `q · (N₃′ summand)`, indexed by `(n₃, (n₁, n₂))`. -/
noncomputable def f3C (x : ℕ × ℕ × ℕ) : ℤ⟦X⟧ := pF3 x.1 x.2 * Ring.inverse (fp (-1) 2 2 x.1)

lemma summable_f3C : Summable f3C := by
  apply summable_of_exp_bound
    (fun x ↦ (2 * ((x.2.1 : ℤ) ^ 2 + ((x.2.1 : ℤ) - x.2.2 - 1) ^ 2 + ((x.2.2 : ℤ) - x.1) ^ 2) -
      2 * x.1).toNat)
    (fun x ↦ Ring.inverse (fp (-1) 4 4 x.2.1 * fp (-1) 4 4 x.2.2) * Ring.inverse (fp (-1) 2 2 x.1))
  · intro x; simp only [f3C, pF3, Xz]; ring
  · intro M
    apply (range (4 * M + 6) ×ˢ range (4 * M + 6) ×ˢ range (4 * M + 6)).finite_toSet.subset
    intro x hx
    have hE := Int.toNat_le.mp hx
    have a1 := zle_sqE (x.2.1 : ℤ)
    have a2 := zle_sqE ((x.2.1 : ℤ) - x.2.2)
    have a3 := zle_sqE ((x.1 : ℤ) - x.2.2)
    have s1 := sq_nonneg ((x.2.1 : ℤ) - 1)
    have s2 := sq_nonneg ((x.2.1 : ℤ) - x.2.2)
    have s3 := sq_nonneg ((x.2.2 : ℤ) - x.1 + 1)
    have s4 : (0 : ℤ) ≤ x.1 := by positivity
    have s5 : (0 : ℤ) ≤ x.2.1 := by positivity
    have s6 : (0 : ℤ) ≤ x.2.2 := by positivity
    have b2 : (x.2.1 : ℤ) < 4 * M + 6 := by nlinarith
    have b3 : (x.2.2 : ℤ) < 4 * M + 6 := by nlinarith
    have b1 : (x.1 : ℤ) < 4 * M + 6 := by nlinarith
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨by exact_mod_cast b1, by exact_mod_cast b2, by exact_mod_cast b3⟩

/-- The `(k, j)` family of `q N₃′`. -/
noncomputable def f3G (x : ℕ × ℕ) : ℤ⟦X⟧ := rM x * (X ^ (2 * x.1) * ∑' m, thT2 x.1 m)

lemma summable_f3G : Summable f3G := by
  apply summable_of_exp_bound (fun x ↦ 4 * tri x.2 + 2 * x.1)
    (fun x ↦ fp 1 2 2 (x.1 + x.2) * Ring.inverse (fp (-1) 4 4 x.1 * fp (-1) 4 4 x.2) *
      ∑' m, thT2 x.1 m)
  · intro x; simp only [f3G, rM]; rw [pow_add]; ring
  · intro M
    apply (range (M + 2) ×ˢ range (M + 2)).finite_toSet.subset
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    have h2 := le_tri_add_one x.2
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    omega

theorem f3_durfee : HasSum f3G (ip (-1) 4 4 * ∑' x, f3C x) := by
  have hA : HasSum (fun c ↦ (∑' p, pF3 c p) * Ring.inverse (fp (-1) 2 2 c)) (∑' x, f3C x) :=
    summable_f3C.hasSum.prod_fiberwise (fun c ↦ by
      simp only [f3C]
      exact (summable_pF3 c).hasSum.mul_right _)
  have hB : HasSum (fun c ↦ Ring.inverse (fp (-1) 2 2 c) *
      ∑ k ∈ range (c + 1), gq c k * X ^ (4 * tri (c - k)) * (X ^ (2 * k) * ∑' m, thT2 k m))
      (ip (-1) 4 4 * ∑' x, f3C x) := by
    have := hA.mul_left (ip (-1) 4 4)
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
    funext c; rw [← pF3_durfee]; ring
  have hC := ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
    summable_f3G.hasSum).sigma (fun n ↦ hasSum_fintype _)
  have e : (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), (f3G ∘
      Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) ⟨n, c⟩) = fun c ↦
      Ring.inverse (fp (-1) 2 2 c) *
      ∑ k ∈ range (c + 1), gq c k * X ^ (4 * tri (c - k)) * (X ^ (2 * k) * ∑' m, thT2 k m) := by
    funext n
    simp only [Function.comp, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [Finset.sum_coe_sort (antidiagonal n) f3G, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    simp only [f3G, rM]
    rw [show k + (n - k) = n by omega]
    unfold gq
    rw [fp44_split n]
    have hu : fp (-1) 2 2 n * Ring.inverse (fp (-1) 2 2 n) = 1 :=
      Ring.mul_inverse_cancel _ (isUnit_fp _ (by norm_num) _ _)
    linear_combination (-(X ^ (4 * tri (n - k)) * fp 1 2 2 n *
      Ring.inverse (fp (-1) 4 4 k * fp (-1) 4 4 (n - k)) * (X ^ (2 * k) * ∑' m, thT2 k m))) * hu
  rw [e] at hC
  rw [hB.unique hC]
  exact summable_f3G.hasSum

/-! ### Assembly -/

/-- **(B₃,T₁), `B = (-2,2,-1)`**, in `ip`-form:
`2 (p⁴;p⁴)_∞ · q f_{(-2,2,-1)}(q) = p ((G₂+G₃)(p) - (G₂+G₃)(-p))`. -/
theorem b3t1_N3m_ip :
    2 * (ip (-1) 4 4 * ∑' x, f3C x) =
      X * (ip 1 1 2 ^ 3 * (ip (-1) 2 9 * ip (-1) 7 9 * ip (-1) 9 9 +
          ip (-1) 3 9 * ip (-1) 6 9 * ip (-1) 9 9) -
        rescale (-1 : ℤ) (ip 1 1 2 ^ 3 * (ip (-1) 2 9 * ip (-1) 7 9 * ip (-1) 9 9 +
          ip (-1) 3 9 * ip (-1) 6 9 * ip (-1) 9 9))) := by
  set Th := ip (-1) 2 9 * ip (-1) 7 9 * ip (-1) 9 9 + ip (-1) 3 9 * ip (-1) 6 9 * ip (-1) 9 9
  set Wv := ip 1 1 2 * (Th * Ring.inverse (ip (-1) 2 2)) with hWv
  have hW : HasSum (fun x : ℕ × ℕ ↦ X ^ (x.1 ^ 2) * rM x) Wv := by
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp W0m2_product
    funext x; unfold wTermM rM; ring
  rw [odd_assembly rescale_rM hW f3_durfee]
  have hphi : phiS = ip 1 1 2 * ip 1 1 2 * ip (-1) 2 2 := gauss_phi.symm
  have hG : Wv * phiS = ip 1 1 2 ^ 3 * Th := by
    rw [hphi, hWv]
    have hu : ip (-1) 2 2 * Ring.inverse (ip (-1) 2 2) = 1 :=
      Ring.mul_inverse_cancel _ (isUnit_ip _ (by norm_num) (by norm_num))
    linear_combination (ip 1 1 2 ^ 3 * Th) * hu
  rw [hG]

/-- The `f_{(-2,2,-1)}` summand `p^{2E(n)}/((p⁴;p⁴)_{n₁}(p⁴;p⁴)_{n₂}(p²;p²)_{n₃})`. -/
noncomputable def n3T (n : ℕ × ℕ × ℕ) : ℤ⟦X⟧ :=
  (X : ℤ⟦X⟧) ^ (2 * (2 * (n.1 : ℤ) ^ 2 + 2 * (n.2.1 : ℤ) ^ 2 + (n.2.2 : ℤ) ^ 2 -
      2 * n.1 * n.2.1 - 2 * n.2.1 * n.2.2 - 2 * n.1 + 2 * n.2.1 - n.2.2)).toNat *
    Ring.inverse ((∏ i ∈ range n.1, (1 - X ^ (4 * (i + 1)))) *
      (∏ i ∈ range n.2.1, (1 - X ^ (4 * (i + 1)))) * (∏ i ∈ range n.2.2, (1 - X ^ (2 * (i + 1)))))

lemma n3_exp (n1 n2 n3 : ℕ) :
    2 * (2 * (n1 : ℤ) ^ 2 + 2 * (n2 : ℤ) ^ 2 + (n3 : ℤ) ^ 2 - 2 * n1 * n2 - 2 * n2 * n3 -
      2 * n1 + 2 * n2 - n3) + 2 =
    2 * ((n1 : ℤ) ^ 2 + ((n1 : ℤ) - n2 - 1) ^ 2 + ((n2 : ℤ) - n3) ^ 2) - 2 * n3 := by ring

lemma f3C_eq (n1 n2 n3 : ℕ) : f3C (n3, n1, n2) = X ^ 2 * n3T (n1, n2, n3) := by
  simp only [f3C, pF3, n3T, Xz]
  rw [fp_neg_one_eq 4, fp_neg_one_eq 4, fp_neg_one_eq 2]
  have h0 := n3_exp n1 n2 n3
  have hE : 0 ≤ 2 * (2 * (n1 : ℤ) ^ 2 + 2 * (n2 : ℤ) ^ 2 + (n3 : ℤ) ^ 2 - 2 * n1 * n2 - 2 * n2 * n3 -
      2 * n1 + 2 * n2 - n3) := by
    have a1 := zle_sqE (n1 : ℤ)
    have a2 := zle_sqE ((n1 : ℤ) - n2)
    have a3 := zle_sqE ((n3 : ℤ) - n2)
    nlinarith
  have ex : (2 * ((n1 : ℤ) ^ 2 + ((n1 : ℤ) - n2 - 1) ^ 2 + ((n2 : ℤ) - n3) ^ 2) - 2 * n3).toNat =
      2 + (2 * (2 * (n1 : ℤ) ^ 2 + 2 * (n2 : ℤ) ^ 2 + (n3 : ℤ) ^ 2 - 2 * n1 * n2 - 2 * n2 * n3 -
        2 * n1 + 2 * n2 - n3)).toNat := by omega
  rw [ex, pow_add, Ring.mul_inverse_rev ((∏ i ∈ range n1, (1 - (X : ℤ⟦X⟧) ^ (4 * (i + 1)))) *
      ∏ i ∈ range n2, (1 - (X : ℤ⟦X⟧) ^ (4 * (i + 1))))]
  ring

lemma summable_n3T : Summable n3T := by
  let e : ℕ × ℕ × ℕ ≃ ℕ × ℕ × ℕ :=
    { toFun := fun n ↦ (n.2.2, n.1, n.2.1), invFun := fun x ↦ (x.2.1, x.2.2, x.1),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have h : Summable (fun n ↦ X ^ 2 * n3T n) := by
    rw [← e.symm.summable_iff]
    refine (congrArg Summable ?_).mp summable_f3C
    funext x; obtain ⟨n3, n1, n2⟩ := x
    show f3C (n3, n1, n2) = X ^ 2 * n3T (n1, n2, n3)
    exact f3C_eq n1 n2 n3
  exact summable_of_X_pow_mul 2 h

/-- **(B₃,T₁), `B = (-2,2,-1)`** (G8 Theorem 4(iii)), explicit form. With `p = X`:
`2p (p⁴;p⁴)_∞ ∑_{n∈ℕ³} p^{2(2n₁²+2n₂²+n₃²-2n₁n₂-2n₂n₃-2n₁+2n₂-n₃)}/((p⁴;p⁴)_{n₁}(p⁴;p⁴)_{n₂}(p²;p²)_{n₃})
  = (G₂+G₃)(p) - (G₂+G₃)(-p)`, `G_c(p) = (-p;p²)_∞³ Θ_c(p)`. -/
theorem b3t1_N3m :
    2 * X * ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (4 + 4 * i))) * ∑' n : ℕ × ℕ × ℕ,
        (X : ℤ⟦X⟧) ^ (2 * (2 * (n.1 : ℤ) ^ 2 + 2 * (n.2.1 : ℤ) ^ 2 + (n.2.2 : ℤ) ^ 2 -
          2 * n.1 * n.2.1 - 2 * n.2.1 * n.2.2 - 2 * n.1 + 2 * n.2.1 - n.2.2)).toNat *
        Ring.inverse ((∏ i ∈ range n.1, (1 - X ^ (4 * (i + 1)))) *
          (∏ i ∈ range n.2.1, (1 - X ^ (4 * (i + 1)))) * (∏ i ∈ range n.2.2, (1 - X ^ (2 * (i + 1))))))
      = ((∏' i, (1 + (X : ℤ⟦X⟧) ^ (1 + 2 * i))) ^ 3 * ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (2 + 9 * i))) *
          (∏' i, (1 - (X : ℤ⟦X⟧) ^ (7 + 9 * i))) * (∏' i, (1 - (X : ℤ⟦X⟧) ^ (9 + 9 * i)))) +
        (∏' i, (1 + (X : ℤ⟦X⟧) ^ (1 + 2 * i))) ^ 3 * ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (3 + 9 * i))) *
          (∏' i, (1 - (X : ℤ⟦X⟧) ^ (6 + 9 * i))) * (∏' i, (1 - (X : ℤ⟦X⟧) ^ (9 + 9 * i))))) -
        rescale (-1 : ℤ) ((∏' i, (1 + (X : ℤ⟦X⟧) ^ (1 + 2 * i))) ^ 3 *
          ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (2 + 9 * i))) * (∏' i, (1 - (X : ℤ⟦X⟧) ^ (7 + 9 * i))) *
            (∏' i, (1 - (X : ℤ⟦X⟧) ^ (9 + 9 * i)))) +
          (∏' i, (1 + (X : ℤ⟦X⟧) ^ (1 + 2 * i))) ^ 3 *
          ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (3 + 9 * i))) * (∏' i, (1 - (X : ℤ⟦X⟧) ^ (6 + 9 * i))) *
            (∏' i, (1 - (X : ℤ⟦X⟧) ^ (9 + 9 * i))))) := by
  simp only [← ip_one_eq_tprod', ← ip_neg_one_eq_tprod']
  have hS : ∑' x, f3C x = X ^ 2 * ∑' n, n3T n := by
    let e : ℕ × ℕ × ℕ ≃ ℕ × ℕ × ℕ :=
      { toFun := fun n ↦ (n.2.2, n.1, n.2.1), invFun := fun x ↦ (x.2.1, x.2.2, x.1),
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← e.tsum_eq f3C, ← summable_n3T.tsum_mul_left]
    congr 1; funext n; obtain ⟨n1, n2, n3⟩ := n; exact f3C_eq n1 n2 n3
  have h := b3t1_N3m_ip
  rw [hS, mul_add] at h
  have hX : (X : ℤ⟦X⟧) ≠ 0 := X_ne_zero
  apply mul_left_cancel₀ hX
  change X * (2 * X * (ip (-1) 4 4 * ∑' n, n3T n)) = _
  linear_combination h

/-- **The fourth (B₃,T₁) function** (G8 Theorem 4; preprint `thm:B3T1`, `N₃`), explicit form.
With `p = X`, `N₃ = f_{(-2,2,-1)} - f_{(2,-2,1)}`:
`2p (p⁴;p⁴)_∞ N₃(p²) = G₃(p) - G₃(-p)`, `G₃(p) = (-p;p²)_∞³ (p³,p⁶,p⁹;p⁹)_∞ = (-p;p²)_∞³ (p³;p³)_∞`. -/
theorem b3t1_N3 :
    2 * X * ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (4 + 4 * i))) * (∑' n : ℕ × ℕ × ℕ,
        (X : ℤ⟦X⟧) ^ (2 * (2 * (n.1 : ℤ) ^ 2 + 2 * (n.2.1 : ℤ) ^ 2 + (n.2.2 : ℤ) ^ 2 -
          2 * n.1 * n.2.1 - 2 * n.2.1 * n.2.2 - 2 * n.1 + 2 * n.2.1 - n.2.2)).toNat *
        Ring.inverse ((∏ i ∈ range n.1, (1 - X ^ (4 * (i + 1)))) *
          (∏ i ∈ range n.2.1, (1 - X ^ (4 * (i + 1)))) * (∏ i ∈ range n.2.2, (1 - X ^ (2 * (i + 1))))) -
      ∑' n : ℕ × ℕ × ℕ,
        (X : ℤ⟦X⟧) ^ (2 * (2 * (n.1 : ℤ) ^ 2 + 2 * (n.2.1 : ℤ) ^ 2 + (n.2.2 : ℤ) ^ 2 -
          2 * n.1 * n.2.1 - 2 * n.2.1 * n.2.2 + 2 * n.1 - 2 * n.2.1 + n.2.2)).toNat *
        Ring.inverse ((∏ i ∈ range n.1, (1 - X ^ (4 * (i + 1)))) *
          (∏ i ∈ range n.2.1, (1 - X ^ (4 * (i + 1)))) * (∏ i ∈ range n.2.2, (1 - X ^ (2 * (i + 1)))))))
      = (∏' i, (1 + (X : ℤ⟦X⟧) ^ (1 + 2 * i))) ^ 3 * ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (3 + 9 * i))) *
          (∏' i, (1 - (X : ℤ⟦X⟧) ^ (6 + 9 * i))) * (∏' i, (1 - (X : ℤ⟦X⟧) ^ (9 + 9 * i)))) -
        rescale (-1 : ℤ) ((∏' i, (1 + (X : ℤ⟦X⟧) ^ (1 + 2 * i))) ^ 3 *
          ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (3 + 9 * i))) * (∏' i, (1 - (X : ℤ⟦X⟧) ^ (6 + 9 * i))) *
            (∏' i, (1 - (X : ℤ⟦X⟧) ^ (9 + 9 * i))))) := by
  have h3 := b3t1_N3m
  have h2 := b3t1_N2
  rw [map_add] at h3
  linear_combination h3 - h2

end QSeries
end Ramanujan
