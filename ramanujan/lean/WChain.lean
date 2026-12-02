import QCV

/-!
# The chain form of `W_{0,0}` and G6's Theorem 2

`W(p) = ∑_{k,j ≥ 0} p^{k²+2j²} (-p²;p²)_{k+j} / ((p⁴;p⁴)_k (p⁴;p⁴)_j)
      = (-p;p²)_∞ (p⁴,p⁵,p⁹;p⁹)_∞ / (p²;p²)_∞` (`W00_product`).
Proof: q-Chu–Vandermonde on `(-x;x)_{k+j}/((-x;x)_k(-x;x)_j)` (`x = p²`), Euler on the `k`-sum, and
the double-sum identity `b3t1_doubleSum`.
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

lemma fpq1 (n : ℕ) : fp 1 2 2 n = qpo (X ^ 2) (-X ^ 2) n := by
  unfold fp qpo; exact prod_congr rfl fun i _ ↦ by ring
lemma fpq2 (n : ℕ) : fp (-1) 2 2 n = qpo (X ^ 2) (X ^ 2) n := by
  unfold fp qpo; exact prod_congr rfl fun i _ ↦ by ring
lemma fp44_split (n : ℕ) : fp (-1) 4 4 n = fp (-1) 2 2 n * fp 1 2 2 n := by
  unfold fp; rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ ↦ by ring

/-- The q-Chu–Vandermonde term at `t = x = X²`, `a = -x`. -/
noncomputable def cvW (k j i : ℕ) : ℤ⟦X⟧ :=
  (-1) ^ i * X ^ (2 * i ^ 2) *
    Ring.inverse (fp (-1) 2 2 i * fp 1 2 2 i * fp (-1) 2 2 (k - i) * fp (-1) 2 2 (j - i))

lemma cvT_W (k j i : ℕ) : cvT (X ^ 2) (-X ^ 2) k j i = cvW k j i := by
  unfold cvT cvW
  rw [← fpq2, ← fpq1, ← fpq2, ← fpq2, neg_pow, ← pow_mul, ← pow_mul]
  have := two_mul_tri_add i
  have e : (X : ℤ⟦X⟧) ^ (2 * i) * X ^ (2 * (2 * tri i)) = X ^ (2 * i ^ 2) := by
    rw [← pow_add]; congr 1; rw [sq]; nlinarith
  linear_combination ((-1) ^ i * Ring.inverse (fp (-1) 2 2 i * fp 1 2 2 i * fp (-1) 2 2 (k - i) *
    fp (-1) 2 2 (j - i))) * e

/-- q-Chu–Vandermonde in the form used for `W`. -/
lemma qcv_W (k j : ℕ) :
    fp 1 2 2 (k + j) * Ring.inverse (fp (-1) 4 4 k * fp (-1) 4 4 j) =
      ∑ i ∈ range (min k j + 1), cvW k j i := by
  have ht : constantCoeff (X ^ 2 : ℤ⟦X⟧) = 0 := by simp
  have ha : constantCoeff (-X ^ 2 : ℤ⟦X⟧) = 0 := by simp
  have key : ∀ m n, n ≤ m → fp 1 2 2 (m + n) * Ring.inverse (fp (-1) 4 4 m * fp (-1) 4 4 n) =
      ∑ i ∈ range (n + 1), cvW m n i := by
    intro m n hnm
    have h := qChuVandermonde ht ha m n hnm
    simp only [cvT_W] at h
    rw [h, ← fpq1, ← fpq1, ← fpq1, ← fpq2, ← fpq2, fp44_split, fp44_split]
    congr 1; ring
  rcases le_total j k with h | h
  · rw [min_eq_right h]; exact key k j h
  · rw [min_eq_left h, add_comm k j, mul_comm (fp (-1) 4 4 k), key j k h]
    apply sum_congr rfl; intro i _; unfold cvW; ring

/-- The summand of `W_{0,0}`: `p^{k²+2j²}(-p²;p²)_{k+j}/((p⁴;p⁴)_k(p⁴;p⁴)_j)`. -/
noncomputable def wTerm (q : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (q.1 ^ 2 + 2 * q.2 ^ 2) * fp 1 2 2 (q.1 + q.2) * Ring.inverse (fp (-1) 4 4 q.1 * fp (-1) 4 4 q.2)

/-- The triple sum after q-Chu–Vandermonde, indexed by `(i, a, b)`, `k = i + a`, `j = i + b`. -/
noncomputable def tW (q : ℕ × ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ ((q.1 + q.2.1) ^ 2 + 2 * (q.1 + q.2.2) ^ 2) * cvW (q.1 + q.2.1) (q.1 + q.2.2) q.1

/-- The double sum of G6's Remark, indexed by `(k, b)`, `n = k + b`. -/
noncomputable def fW (q : ℕ × ℕ) : ℤ⟦X⟧ :=
  (-1) ^ q.1 * X ^ (3 * q.1 ^ 2 + 2 * (q.1 + q.2) ^ 2) *
    Ring.inverse (fp (-1) 4 4 q.1 * fp 1 1 2 q.1 * fp (-1) 2 2 q.2)

def eW : ℕ × ℕ × ℕ ≃ Σ p : ℕ × ℕ, ↥(range (min p.1 p.2 + 1)) where
  toFun q := ⟨(q.1 + q.2.1, q.1 + q.2.2), ⟨q.1, by simp⟩⟩
  invFun x := (x.2.1, x.1.1 - x.2.1, x.1.2 - x.2.1)
  left_inv q := by
    obtain ⟨i, a, b⟩ := q
    simp
  right_inv x := by
    obtain ⟨⟨k, j⟩, ⟨i, hi⟩⟩ := x
    simp only [mem_range] at hi
    apply Sigma.subtype_ext
    · simp only [Prod.mk.injEq]; omega
    · rfl

lemma summable_tW : Summable tW := by
  apply summable_of_exp_bound (fun q ↦ (q.1 + q.2.1) ^ 2 + 2 * (q.1 + q.2.2) ^ 2 + 2 * q.1 ^ 2)
    (fun q ↦ (-1) ^ q.1 * Ring.inverse (fp (-1) 2 2 q.1 * fp 1 2 2 q.1 *
      fp (-1) 2 2 (q.1 + q.2.1 - q.1) * fp (-1) 2 2 (q.1 + q.2.2 - q.1)))
  · intro q; unfold tW cvW; rw [pow_add]; ring
  · intro m
    apply (range (m + 1) ×ˢ range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    have h1 := Nat.le_self_pow (n := 2) (by norm_num) (q.1 + q.2.1)
    have h2 := Nat.le_self_pow (n := 2) (by norm_num) (q.1 + q.2.2)
    refine ⟨by omega, by omega, by omega⟩

lemma summable_fW : Summable fW := by
  apply summable_of_exp_bound (fun q ↦ 3 * q.1 ^ 2 + 2 * (q.1 + q.2) ^ 2)
    (fun q ↦ (-1) ^ q.1 * Ring.inverse (fp (-1) 4 4 q.1 * fp 1 1 2 q.1 * fp (-1) 2 2 q.2))
  · intro q; unfold fW; ring
  · intro m
    apply (range (m + 1) ×ˢ range (m + 1)).finite_toSet.subset
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    have h2 := Nat.le_self_pow (n := 2) (by norm_num) (q.1 + q.2)
    refine ⟨by omega, by omega⟩

/-- Fibres of `tW` over `(k, j)` are the q-Chu–Vandermonde sums. -/
lemma hasSum_wTerm : HasSum wTerm (∑' q, tW q) := by
  have h1 := (eW.symm.hasSum_iff).mpr summable_tW.hasSum
  have h2 := h1.sigma (fun p ↦ hasSum_fintype _)
  convert h2 using 1
  funext p
  obtain ⟨k, j⟩ := p
  show wTerm (k, j) = ∑ b : ↥(range (min k j + 1)), tW ((b : ℕ), k - b, j - b)
  rw [Finset.sum_coe_sort (range (min k j + 1)) (fun i ↦ tW (i, k - i, j - i))]
  unfold wTerm
  rw [mul_assoc, qcv_W, mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  unfold tW
  simp only
  rw [show i + (k - i) = k by omega, show i + (j - i) = j by omega]

lemma qpo_negX (k : ℕ) : qpo (X ^ 2) (-X) k = fp 1 1 2 k := by
  unfold qpo fp; exact prod_congr rfl fun i _ ↦ by ring

lemma tW_fiber (i : ℕ) :
    HasSum (fun ab : ℕ × ℕ ↦ tW (i, ab)) (ip 1 1 2 * ∑' b, fW (i, b)) := by
  set u : ℕ → ℤ⟦X⟧ := fun a ↦ X ^ ((2 * i + 1) * a + 2 * tri a) * Ring.inverse (fp (-1) 2 2 a)
    with hu
  have hU : HasSum u (ip 1 (2 * i + 1) 2) := euler (2 * i + 1) (b := 2) two_pos
  have hV : HasSum (fun b ↦ fW (i, b)) (∑' b, fW (i, b)) := (summable_fW.prod_factor i).hasSum
  have hUV : Summable fun ab : ℕ × ℕ ↦ u ab.1 * fW (i, ab.2) := by
    apply summable_of_exp_bound (fun ab ↦ (2 * i + 1) * ab.1 + 2 * tri ab.1 +
        (3 * i ^ 2 + 2 * (i + ab.2) ^ 2))
      (fun ab ↦ Ring.inverse (fp (-1) 2 2 ab.1) * ((-1) ^ i *
        Ring.inverse (fp (-1) 4 4 i * fp 1 1 2 i * fp (-1) 2 2 ab.2)))
    · intro ab; simp only [hu, fW]; rw [pow_add]; ring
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
    simp only [tW, cvW, hu, fW]
    rw [show i + a - i = a by omega, show i + b - i = b by omega, fp44_split]
    have ee : (i + a) ^ 2 + 2 * (i + b) ^ 2 + 2 * i ^ 2 =
        (2 * i + 1) * a + 2 * tri a + (3 * i ^ 2 + 2 * (i + b) ^ 2) := by
      have := two_mul_tri_add a; rw [sq] at *; nlinarith
    have e : (X : ℤ⟦X⟧) ^ ((i + a) ^ 2 + 2 * (i + b) ^ 2) * X ^ (2 * i ^ 2) =
        X ^ ((2 * i + 1) * a + 2 * tri a) * X ^ (3 * i ^ 2 + 2 * (i + b) ^ 2) := by
      rw [← pow_add, ← pow_add, ee]
    have hf : IsUnit (fp 1 1 2 i) := isUnit_fp _ one_pos _ _
    have hfi : fp 1 1 2 i * Ring.inverse (fp 1 1 2 i) = 1 := Ring.mul_inverse_cancel _ hf
    simp only [Ring.mul_inverse_rev]
    linear_combination ((-1) ^ i * Ring.inverse (fp (-1) 2 2 b) * Ring.inverse (fp (-1) 2 2 a) *
      Ring.inverse (fp 1 2 2 i) * Ring.inverse (fp (-1) 2 2 i)) * e -
      ((-1) ^ i * Ring.inverse (fp (-1) 2 2 b) * Ring.inverse (fp (-1) 2 2 a) *
        Ring.inverse (fp 1 2 2 i) * Ring.inverse (fp (-1) 2 2 i) *
        X ^ ((2 * i + 1) * a + 2 * tri a) * X ^ (3 * i ^ 2 + 2 * (i + b) ^ 2)) * hfi
  · rw [hip]; ring

/-- **G6 Theorem 2 / preprint `W_{0,0}`**: `W(p) = (-p;p²)_∞ (p⁴,p⁵,p⁹;p⁹)_∞/(p²;p²)_∞`. -/
theorem W00_product :
    HasSum wTerm (ip 1 1 2 * (ip (-1) 4 9 * ip (-1) 5 9 * ip (-1) 9 9 * Ring.inverse (ip (-1) 2 2))) := by
  have h1 : HasSum (fun i ↦ ip 1 1 2 * ∑' b, fW (i, b)) (∑' q, tW q) := by
    have hsum : Summable (fun q : ℕ × (ℕ × ℕ) ↦ tW q) := summable_tW
    exact hsum.hasSum.prod_fiberwise tW_fiber
  have h2 : HasSum (fun i ↦ ip 1 1 2 * ∑' b, fW (i, b)) (ip 1 1 2 * ∑' q, fW q) :=
    (summable_fW.hasSum.prod_fiberwise (fun i ↦ (summable_fW.prod_factor i).hasSum)).mul_left _
  have h3 : HasSum (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fW c) (∑' q, fW q) :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      summable_fW.hasSum).sigma (fun n ↦ hasSum_fintype _)
  have h4 := b3t1_doubleSum
  have e : (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), fW c) = fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (2 * n ^ 2) *
      ∑ k ∈ range (n + 1), X ^ (2 * k ^ 2) * betaP2 X k * Ring.inverse (fp (-1) 2 2 (n - k)) := by
    funext n
    rw [Finset.sum_coe_sort (antidiagonal n) fW, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    simp only [fW, betaP2, qpo_negX]
    rw [show k + (n - k) = n by omega]
    simp only [Ring.mul_inverse_rev]
    rw [show (X : ℤ⟦X⟧) ^ (3 * k ^ 2 + 2 * n ^ 2) = X ^ (2 * n ^ 2) * X ^ (2 * k ^ 2) * X ^ (k ^ 2) by
      rw [← pow_add, ← pow_add]; ring_nf]
    ring
  rw [e] at h3
  have hv : ∑' q, fW q = ip (-1) 4 9 * ip (-1) 5 9 * ip (-1) 9 9 * Ring.inverse (ip (-1) 2 2) :=
    h3.unique h4
  rw [← hv, ← h1.unique h2]
  exact hasSum_wTerm

end QSeries
end Ramanujan
