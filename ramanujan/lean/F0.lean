import Durfee
import Mathlib.Data.Int.Interval

/-!
# (B3,T1), `B = 0`: the Durfee reduction of `f₀`

With `p = X`, `q = p²`, `Q = p⁴`:
`(Q;Q)_∞ f₀(q) = ∑_{k,j ≥ 0} q^{j²}(-q;q)_{k+j}/((Q;Q)_k(Q;Q)_j) · ∑_{m ∈ ℤ} q^{m² + (k+m)²}`
(`f0_durfee`). Together with `W00_product` this is G6's Theorem 1.
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

/-- `∑_{m∈ℤ} q^{m²+(k+m)²}` summand. -/
noncomputable def thT (k : ℕ) (m : ℤ) : ℤ⟦X⟧ := Xz (2 * (m ^ 2 + ((k : ℤ) + m) ^ 2))

lemma summable_thT (k : ℕ) : Summable (thT k) := by
  apply summable_of_exp_bound (fun m ↦ (2 * (m ^ 2 + ((k : ℤ) + m) ^ 2)).toNat) (fun _ ↦ 1)
  · intro m; simp [thT, Xz]
  · intro M
    apply (Finset.Icc (-(M : ℤ)) M).finite_toSet.subset
    intro m hm
    simp only [Set.mem_setOf_eq] at hm
    simp only [coe_Icc, Set.mem_Icc]
    have h1 : m ^ 2 ≤ (2 * (m ^ 2 + ((k : ℤ) + m) ^ 2)) := by nlinarith [sq_nonneg ((k : ℤ) + m)]
    have h2 : (2 * (m ^ 2 + ((k : ℤ) + m) ^ 2)) ≤ M := by omega
    constructor <;> nlinarith

/-- `P(c)` family: `q^{n₁² + (n₁-n₂)² + (n₂-c)²}/((Q;Q)_{n₁}(Q;Q)_{n₂})`. -/
noncomputable def pF (c : ℕ) (p : ℕ × ℕ) : ℤ⟦X⟧ :=
  Xz (2 * ((p.1 : ℤ) ^ 2 + ((p.1 : ℤ) - p.2) ^ 2 + ((p.2 : ℤ) - c) ^ 2)) *
    Ring.inverse (fp (-1) 4 4 p.1 * fp (-1) 4 4 p.2)

/-- The `ℤ × ℕ` family `(m, n) ↦ q^{m²} g_m(c)`-terms. -/
noncomputable def gZ (c : ℕ) (x : ℤ × ℕ) : ℤ⟦X⟧ := Xz (2 * x.1 ^ 2) * gt x.1 c x.2

def ιD : ℕ × ℕ → ℤ × ℕ := fun p ↦ ((p.1 : ℤ) - p.2, p.2)

lemma ιD_inj : Function.Injective ιD := by
  intro a b h
  simp only [ιD, Prod.mk.injEq] at h
  ext <;> omega

lemma gZ_comp (c : ℕ) : gZ c ∘ ιD = pF c := by
  funext p
  obtain ⟨n1, n2⟩ := p
  change gZ c ((n1 : ℤ) - n2, n2) = _
  unfold gZ gt pF
  rw [if_pos (by omega), show ((n2 : ℤ) + ((n1 : ℤ) - n2)).toNat = n1 by omega,
    ← mul_assoc, ← Xz_add (by positivity) (by positivity), mul_comm (fp (-1) 4 4 n2)]
  congr 2; ring

lemma gZ_out (c : ℕ) (x : ℤ × ℕ) (hx : x ∉ Set.range ιD) : gZ c x = 0 := by
  obtain ⟨m, n⟩ := x
  unfold gZ gt
  rw [if_neg, mul_zero]
  intro h
  apply hx
  refine ⟨(((n : ℤ) + m).toNat, n), ?_⟩
  show (((((n : ℤ) + m).toNat : ℕ) : ℤ) - n, n) = (m, n)
  rw [Int.toNat_of_nonneg h]
  simp

lemma summable_pF (c : ℕ) : Summable (pF c) := by
  apply summable_of_exp_bound
    (fun p ↦ (2 * ((p.1 : ℤ) ^ 2 + ((p.1 : ℤ) - p.2) ^ 2 + ((p.2 : ℤ) - c) ^ 2)).toNat)
    (fun p ↦ Ring.inverse (fp (-1) 4 4 p.1 * fp (-1) 4 4 p.2))
  · intro p; rfl
  · intro M
    apply (range (M + c + 1) ×ˢ range (M + c + 1)).finite_toSet.subset
    intro p hp
    have hE : 2 * ((p.1 : ℤ) ^ 2 + ((p.1 : ℤ) - p.2) ^ 2 + ((p.2 : ℤ) - c) ^ 2) ≤ M :=
      Int.toNat_le.mp hp
    have h1 := sq_nonneg ((p.1 : ℤ) - p.2)
    have h3 : (p.1 : ℤ) ≤ (p.1 : ℤ) ^ 2 := by nlinarith
    have h4 : (p.2 : ℤ) - c ≤ ((p.2 : ℤ) - c) ^ 2 := by nlinarith
    have h5 := sq_nonneg ((p.2 : ℤ) - c)
    have h6 := sq_nonneg (p.1 : ℤ)
    have b1 : (p.1 : ℤ) < M + c + 1 := by linarith
    have b2 : (p.2 : ℤ) < M + c + 1 := by linarith
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨by exact_mod_cast b1, by exact_mod_cast b2⟩

/-- **Durfee for fixed `c`**: `(Q;Q)_∞ P(c) = ∑_{k≤c} [c,k]_Q q^{(c-k)²} ∑_{m∈ℤ} q^{m²+(k+m)²}`. -/
lemma pF_durfee (c : ℕ) :
    ip (-1) 4 4 * ∑' p, pF c p =
      ∑ k ∈ range (c + 1), gq c k * Xz (2 * ((c : ℤ) - k) ^ 2) * ∑' m, thT k m := by
  have h1 : HasSum (gZ c) (∑' p, pF c p) := by
    rw [← ιD_inj.hasSum_iff (gZ_out c), gZ_comp]; exact (summable_pF c).hasSum
  have hf : ∀ m : ℤ, HasSum (fun n ↦ gZ c (m, n)) (Xz (2 * m ^ 2) * gD m c) := fun m ↦ by
    simp only [gZ]; exact (summable_gt m c).hasSum.mul_left (Xz (2 * m ^ 2))
  have h2 : HasSum (fun m : ℤ ↦ Xz (2 * m ^ 2) * gD m c) (∑' p, pF c p) := h1.prod_fiberwise hf
  have h3 : HasSum (fun m : ℤ ↦ Xz (2 * m ^ 2) * hq m c) (ip (-1) 4 4 * ∑' p, pF c p) := by
    have := h2.mul_left (ip (-1) 4 4)
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
    funext m; rw [← durfee_general]; ring
  have h4 : HasSum (fun m : ℤ ↦ ∑ k ∈ range (c + 1),
      gq c k * Xz (2 * ((c : ℤ) - k) ^ 2) * thT k m)
      (∑ k ∈ range (c + 1), gq c k * Xz (2 * ((c : ℤ) - k) ^ 2) * ∑' m, thT k m) :=
    hasSum_sum (fun k _ ↦ (summable_thT k).hasSum.mul_left _)
  refine h3.unique ((congrArg (fun f ↦ HasSum f _) ?_).mp h4)
  funext m
  unfold hq
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  unfold thT
  have e : Xz (2 * ((c : ℤ) - k) ^ 2) * Xz (2 * (m ^ 2 + ((k : ℤ) + m) ^ 2)) =
      Xz (2 * m ^ 2) * Xz (2 * (((c : ℤ) - k) ^ 2 + ((k : ℤ) + m) ^ 2)) := by
    rw [← Xz_add (by positivity) (by positivity), ← Xz_add (by positivity) (by positivity)]
    congr 1; ring
  linear_combination gq c k * e

/-- The `f₀` summand, indexed by `(n₃, (n₁, n₂))`. -/
noncomputable def f0C (x : ℕ × ℕ × ℕ) : ℤ⟦X⟧ := pF x.1 x.2 * Ring.inverse (fp (-1) 2 2 x.1)

lemma summable_f0C : Summable f0C := by
  apply summable_of_exp_bound
    (fun x ↦ (2 * ((x.2.1 : ℤ) ^ 2 + ((x.2.1 : ℤ) - x.2.2) ^ 2 + ((x.2.2 : ℤ) - x.1) ^ 2)).toNat)
    (fun x ↦ Ring.inverse (fp (-1) 4 4 x.2.1 * fp (-1) 4 4 x.2.2) * Ring.inverse (fp (-1) 2 2 x.1))
  · intro x; simp only [f0C, pF, Xz]; ring
  · intro M
    apply (range (M + 1) ×ˢ range (M + 1) ×ˢ range (M + 1)).finite_toSet.subset
    intro x hx
    have hE : 2 * ((x.2.1 : ℤ) ^ 2 + ((x.2.1 : ℤ) - x.2.2) ^ 2 + ((x.2.2 : ℤ) - x.1) ^ 2) ≤ M :=
      Int.toNat_le.mp hx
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

lemma X_pow_dvd_theta (k : ℕ) : (X : ℤ⟦X⟧) ^ (k ^ 2) ∣ ∑' m, thT k m := by
  apply X_pow_dvd_tsum (summable_thT k)
  intro m
  unfold thT Xz
  apply pow_dvd_pow
  have : ((k ^ 2 : ℕ) : ℤ) ≤ 2 * (m ^ 2 + ((k : ℤ) + m) ^ 2) := by
    push_cast; nlinarith [sq_nonneg ((k : ℤ) + 2 * m)]
  omega

/-- The `(k, j)` family `q^{j²}(-q;q)_{k+j}/((Q;Q)_k(Q;Q)_j) · ∑_m q^{m²+(k+m)²}`. -/
noncomputable def f0G (x : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * x.2 ^ 2) * fp 1 2 2 (x.1 + x.2) * Ring.inverse (fp (-1) 4 4 x.1 * fp (-1) 4 4 x.2) *
    ∑' m, thT x.1 m

lemma summable_f0G : Summable f0G := by
  choose y hy using fun k ↦ X_pow_dvd_theta k
  apply summable_of_exp_bound (fun x ↦ 2 * x.2 ^ 2 + x.1 ^ 2)
    (fun x ↦ fp 1 2 2 (x.1 + x.2) * Ring.inverse (fp (-1) 4 4 x.1 * fp (-1) 4 4 x.2) * y x.1)
  · intro x; simp only [f0G]; rw [hy x.1, pow_add]; ring
  · intro M
    apply (range (M + 1) ×ˢ range (M + 1)).finite_toSet.subset
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    have h1 := Nat.le_self_pow (n := 2) (by norm_num) x.1
    have h2 := Nat.le_self_pow (n := 2) (by norm_num) x.2
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    omega

/-- **Durfee reduction of `f₀`** (G6 §2 Step 1, preprint `lem:durfee` applied to `(B₃,T₁)`):
`(Q;Q)_∞ f₀(q) = ∑_{k,j} q^{j²}(-q;q)_{k+j}/((Q;Q)_k(Q;Q)_j) ∑_{m∈ℤ} q^{m²+(k+m)²}`. -/
theorem f0_durfee : HasSum f0G (ip (-1) 4 4 * ∑' x, f0C x) := by
  have hA : HasSum (fun c ↦ (∑' p, pF c p) * Ring.inverse (fp (-1) 2 2 c)) (∑' x, f0C x) :=
    summable_f0C.hasSum.prod_fiberwise (fun c ↦ by
      simp only [f0C]; exact (summable_pF c).hasSum.mul_right (Ring.inverse (fp (-1) 2 2 c)))
  have hB : HasSum (fun c ↦ Ring.inverse (fp (-1) 2 2 c) *
      ∑ k ∈ range (c + 1), gq c k * Xz (2 * ((c : ℤ) - k) ^ 2) * ∑' m, thT k m)
      (ip (-1) 4 4 * ∑' x, f0C x) := by
    have := hA.mul_left (ip (-1) 4 4)
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
    funext c; rw [← pF_durfee]; ring
  have hC := ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
    summable_f0G.hasSum).sigma (fun n ↦ hasSum_fintype _)
  have e : (fun n : ℕ ↦ ∑ c : ↥(antidiagonal n), (f0G ∘
      Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) ⟨n, c⟩) = fun c ↦ Ring.inverse (fp (-1) 2 2 c) *
      ∑ k ∈ range (c + 1), gq c k * Xz (2 * ((c : ℤ) - k) ^ 2) * ∑' m, thT k m := by
    funext n
    simp only [Function.comp, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [Finset.sum_coe_sort (antidiagonal n) f0G, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    simp only [f0G]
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
    linear_combination (-(X ^ (2 * (n - k) ^ 2) * fp 1 2 2 n *
      Ring.inverse (fp (-1) 4 4 k * fp (-1) 4 4 (n - k)) * ∑' m, thT k m)) * hu
  rw [e] at hC
  rw [hB.unique hC]
  exact summable_f0G.hasSum

end QSeries
end Ramanujan
