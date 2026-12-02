import C3T1A1

/-!
# (C3,T1), `B = (0,-1,2)`: the Durfee reduction `q (q;q)_∞ f = φ(q) U* + Ψ(q) V*`

`q = X`, `f = ∑_{n∈ℕ³} q^{n₁²+n₂²+2n₃²-n₁n₂-2n₂n₃-n₂+2n₃}/((q;q)_{n₁}(q;q)_{n₂}(q²;q²)_{n₃})`.
Here `c = 2n₃ + 1` (G3 Step 1). One extra factor `q` makes the diagonal weight `x^{hf(m,0)}`. With
`U* = ∑_{l,j} q^{2j²+2j+l²+1}(q;q²)_{j+l+1}/((q;q)_{2l}(q;q)_{2j+1})`,
`V* = ∑_{l,j} q^{2j²+l²+l+1}(q;q²)_{j+l+1}/((q;q)_{2l+1}(q;q)_{2j})`:
`(q;q)_∞ · q f = φ(q) U* + Ψ(q) V*` (`f0F_durfee`).
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

/-- `q ·` (summand) for fixed `n₃ = s`. -/
noncomputable def pFF (s : ℕ) (p : ℕ × ℕ) : ℤ⟦X⟧ :=
  Xz ((p.1 : ℤ) ^ 2 - p.1 * p.2 + (p.2 : ℤ) ^ 2 - 2 * s * p.2 + 2 * (s : ℤ) ^ 2 - p.2 + 2 * s + 1) *
    Ring.inverse (fp (-1) 1 1 p.1 * fp (-1) 1 1 p.2)

lemma two_pFF_exp (s n1 n2 : ℕ) :
    2 * ((n1 : ℤ) ^ 2 - n1 * n2 + (n2 : ℤ) ^ 2 - 2 * s * n2 + 2 * (s : ℤ) ^ 2 - n2 + 2 * s + 1) =
      (n1 : ℤ) ^ 2 + ((n1 : ℤ) - n2) ^ 2 + ((n2 : ℤ) - 2 * s - 1) ^ 2 + 1 := by ring

noncomputable def gZF (s : ℕ) (x : ℤ × ℕ) : ℤ⟦X⟧ := Xz (hf x.1 0) * gtC x.1 (2 * s + 1) x.2

lemma gZF_comp (s : ℕ) : gZF s ∘ ιD = pFF s := by
  funext p
  obtain ⟨n1, n2⟩ := p
  change gZF s ((n1 : ℤ) - n2, n2) = _
  unfold gZF gtC pFF
  rw [if_pos (by omega), show ((n2 : ℤ) + ((n1 : ℤ) - n2)).toNat = n1 by omega,
    ← mul_assoc, Xz_mul_Xz (hf_nonneg _ _) (hf_nonneg _ _), mul_comm (fp (-1) 1 1 n2)]
  congr 2
  have h1 := two_hf_of ((n1 : ℤ) - n2) 0 (((n1 : ℤ) - n2) % 2) (by omega)
  have h2 := two_hf_of ((n2 : ℤ) + ((n1 : ℤ) - n2)) ((n2 : ℤ) - ((2 * s + 1 : ℕ) : ℤ))
    (1 - ((n1 : ℤ) - n2) % 2) (by push_cast; omega)
  push_cast at h1 h2 ⊢
  nlinarith

lemma gZF_out (s : ℕ) (x : ℤ × ℕ) (hx : x ∉ Set.range ιD) : gZF s x = 0 := by
  obtain ⟨m, n⟩ := x
  unfold gZF gtC
  rw [if_neg, mul_zero]
  intro h
  apply hx
  refine ⟨(((n : ℤ) + m).toNat, n), ?_⟩
  show (((((n : ℤ) + m).toNat : ℕ) : ℤ) - n, n) = (m, n)
  rw [Int.toNat_of_nonneg h]
  simp

lemma summable_pFF (s : ℕ) : Summable (pFF s) := by
  apply summable_of_exp_bound
    (fun p ↦ ((p.1 : ℤ) ^ 2 - p.1 * p.2 + (p.2 : ℤ) ^ 2 - 2 * s * p.2 + 2 * (s : ℤ) ^ 2 -
      p.2 + 2 * s + 1).toNat)
    (fun p ↦ Ring.inverse (fp (-1) 1 1 p.1 * fp (-1) 1 1 p.2))
  · intro p; rfl
  · intro M
    apply (range (4 * M + 1) ×ˢ range (4 * M + 1)).finite_toSet.subset
    intro p hp
    have hE := Int.toNat_le.mp hp
    have h0 := two_pFF_exp s p.1 p.2
    have h1 := sq_nonneg ((p.1 : ℤ) - p.2)
    have h3 : (p.1 : ℤ) ≤ (p.1 : ℤ) ^ 2 := by nlinarith
    have h4 : (p.2 : ℤ) - p.1 ≤ ((p.1 : ℤ) - p.2) ^ 2 := by nlinarith
    have h5 := sq_nonneg ((p.2 : ℤ) - 2 * s - 1)
    have h6 := sq_nonneg (p.1 : ℤ)
    have b1 : (p.1 : ℤ) < 4 * M + 1 := by linarith
    have b2 : (p.2 : ℤ) < 4 * M + 1 := by linarith
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨by exact_mod_cast b1, by exact_mod_cast b2⟩

/-- The theta summand `x^{hf(m,0) + hf(2s+1-k, k+m)}`. -/
noncomputable def thF (s k : ℕ) (m : ℤ) : ℤ⟦X⟧ := Xz (hf m 0 + hf (2 * (s : ℤ) + 1 - k) ((k : ℤ) + m))

lemma summable_thF (s k : ℕ) : Summable (thF s k) := by
  apply summable_of_exp_bound (fun m ↦ (hf m 0 + hf (2 * (s : ℤ) + 1 - k) ((k : ℤ) + m)).toNat)
    (fun _ ↦ 1)
  · intro m; simp [thF, Xz]
  · intro M
    apply (Finset.Icc (-(2 * M + 1 : ℤ)) (2 * M + 1)).finite_toSet.subset
    intro m hm
    simp only [Set.mem_setOf_eq] at hm
    simp only [coe_Icc, Set.mem_Icc]
    have hE := Int.toNat_le.mp hm
    have h1 := two_hf m 0
    have h3 := hf_nonneg (2 * (s : ℤ) + 1 - k) ((k : ℤ) + m)
    have h4 : 0 ≤ (m + 0) % 2 := by omega
    constructor <;> nlinarith

lemma pFF_durfee (s : ℕ) :
    ip (-1) 1 1 * ∑' p, pFF s p =
      ∑ k ∈ range (2 * s + 1 + 1), gqC (2 * s + 1) k * ∑' m, thF s k m := by
  have h1 : HasSum (gZF s) (∑' p, pFF s p) := by
    rw [← ιD_inj.hasSum_iff (gZF_out s), gZF_comp]; exact (summable_pFF s).hasSum
  have hf' : ∀ m : ℤ, HasSum (fun n ↦ gZF s (m, n)) (Xz (hf m 0) * gDC m (2 * s + 1)) := fun m ↦ by
    simp only [gZF]; exact (summable_gtC m (2 * s + 1)).hasSum.mul_left _
  have h2 : HasSum (fun m : ℤ ↦ Xz (hf m 0) * gDC m (2 * s + 1)) (∑' p, pFF s p) :=
    h1.prod_fiberwise hf'
  have h3 : HasSum (fun m : ℤ ↦ Xz (hf m 0) * hqC m (2 * s + 1)) (ip (-1) 1 1 * ∑' p, pFF s p) := by
    have := h2.mul_left (ip (-1) 1 1)
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
    funext m; rw [← durfeeC_general]; ring
  have h4 : HasSum (fun m : ℤ ↦ ∑ k ∈ range (2 * s + 1 + 1), gqC (2 * s + 1) k * thF s k m)
      (∑ k ∈ range (2 * s + 1 + 1), gqC (2 * s + 1) k * ∑' m, thF s k m) :=
    hasSum_sum (fun k _ ↦ (summable_thF s k).hasSum.mul_left _)
  refine h3.unique ((congrArg (fun f ↦ HasSum f _) ?_).mp h4)
  funext m
  unfold hqC
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  unfold thF
  rw [mul_left_comm (Xz (hf m 0)), Xz_mul_Xz (hf_nonneg _ _) (hf_nonneg _ _)]
  push_cast
  try ring

/-- `q ·` the `(C₃,T₁)`, `B = (0,-1,2)` summand, indexed by `(n₃, (n₁, n₂))`. -/
noncomputable def f0F (x : ℕ × ℕ × ℕ) : ℤ⟦X⟧ := pFF x.1 x.2 * Ring.inverse (fp (-1) 2 2 x.1)

lemma summable_f0F : Summable f0F := by
  apply summable_of_exp_bound
    (fun x ↦ ((x.2.1 : ℤ) ^ 2 - x.2.1 * x.2.2 + (x.2.2 : ℤ) ^ 2 - 2 * x.1 * x.2.2 +
      2 * (x.1 : ℤ) ^ 2 - x.2.2 + 2 * x.1 + 1).toNat)
    (fun x ↦ Ring.inverse (fp (-1) 1 1 x.2.1 * fp (-1) 1 1 x.2.2) * Ring.inverse (fp (-1) 2 2 x.1))
  · intro x; simp only [f0F, pFF, Xz]; ring
  · intro M
    apply (range (6 * M + 1) ×ˢ range (6 * M + 1) ×ˢ range (6 * M + 1)).finite_toSet.subset
    intro x hx
    have hE := Int.toNat_le.mp hx
    have h0 := two_pFF_exp x.1 x.2.1 x.2.2
    have a1 : (x.2.1 : ℤ) ≤ (x.2.1 : ℤ) ^ 2 := by nlinarith
    have a2 : (x.2.2 : ℤ) - x.2.1 ≤ ((x.2.1 : ℤ) - x.2.2) ^ 2 := by nlinarith
    have a3 : 2 * (x.1 : ℤ) + 1 - x.2.2 ≤ ((x.2.2 : ℤ) - 2 * x.1 - 1) ^ 2 := by nlinarith
    have s1 := sq_nonneg ((x.2.1 : ℤ) - x.2.2)
    have s2 := sq_nonneg ((x.2.2 : ℤ) - 2 * x.1 - 1)
    have s3 := sq_nonneg (x.2.1 : ℤ)
    have s4 : (0 : ℤ) ≤ x.1 := by positivity
    have b1 : (x.1 : ℤ) < 6 * M + 1 := by linarith
    have b2 : (x.2.1 : ℤ) < 6 * M + 1 := by linarith
    have b3 : (x.2.2 : ℤ) < 6 * M + 1 := by linarith
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨by exact_mod_cast b1, by exact_mod_cast b2, by exact_mod_cast b3⟩

lemma f0F_durfee_aux : HasSum (fun s ↦ Ring.inverse (fp (-1) 2 2 s) *
      ∑ k ∈ range (2 * s + 1 + 1), gqC (2 * s + 1) k * ∑' m, thF s k m) (ip (-1) 1 1 * ∑' x, f0F x) := by
  have hA : HasSum (fun c ↦ (∑' p, pFF c p) * Ring.inverse (fp (-1) 2 2 c)) (∑' x, f0F x) :=
    summable_f0F.hasSum.prod_fiberwise (fun c ↦ by
      simp only [f0F]; exact (summable_pFF c).hasSum.mul_right (Ring.inverse (fp (-1) 2 2 c)))
  have := hA.mul_left (ip (-1) 1 1)
  refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
  funext c; rw [← pFF_durfee]; ring

lemma thF_even (j l : ℕ) (m : ℤ) :
    thF (j + l) (2 * l) m = X ^ (2 * j ^ 2 + 2 * j + l ^ 2 + 1) * Xz ((m + (l : ℤ)) ^ 2) := by
  unfold thF
  rw [← Xz_nat, Xz_mul_Xz (by positivity) (by positivity)]
  congr 1
  have h1 := two_hf_of m 0 (m % 2) (by omega)
  have h2 := two_hf_of (2 * ((j + l : ℕ) : ℤ) + 1 - ((2 * l : ℕ) : ℤ)) (((2 * l : ℕ) : ℤ) + m)
    (1 - m % 2) (by push_cast; omega)
  push_cast at h1 h2 ⊢
  nlinarith

lemma thF_odd (j l : ℕ) (m : ℤ) :
    thF (j + l) (2 * l + 1) m =
      X ^ (2 * j ^ 2 + l ^ 2 + l + 1) * Xz ((m + (l : ℤ)) ^ 2 + (m + (l : ℤ))) := by
  unfold thF
  have hnn : 0 ≤ (m + (l : ℤ)) ^ 2 + (m + (l : ℤ)) := by
    nlinarith [sq_nonneg (2 * (m + (l : ℤ)) + 1)]
  rw [← Xz_nat, Xz_mul_Xz (by positivity) hnn]
  congr 1
  have h1 := two_hf_of m 0 (m % 2) (by omega)
  have h2 := two_hf_of (2 * ((j + l : ℕ) : ℤ) + 1 - ((2 * l + 1 : ℕ) : ℤ)) (((2 * l + 1 : ℕ) : ℤ) + m)
    (1 - m % 2) (by push_cast; omega)
  push_cast at h1 h2 ⊢
  nlinarith

lemma hasSum_thF_even (j l : ℕ) :
    HasSum (thF (j + l) (2 * l)) (X ^ (2 * j ^ 2 + 2 * j + l ^ 2 + 1) * phiS) := by
  have h := ((Equiv.addRight (l : ℤ)).hasSum_iff.mpr hasSum_phiZ).mul_left
    (X ^ (2 * j ^ 2 + 2 * j + l ^ 2 + 1))
  refine (congrArg (fun f ↦ HasSum f _) ?_).mp h
  funext m; rw [thF_even]; rfl

lemma hasSum_thF_odd (j l : ℕ) :
    HasSum (thF (j + l) (2 * l + 1)) (X ^ (2 * j ^ 2 + l ^ 2 + l + 1) * psiS) := by
  have h := ((Equiv.addRight (l : ℤ)).hasSum_iff.mpr hasSum_psiZ).mul_left
    (X ^ (2 * j ^ 2 + l ^ 2 + l + 1))
  refine (congrArg (fun f ↦ HasSum f _) ?_).mp h
  funext m; rw [thF_odd]; rfl

/-- `U*`-summand, indexed by `(l, j)` (even Durfee index `k = 2l`; includes the factor `q`). -/
noncomputable def u4D (p : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * p.2 ^ 2 + 2 * p.2 + p.1 ^ 2 + 1) * fp (-1) 1 2 (p.2 + p.1 + 1) *
    Ring.inverse (fp (-1) 1 1 (2 * p.1) * fp (-1) 1 1 (2 * p.2 + 1))

/-- `V*`-summand, indexed by `(l, j)` (odd Durfee index `k = 2l+1`; includes the factor `q`). -/
noncomputable def v4D (p : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * p.2 ^ 2 + p.1 ^ 2 + p.1 + 1) * fp (-1) 1 2 (p.2 + p.1 + 1) *
    Ring.inverse (fp (-1) 1 1 (2 * p.1 + 1) * fp (-1) 1 1 (2 * p.2))

lemma summable_u4D : Summable u4D := by
  apply summable_of_exp_bound (fun p ↦ 2 * p.2 ^ 2 + 2 * p.2 + p.1 ^ 2 + 1)
    (fun p ↦ fp (-1) 1 2 (p.2 + p.1 + 1) *
      Ring.inverse (fp (-1) 1 1 (2 * p.1) * fp (-1) 1 1 (2 * p.2 + 1)))
  · intro p; simp only [u4D]; ring
  · intro M
    apply (range (M + 1) ×ˢ range (M + 1)).finite_toSet.subset
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    have h1 := Nat.le_self_pow (n := 2) (by norm_num) x.1
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    omega

lemma summable_v4D : Summable v4D := by
  apply summable_of_exp_bound (fun p ↦ 2 * p.2 ^ 2 + p.1 ^ 2 + p.1 + 1)
    (fun p ↦ fp (-1) 1 2 (p.2 + p.1 + 1) *
      Ring.inverse (fp (-1) 1 1 (2 * p.1 + 1) * fp (-1) 1 1 (2 * p.2)))
  · intro p; simp only [v4D]; ring
  · intro M
    apply (range (M + 1) ×ˢ range (M + 1)).finite_toSet.subset
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    have h2 := Nat.le_self_pow (n := 2) (by norm_num) x.2
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    omega

lemma term_evenF (j l : ℕ) :
    Ring.inverse (fp (-1) 2 2 (j + l)) *
      (gqC (2 * (j + l) + 1) (2 * l) * ∑' m, thF (j + l) (2 * l) m) = u4D (l, j) * phiS := by
  rw [(hasSum_thF_even j l).tsum_eq]
  unfold gqC u4D
  rw [show 2 * (j + l) + 1 - 2 * l = 2 * j + 1 by omega, fp11_odd (j + l)]
  simp only
  rw [show j + l + 1 = j + l + 1 from rfl]
  have hu : fp (-1) 2 2 (j + l) * Ring.inverse (fp (-1) 2 2 (j + l)) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_fp _ (by norm_num) _ _)
  linear_combination (fp (-1) 1 2 (j + l + 1) *
    Ring.inverse (fp (-1) 1 1 (2 * l) * fp (-1) 1 1 (2 * j + 1)) *
    X ^ (2 * j ^ 2 + 2 * j + l ^ 2 + 1) * phiS) * hu

lemma term_oddF (j l : ℕ) :
    Ring.inverse (fp (-1) 2 2 (j + l)) *
      (gqC (2 * (j + l) + 1) (2 * l + 1) * ∑' m, thF (j + l) (2 * l + 1) m) = v4D (l, j) * psiS := by
  rw [(hasSum_thF_odd j l).tsum_eq]
  unfold gqC v4D
  rw [show 2 * (j + l) + 1 - (2 * l + 1) = 2 * j by omega, fp11_odd (j + l)]
  simp only
  have hu : fp (-1) 2 2 (j + l) * Ring.inverse (fp (-1) 2 2 (j + l)) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_fp _ (by norm_num) _ _)
  linear_combination (fp (-1) 1 2 (j + l + 1) *
    Ring.inverse (fp (-1) 1 1 (2 * l + 1) * fp (-1) 1 1 (2 * j)) *
    X ^ (2 * j ^ 2 + l ^ 2 + l + 1) * psiS) * hu

lemma sum_range_two_mul_two (f : ℕ → ℤ⟦X⟧) (s : ℕ) :
    ∑ k ∈ range (2 * s + 1 + 1), f k =
      ∑ l ∈ range (s + 1), f (2 * l) + ∑ l ∈ range (s + 1), f (2 * l + 1) := by
  induction s with
  | zero => simp [sum_range_succ]
  | succ s ih =>
    rw [show 2 * (s + 1) + 1 + 1 = 2 * s + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun l ↦ f (2 * l)) (s + 1), sum_range_succ (fun l ↦ f (2 * l + 1)) (s + 1),
      show 2 * s + 1 + 1 = 2 * (s + 1) by ring]
    ring

/-- **Durfee reduction for `(C₃,T₁)`, `B = (0,-1,2)`** (G3 Step 1): `(q;q)_∞ · q f = φ U* + Ψ V*`. -/
theorem f0F_durfee : ip (-1) 1 1 * ∑' x, f0F x = phiS * ∑' p, u4D p + psiS * ∑' p, v4D p := by
  have hE : HasSum (fun n : ℕ ↦ ∑ l ∈ range (n + 1), u4D (l, n - l) * phiS) ((∑' p, u4D p) * phiS) := by
    have := ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      (summable_u4D.hasSum.mul_right phiS)).sigma (fun n ↦ hasSum_fintype _)
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
    funext n
    simp only [Function.comp, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [Finset.sum_coe_sort (antidiagonal n) (fun c ↦ u4D c * phiS),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hO : HasSum (fun n : ℕ ↦ ∑ l ∈ range (n + 1), v4D (l, n - l) * psiS) ((∑' p, v4D p) * psiS) := by
    have := ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      (summable_v4D.hasSum.mul_right psiS)).sigma (fun n ↦ hasSum_fintype _)
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
    funext n
    simp only [Function.comp, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [Finset.sum_coe_sort (antidiagonal n) (fun c ↦ v4D c * psiS),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hS := hE.add hO
  have e : (fun n : ℕ ↦ ∑ l ∈ range (n + 1), u4D (l, n - l) * phiS +
      ∑ l ∈ range (n + 1), v4D (l, n - l) * psiS) = fun s ↦
      Ring.inverse (fp (-1) 2 2 s) * ∑ k ∈ range (2 * s + 1 + 1), gqC (2 * s + 1) k * ∑' m, thF s k m := by
    funext s
    rw [sum_range_two_mul_two, mul_add, mul_sum, mul_sum]
    congr 1
    · apply sum_congr rfl
      intro l hl
      rw [mem_range] at hl
      obtain ⟨j, rfl⟩ : ∃ j, s = j + l := ⟨s - l, by omega⟩
      rw [term_evenF, Nat.add_sub_cancel]
    · apply sum_congr rfl
      intro l hl
      rw [mem_range] at hl
      obtain ⟨j, rfl⟩ : ∃ j, s = j + l := ⟨s - l, by omega⟩
      rw [term_oddF, Nat.add_sub_cancel]
  rw [e] at hS
  rw [f0F_durfee_aux.unique hS]
  ring

end QSeries
end Ramanujan
