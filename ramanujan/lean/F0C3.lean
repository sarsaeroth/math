import C3T1B2

/-!
# (C3,T1), `B = (1,-1,2)`: the Durfee reduction `q (q;q)_∞ f = φ(q) U'' + Ψ(q) V''`

`q = X`, `f = ∑_{n∈ℕ³} q^{n₁²+n₂²+2n₃²-n₁n₂-2n₂n₃+n₁-n₂+2n₃}/((q;q)_{n₁}(q;q)_{n₂}(q²;q²)_{n₃})`.
The linear term shifts the theta index by `B₁ = +1`; one extra factor `q` keeps the diagonal weight
`x^{⌈(m+1)²/2⌉}` a power series, and the factor `q^{2n₃}` is carried along. With (G8 Theorem 1,
row `(1,-1,2)`, both times `q`)
`U'' = ∑_{l,j} q^{2j²+4j+l²+2l+3}(q;q²)_{j+l+1}/((q;q)_{2l+1}(q;q)_{2j+1})`,
`V'' = ∑_{l,j} q^{2j²+2j+l²+l+1}(q;q²)_{j+l}/((q;q)_{2l}(q;q)_{2j})`:
`(q;q)_∞ · q f = φ(q) U'' + Ψ(q) V''` (`f0E_durfee`).
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

/-- `q ·` (summand) for fixed `n₃ = s`, including `q^{2s}`. -/
noncomputable def pFE (s : ℕ) (p : ℕ × ℕ) : ℤ⟦X⟧ :=
  Xz ((p.1 : ℤ) ^ 2 - p.1 * p.2 + (p.2 : ℤ) ^ 2 - 2 * s * p.2 + 2 * (s : ℤ) ^ 2 + p.1 - p.2 +
      2 * s + 1) *
    Ring.inverse (fp (-1) 1 1 p.1 * fp (-1) 1 1 p.2)

lemma two_pFE_exp (s n1 n2 : ℕ) :
    2 * ((n1 : ℤ) ^ 2 - n1 * n2 + (n2 : ℤ) ^ 2 - 2 * s * n2 + 2 * (s : ℤ) ^ 2 + n1 - n2 + 2 * s + 1) =
      (n1 : ℤ) ^ 2 + ((n1 : ℤ) - n2 + 1) ^ 2 + ((n2 : ℤ) - 2 * s) ^ 2 + 4 * s + 1 := by ring

lemma hfE_nonneg (m : ℤ) (s : ℕ) : 0 ≤ hf (m + 1) 0 + 2 * (s : ℤ) := by
  have := hf_nonneg (m + 1) 0; omega

noncomputable def gZE (s : ℕ) (x : ℤ × ℕ) : ℤ⟦X⟧ :=
  Xz (hf (x.1 + 1) 0 + 2 * (s : ℤ)) * gtC x.1 (2 * s) x.2

lemma gZE_comp (s : ℕ) : gZE s ∘ ιD = pFE s := by
  funext p
  obtain ⟨n1, n2⟩ := p
  change gZE s ((n1 : ℤ) - n2, n2) = _
  unfold gZE gtC pFE
  rw [if_pos (by omega), show ((n2 : ℤ) + ((n1 : ℤ) - n2)).toNat = n1 by omega,
    ← mul_assoc, Xz_mul_Xz (hfE_nonneg _ _) (hf_nonneg _ _), mul_comm (fp (-1) 1 1 n2)]
  congr 2
  have h1 := two_hf_of ((n1 : ℤ) - n2 + 1) 0 (((n1 : ℤ) - n2 + 1) % 2) (by omega)
  have h2 := two_hf_of ((n2 : ℤ) + ((n1 : ℤ) - n2)) ((n2 : ℤ) - ((2 * s : ℕ) : ℤ))
    (1 - ((n1 : ℤ) - n2 + 1) % 2) (by push_cast; omega)
  push_cast at h1 h2 ⊢
  nlinarith

lemma gZE_out (s : ℕ) (x : ℤ × ℕ) (hx : x ∉ Set.range ιD) : gZE s x = 0 := by
  obtain ⟨m, n⟩ := x
  unfold gZE gtC
  rw [if_neg, mul_zero]
  intro h
  apply hx
  refine ⟨(((n : ℤ) + m).toNat, n), ?_⟩
  show (((((n : ℤ) + m).toNat : ℕ) : ℤ) - n, n) = (m, n)
  rw [Int.toNat_of_nonneg h]
  simp

lemma summable_pFE (s : ℕ) : Summable (pFE s) := by
  apply summable_of_exp_bound
    (fun p ↦ ((p.1 : ℤ) ^ 2 - p.1 * p.2 + (p.2 : ℤ) ^ 2 - 2 * s * p.2 + 2 * (s : ℤ) ^ 2 +
      p.1 - p.2 + 2 * s + 1).toNat)
    (fun p ↦ Ring.inverse (fp (-1) 1 1 p.1 * fp (-1) 1 1 p.2))
  · intro p; rfl
  · intro M
    apply (range (4 * M + 1) ×ˢ range (4 * M + 1)).finite_toSet.subset
    intro p hp
    have hE := Int.toNat_le.mp hp
    have h0 := two_pFE_exp s p.1 p.2
    have h1 := sq_nonneg ((p.1 : ℤ) - p.2 + 1)
    have h3 : (p.1 : ℤ) ≤ (p.1 : ℤ) ^ 2 := by nlinarith
    have h4 : (p.2 : ℤ) - p.1 - 1 ≤ ((p.1 : ℤ) - p.2 + 1) ^ 2 := by nlinarith
    have h5 := sq_nonneg ((p.2 : ℤ) - 2 * s)
    have h6 := sq_nonneg (p.1 : ℤ)
    have h7 : (0 : ℤ) ≤ s := by positivity
    have b1 : (p.1 : ℤ) < 4 * M + 1 := by linarith
    have b2 : (p.2 : ℤ) < 4 * M + 1 := by linarith
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨by exact_mod_cast b1, by exact_mod_cast b2⟩

/-- The theta summand `x^{hf(m+1,0) + 2s + hf(2s-k, k+m)}`. -/
noncomputable def thE (s k : ℕ) (m : ℤ) : ℤ⟦X⟧ :=
  Xz (hf (m + 1) 0 + 2 * (s : ℤ) + hf (2 * (s : ℤ) - k) ((k : ℤ) + m))

lemma summable_thE (s k : ℕ) : Summable (thE s k) := by
  apply summable_of_exp_bound
    (fun m ↦ (hf (m + 1) 0 + 2 * (s : ℤ) + hf (2 * (s : ℤ) - k) ((k : ℤ) + m)).toNat)
    (fun _ ↦ 1)
  · intro m; simp [thE, Xz]
  · intro M
    apply (Finset.Icc (-(2 * M + 1 : ℤ)) (2 * M + 1)).finite_toSet.subset
    intro m hm
    simp only [Set.mem_setOf_eq] at hm
    simp only [coe_Icc, Set.mem_Icc]
    have hE := Int.toNat_le.mp hm
    have h1 := two_hf (m + 1) 0
    have h3 := hf_nonneg (2 * (s : ℤ) - k) ((k : ℤ) + m)
    have h4 : 0 ≤ (m + 1 + 0) % 2 := by omega
    have h5 : (0 : ℤ) ≤ s := by positivity
    constructor <;> nlinarith

lemma pFE_durfee (s : ℕ) :
    ip (-1) 1 1 * ∑' p, pFE s p =
      ∑ k ∈ range (2 * s + 1), gqC (2 * s) k * ∑' m, thE s k m := by
  have h1 : HasSum (gZE s) (∑' p, pFE s p) := by
    rw [← ιD_inj.hasSum_iff (gZE_out s), gZE_comp]; exact (summable_pFE s).hasSum
  have hf' : ∀ m : ℤ, HasSum (fun n ↦ gZE s (m, n))
      (Xz (hf (m + 1) 0 + 2 * (s : ℤ)) * gDC m (2 * s)) := fun m ↦ by
    simp only [gZE]; exact (summable_gtC m (2 * s)).hasSum.mul_left _
  have h2 : HasSum (fun m : ℤ ↦ Xz (hf (m + 1) 0 + 2 * (s : ℤ)) * gDC m (2 * s)) (∑' p, pFE s p) :=
    h1.prod_fiberwise hf'
  have h3 : HasSum (fun m : ℤ ↦ Xz (hf (m + 1) 0 + 2 * (s : ℤ)) * hqC m (2 * s))
      (ip (-1) 1 1 * ∑' p, pFE s p) := by
    have := h2.mul_left (ip (-1) 1 1)
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
    funext m; rw [← durfeeC_general]; ring
  have h4 : HasSum (fun m : ℤ ↦ ∑ k ∈ range (2 * s + 1), gqC (2 * s) k * thE s k m)
      (∑ k ∈ range (2 * s + 1), gqC (2 * s) k * ∑' m, thE s k m) :=
    hasSum_sum (fun k _ ↦ (summable_thE s k).hasSum.mul_left _)
  refine h3.unique ((congrArg (fun f ↦ HasSum f _) ?_).mp h4)
  funext m
  unfold hqC
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  unfold thE
  rw [mul_left_comm (Xz (hf (m + 1) 0 + 2 * (s : ℤ))), Xz_mul_Xz (hfE_nonneg _ _) (hf_nonneg _ _)]
  push_cast
  try ring

/-- `q ·` the `(C₃,T₁)`, `B = (1,-1,2)` summand, indexed by `(n₃, (n₁, n₂))`. -/
noncomputable def f0E (x : ℕ × ℕ × ℕ) : ℤ⟦X⟧ := pFE x.1 x.2 * Ring.inverse (fp (-1) 2 2 x.1)

lemma summable_f0E : Summable f0E := by
  apply summable_of_exp_bound
    (fun x ↦ ((x.2.1 : ℤ) ^ 2 - x.2.1 * x.2.2 + (x.2.2 : ℤ) ^ 2 - 2 * x.1 * x.2.2 +
      2 * (x.1 : ℤ) ^ 2 + x.2.1 - x.2.2 + 2 * x.1 + 1).toNat)
    (fun x ↦ Ring.inverse (fp (-1) 1 1 x.2.1 * fp (-1) 1 1 x.2.2) * Ring.inverse (fp (-1) 2 2 x.1))
  · intro x; simp only [f0E, pFE, Xz]; ring
  · intro M
    apply (range (6 * M + 1) ×ˢ range (6 * M + 1) ×ˢ range (6 * M + 1)).finite_toSet.subset
    intro x hx
    have hE := Int.toNat_le.mp hx
    have h0 := two_pFE_exp x.1 x.2.1 x.2.2
    have a1 : (x.2.1 : ℤ) ≤ (x.2.1 : ℤ) ^ 2 := by nlinarith
    have a2 : (x.2.2 : ℤ) - x.2.1 - 1 ≤ ((x.2.1 : ℤ) - x.2.2 + 1) ^ 2 := by nlinarith
    have a3 : 2 * (x.1 : ℤ) - x.2.2 ≤ ((x.2.2 : ℤ) - 2 * x.1) ^ 2 := by nlinarith
    have s1 := sq_nonneg ((x.2.1 : ℤ) - x.2.2 + 1)
    have s2 := sq_nonneg ((x.2.2 : ℤ) - 2 * x.1)
    have s3 := sq_nonneg (x.2.1 : ℤ)
    have s4 : (0 : ℤ) ≤ x.1 := by positivity
    have b1 : (x.1 : ℤ) < 6 * M + 1 := by linarith
    have b2 : (x.2.1 : ℤ) < 6 * M + 1 := by linarith
    have b3 : (x.2.2 : ℤ) < 6 * M + 1 := by linarith
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨by exact_mod_cast b1, by exact_mod_cast b2, by exact_mod_cast b3⟩

lemma f0E_durfee_aux : HasSum (fun s ↦ Ring.inverse (fp (-1) 2 2 s) *
      ∑ k ∈ range (2 * s + 1), gqC (2 * s) k * ∑' m, thE s k m) (ip (-1) 1 1 * ∑' x, f0E x) := by
  have hA : HasSum (fun c ↦ (∑' p, pFE c p) * Ring.inverse (fp (-1) 2 2 c)) (∑' x, f0E x) :=
    summable_f0E.hasSum.prod_fiberwise (fun c ↦ by
      simp only [f0E]; exact (summable_pFE c).hasSum.mul_right (Ring.inverse (fp (-1) 2 2 c)))
  have := hA.mul_left (ip (-1) 1 1)
  refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
  funext c; rw [← pFE_durfee]; ring

lemma thE_odd (j l : ℕ) (m : ℤ) :
    thE (j + l + 1) (2 * l + 1) m =
      X ^ (2 * j ^ 2 + 4 * j + l ^ 2 + 2 * l + 3) * Xz ((m + ((l : ℤ) + 1)) ^ 2) := by
  unfold thE
  rw [← Xz_nat, Xz_mul_Xz (by positivity) (by positivity)]
  congr 1
  have h1 := two_hf_of (m + 1) 0 ((m + 1) % 2) (by omega)
  have h2 := two_hf_of (2 * ((j + l + 1 : ℕ) : ℤ) - ((2 * l + 1 : ℕ) : ℤ)) (((2 * l + 1 : ℕ) : ℤ) + m)
    (1 - (m + 1) % 2) (by push_cast; omega)
  push_cast at h1 h2 ⊢
  nlinarith

lemma thE_even (j l : ℕ) (m : ℤ) :
    thE (j + l) (2 * l) m =
      X ^ (2 * j ^ 2 + 2 * j + l ^ 2 + l + 1) * Xz ((m + (l : ℤ)) ^ 2 + (m + (l : ℤ))) := by
  unfold thE
  have hnn : 0 ≤ (m + (l : ℤ)) ^ 2 + (m + (l : ℤ)) := by
    nlinarith [sq_nonneg (2 * (m + (l : ℤ)) + 1)]
  rw [← Xz_nat, Xz_mul_Xz (by positivity) hnn]
  congr 1
  have h1 := two_hf_of (m + 1) 0 ((m + 1) % 2) (by omega)
  have h2 := two_hf_of (2 * ((j + l : ℕ) : ℤ) - ((2 * l : ℕ) : ℤ)) (((2 * l : ℕ) : ℤ) + m)
    (1 - (m + 1) % 2) (by push_cast; omega)
  push_cast at h1 h2 ⊢
  nlinarith

lemma hasSum_thE_odd (j l : ℕ) :
    HasSum (thE (j + l + 1) (2 * l + 1)) (X ^ (2 * j ^ 2 + 4 * j + l ^ 2 + 2 * l + 3) * phiS) := by
  have h := ((Equiv.addRight ((l : ℤ) + 1)).hasSum_iff.mpr hasSum_phiZ).mul_left
    (X ^ (2 * j ^ 2 + 4 * j + l ^ 2 + 2 * l + 3))
  refine (congrArg (fun f ↦ HasSum f _) ?_).mp h
  funext m; rw [thE_odd]; rfl

lemma hasSum_thE_even (j l : ℕ) :
    HasSum (thE (j + l) (2 * l)) (X ^ (2 * j ^ 2 + 2 * j + l ^ 2 + l + 1) * psiS) := by
  have h := ((Equiv.addRight (l : ℤ)).hasSum_iff.mpr hasSum_psiZ).mul_left
    (X ^ (2 * j ^ 2 + 2 * j + l ^ 2 + l + 1))
  refine (congrArg (fun f ↦ HasSum f _) ?_).mp h
  funext m; rw [thE_even]; rfl

/-- `U''`-summand, indexed by `(l, j)` (odd Durfee index `k = 2l+1`; includes `q` and `q^{2n₃}`). -/
noncomputable def u3T (p : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * p.2 ^ 2 + 4 * p.2 + p.1 ^ 2 + 2 * p.1 + 3) * fp (-1) 1 2 (p.2 + p.1 + 1) *
    Ring.inverse (fp (-1) 1 1 (2 * p.1 + 1) * fp (-1) 1 1 (2 * p.2 + 1))

/-- `V''`-summand, indexed by `(l, j)` (even Durfee index `k = 2l`; includes `q` and `q^{2n₃}`). -/
noncomputable def v3T (p : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * p.2 ^ 2 + 2 * p.2 + p.1 ^ 2 + p.1 + 1) * fp (-1) 1 2 (p.2 + p.1) *
    Ring.inverse (fp (-1) 1 1 (2 * p.1) * fp (-1) 1 1 (2 * p.2))

lemma summable_u3T : Summable u3T := by
  apply summable_of_exp_bound (fun p ↦ 2 * p.2 ^ 2 + 4 * p.2 + p.1 ^ 2 + 2 * p.1 + 3)
    (fun p ↦ fp (-1) 1 2 (p.2 + p.1 + 1) *
      Ring.inverse (fp (-1) 1 1 (2 * p.1 + 1) * fp (-1) 1 1 (2 * p.2 + 1)))
  · intro p; simp only [u3T]; ring
  · intro M
    apply (range (M + 1) ×ˢ range (M + 1)).finite_toSet.subset
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    omega

lemma summable_v3T : Summable v3T := by
  apply summable_of_exp_bound (fun p ↦ 2 * p.2 ^ 2 + 2 * p.2 + p.1 ^ 2 + p.1 + 1)
    (fun p ↦ fp (-1) 1 2 (p.2 + p.1) * Ring.inverse (fp (-1) 1 1 (2 * p.1) * fp (-1) 1 1 (2 * p.2)))
  · intro p; simp only [v3T]; ring
  · intro M
    apply (range (M + 1) ×ˢ range (M + 1)).finite_toSet.subset
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    omega

lemma term_evenE (j l : ℕ) :
    Ring.inverse (fp (-1) 2 2 (j + l)) * (gqC (2 * (j + l)) (2 * l) * ∑' m, thE (j + l) (2 * l) m) =
      v3T (l, j) * psiS := by
  rw [(hasSum_thE_even j l).tsum_eq]
  unfold gqC v3T
  rw [show 2 * (j + l) - 2 * l = 2 * j by omega, fp11_even (j + l)]
  simp only
  rw [add_comm j l]
  have hu : fp (-1) 2 2 (l + j) * Ring.inverse (fp (-1) 2 2 (l + j)) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_fp _ (by norm_num) _ _)
  linear_combination (fp (-1) 1 2 (l + j) * Ring.inverse (fp (-1) 1 1 (2 * l) * fp (-1) 1 1 (2 * j)) *
    X ^ (2 * j ^ 2 + 2 * j + l ^ 2 + l + 1) * psiS) * hu

lemma term_oddE (j l : ℕ) :
    Ring.inverse (fp (-1) 2 2 (j + l + 1)) *
      (gqC (2 * (j + l + 1)) (2 * l + 1) * ∑' m, thE (j + l + 1) (2 * l + 1) m) = u3T (l, j) * phiS := by
  rw [(hasSum_thE_odd j l).tsum_eq]
  unfold gqC u3T
  rw [show 2 * (j + l + 1) - (2 * l + 1) = 2 * j + 1 by omega, fp11_even (j + l + 1)]
  simp only
  rw [show j + l + 1 = l + j + 1 by ring]
  have hu : fp (-1) 2 2 (l + j + 1) * Ring.inverse (fp (-1) 2 2 (l + j + 1)) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_fp _ (by norm_num) _ _)
  linear_combination (fp (-1) 1 2 (l + j + 1) *
    Ring.inverse (fp (-1) 1 1 (2 * l + 1) * fp (-1) 1 1 (2 * j + 1)) *
    X ^ (2 * j ^ 2 + 4 * j + l ^ 2 + 2 * l + 3) * phiS) * hu

/-- **Durfee reduction for `(C₃,T₁)`, `B = (1,-1,2)`**: `(q;q)_∞ · q f = φ(q) U'' + Ψ(q) V''`. -/
theorem f0E_durfee : ip (-1) 1 1 * ∑' x, f0E x = phiS * ∑' p, u3T p + psiS * ∑' p, v3T p := by
  have hE : HasSum (fun n : ℕ ↦ ∑ l ∈ range (n + 1), v3T (l, n - l) * psiS) ((∑' p, v3T p) * psiS) := by
    have := ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      (summable_v3T.hasSum.mul_right psiS)).sigma (fun n ↦ hasSum_fintype _)
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
    funext n
    simp only [Function.comp, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [Finset.sum_coe_sort (antidiagonal n) (fun c ↦ v3T c * psiS),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  set g : ℕ → ℤ⟦X⟧ := fun n ↦ ∑ l ∈ range n, u3T (l, n - 1 - l) * phiS with hg
  have hO : HasSum g ((∑' p, u3T p) * phiS) := by
    have := ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      (summable_u3T.hasSum.mul_right phiS)).sigma (fun n ↦ hasSum_fintype _)
    have h2 : HasSum (fun n : ℕ ↦ g (n + 1)) ((∑' p, u3T p) * phiS) := by
      refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
      funext n
      simp only [Function.comp, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply, hg,
        Nat.add_sub_cancel]
      rw [Finset.sum_coe_sort (antidiagonal n) (fun c ↦ u3T c * phiS),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h3 := (hasSum_nat_add_iff 1).mp h2
    have h0 : ∑ i ∈ range 1, g i = 0 := by simp [hg]
    rwa [h0, add_zero] at h3
  have hS := hE.add hO
  have e : (fun n : ℕ ↦ ∑ l ∈ range (n + 1), v3T (l, n - l) * psiS + g n) = fun s ↦
      Ring.inverse (fp (-1) 2 2 s) * ∑ k ∈ range (2 * s + 1), gqC (2 * s) k * ∑' m, thE s k m := by
    funext s
    simp only [hg]
    rw [sum_range_two_mul_succ, mul_add, mul_sum, mul_sum]
    congr 1
    · apply sum_congr rfl
      intro l hl
      rw [mem_range] at hl
      obtain ⟨j, rfl⟩ : ∃ j, s = j + l := ⟨s - l, by omega⟩
      rw [term_evenE, Nat.add_sub_cancel]
    · apply sum_congr rfl
      intro l hl
      rw [mem_range] at hl
      obtain ⟨j, rfl⟩ : ∃ j, s = j + l + 1 := ⟨s - l - 1, by omega⟩
      rw [show j + l + 1 - 1 - l = j by omega, term_oddE]
  rw [e] at hS
  rw [f0E_durfee_aux.unique hS]
  ring

end QSeries
end Ramanujan
