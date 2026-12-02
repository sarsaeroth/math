import DurfeeC
import B3T1

/-!
# (C3,T1), `B = 0`: the Durfee reduction `(q;q)_∞ f₀ = φ(q) U + Ψ(q) V`

Here `q = X`, `Q = q²`. The Nahm sum is
`f₀(q) = ∑_{n ∈ ℕ³} q^{n₁²+n₂²+2n₃²-n₁n₂-2n₂n₃}/((q;q)_{n₁}(q;q)_{n₂}(q²;q²)_{n₃})`,
and (preprint `eq:c3uv`, Table `tab:uv`, `B = (0,0,0)`)
`(q;q)_∞ f₀ = φ(q) U + Ψ(q) V` with `φ(q) = ∑_{r∈ℤ} q^{r²}`, `Ψ(q) = ∑_{r∈ℤ} q^{r²+r}`,
`U = ∑_{l,j} q^{2j²+l²}(q;q²)_{j+l}/((q;q)_{2l}(q;q)_{2j})`,
`V = ∑_{l,j} q^{2j²+2j+1+l²+l}(q;q²)_{j+l+1}/((q;q)_{2l+1}(q;q)_{2j+1})` (`f0C3_durfee`).
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

lemma two_hf_of (u v r : ℤ) (h : (u + v) % 2 = r) : 2 * hf u v = u ^ 2 + v ^ 2 + r := by
  rw [two_hf, h]

/-- The weight `x^{(m² - (m mod 2))/2}` attached to the diagonal `m = n₁ - n₂`. -/
def wC (m : ℤ) : ℤ := hf m 0 - m % 2

lemma two_wC (m : ℤ) : 2 * wC m = m ^ 2 - m % 2 := by
  unfold wC
  have := two_hf_of m 0 (m % 2) (by omega)
  linarith

lemma wC_nonneg (m : ℤ) : 0 ≤ wC m := by
  have h := two_wC m
  rcases (show m = 0 ∨ 1 ≤ m ∨ m ≤ -1 by omega) with h0 | h1 | h1
  · subst h0; simp at h; omega
  · have : 1 ≤ m ^ 2 := by nlinarith
    omega
  · have : 1 ≤ m ^ 2 := by nlinarith
    omega

/-- The `(n₁,n₂)` family for `n₃ = s`: `x^{n₁²-n₁n₂+n₂²-2sn₂+2s²}/((x;x)_{n₁}(x;x)_{n₂})`. -/
noncomputable def pFC (s : ℕ) (p : ℕ × ℕ) : ℤ⟦X⟧ :=
  Xz ((p.1 : ℤ) ^ 2 - p.1 * p.2 + (p.2 : ℤ) ^ 2 - 2 * s * p.2 + 2 * (s : ℤ) ^ 2) *
    Ring.inverse (fp (-1) 1 1 p.1 * fp (-1) 1 1 p.2)

/-- The `ℤ × ℕ` family. -/
noncomputable def gZC (s : ℕ) (x : ℤ × ℕ) : ℤ⟦X⟧ := Xz (wC x.1) * gtC x.1 (2 * s) x.2

lemma gZC_comp (s : ℕ) : gZC s ∘ ιD = pFC s := by
  funext p
  obtain ⟨n1, n2⟩ := p
  change gZC s ((n1 : ℤ) - n2, n2) = _
  unfold gZC gtC pFC
  rw [if_pos (by omega), show ((n2 : ℤ) + ((n1 : ℤ) - n2)).toNat = n1 by omega,
    ← mul_assoc, Xz_mul_Xz (wC_nonneg _) (hf_nonneg _ _), mul_comm (fp (-1) 1 1 n2)]
  congr 2
  have h1 := two_wC ((n1 : ℤ) - n2)
  have h2 := two_hf_of ((n2 : ℤ) + ((n1 : ℤ) - n2)) ((n2 : ℤ) - ((2 * s : ℕ) : ℤ))
    (((n1 : ℤ) - n2) % 2) (by push_cast; omega)
  push_cast at h1 h2 ⊢
  nlinarith

lemma gZC_out (s : ℕ) (x : ℤ × ℕ) (hx : x ∉ Set.range ιD) : gZC s x = 0 := by
  obtain ⟨m, n⟩ := x
  unfold gZC gtC
  rw [if_neg, mul_zero]
  intro h
  apply hx
  refine ⟨(((n : ℤ) + m).toNat, n), ?_⟩
  show (((((n : ℤ) + m).toNat : ℕ) : ℤ) - n, n) = (m, n)
  rw [Int.toNat_of_nonneg h]
  simp

lemma two_pFC_exp (s n1 n2 : ℕ) :
    2 * ((n1 : ℤ) ^ 2 - n1 * n2 + (n2 : ℤ) ^ 2 - 2 * s * n2 + 2 * (s : ℤ) ^ 2) =
      (n1 : ℤ) ^ 2 + ((n1 : ℤ) - n2) ^ 2 + ((n2 : ℤ) - 2 * s) ^ 2 := by ring

lemma summable_pFC (s : ℕ) : Summable (pFC s) := by
  apply summable_of_exp_bound
    (fun p ↦ ((p.1 : ℤ) ^ 2 - p.1 * p.2 + (p.2 : ℤ) ^ 2 - 2 * s * p.2 + 2 * (s : ℤ) ^ 2).toNat)
    (fun p ↦ Ring.inverse (fp (-1) 1 1 p.1 * fp (-1) 1 1 p.2))
  · intro p; rfl
  · intro M
    apply (range (4 * M + 1) ×ˢ range (4 * M + 1)).finite_toSet.subset
    intro p hp
    have hE := Int.toNat_le.mp hp
    have h0 := two_pFC_exp s p.1 p.2
    have h1 := sq_nonneg ((p.1 : ℤ) - p.2)
    have h3 : (p.1 : ℤ) ≤ (p.1 : ℤ) ^ 2 := by nlinarith
    have h4 : (p.2 : ℤ) - p.1 ≤ ((p.1 : ℤ) - p.2) ^ 2 := by nlinarith
    have h5 := sq_nonneg ((p.2 : ℤ) - 2 * s)
    have h6 := sq_nonneg (p.1 : ℤ)
    have b1 : (p.1 : ℤ) < 4 * M + 1 := by linarith
    have b2 : (p.2 : ℤ) < 4 * M + 1 := by linarith
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨by exact_mod_cast b1, by exact_mod_cast b2⟩

/-- `x^{wC m + hf(2s-k, k+m)}`, the theta summand. -/
noncomputable def thC (s k : ℕ) (m : ℤ) : ℤ⟦X⟧ := Xz (wC m + hf (2 * (s : ℤ) - k) ((k : ℤ) + m))

lemma summable_thC (s k : ℕ) : Summable (thC s k) := by
  apply summable_of_exp_bound (fun m ↦ (wC m + hf (2 * (s : ℤ) - k) ((k : ℤ) + m)).toNat) (fun _ ↦ 1)
  · intro m; simp [thC, Xz]
  · intro M
    apply (Finset.Icc (-(M + 1 : ℤ)) (M + 1)).finite_toSet.subset
    intro m hm
    simp only [Set.mem_setOf_eq] at hm
    simp only [coe_Icc, Set.mem_Icc]
    have hE := Int.toNat_le.mp hm
    have h1 := two_wC m
    have h2 := two_hf (2 * (s : ℤ) - k) ((k : ℤ) + m)
    have h3 := hf_nonneg (2 * (s : ℤ) - k) ((k : ℤ) + m)
    have h4 : 0 ≤ m % 2 ∧ m % 2 ≤ 1 := by omega
    constructor <;> nlinarith

/-- **Durfee for fixed `n₃ = s`** (coupling `c = 2s`). -/
lemma pFC_durfee (s : ℕ) :
    ip (-1) 1 1 * ∑' p, pFC s p =
      ∑ k ∈ range (2 * s + 1), gqC (2 * s) k * ∑' m, thC s k m := by
  have h1 : HasSum (gZC s) (∑' p, pFC s p) := by
    rw [← ιD_inj.hasSum_iff (gZC_out s), gZC_comp]; exact (summable_pFC s).hasSum
  have hf' : ∀ m : ℤ, HasSum (fun n ↦ gZC s (m, n)) (Xz (wC m) * gDC m (2 * s)) := fun m ↦ by
    simp only [gZC]; exact (summable_gtC m (2 * s)).hasSum.mul_left (Xz (wC m))
  have h2 : HasSum (fun m : ℤ ↦ Xz (wC m) * gDC m (2 * s)) (∑' p, pFC s p) := h1.prod_fiberwise hf'
  have h3 : HasSum (fun m : ℤ ↦ Xz (wC m) * hqC m (2 * s)) (ip (-1) 1 1 * ∑' p, pFC s p) := by
    have := h2.mul_left (ip (-1) 1 1)
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
    funext m; rw [← durfeeC_general]; ring
  have h4 : HasSum (fun m : ℤ ↦ ∑ k ∈ range (2 * s + 1), gqC (2 * s) k * thC s k m)
      (∑ k ∈ range (2 * s + 1), gqC (2 * s) k * ∑' m, thC s k m) :=
    hasSum_sum (fun k _ ↦ (summable_thC s k).hasSum.mul_left _)
  refine h3.unique ((congrArg (fun f ↦ HasSum f _) ?_).mp h4)
  funext m
  unfold hqC
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  unfold thC
  rw [mul_left_comm (Xz (wC m)), Xz_mul_Xz (wC_nonneg _) (hf_nonneg _ _)]
  push_cast
  try ring

/-- The `(C₃,T₁)` summand, indexed by `(n₃, (n₁, n₂))`. -/
noncomputable def f0CC (x : ℕ × ℕ × ℕ) : ℤ⟦X⟧ := pFC x.1 x.2 * Ring.inverse (fp (-1) 2 2 x.1)

lemma summable_f0CC : Summable f0CC := by
  apply summable_of_exp_bound
    (fun x ↦ ((x.2.1 : ℤ) ^ 2 - x.2.1 * x.2.2 + (x.2.2 : ℤ) ^ 2 - 2 * x.1 * x.2.2 +
      2 * (x.1 : ℤ) ^ 2).toNat)
    (fun x ↦ Ring.inverse (fp (-1) 1 1 x.2.1 * fp (-1) 1 1 x.2.2) * Ring.inverse (fp (-1) 2 2 x.1))
  · intro x; simp only [f0CC, pFC, Xz]; ring
  · intro M
    apply (range (6 * M + 1) ×ˢ range (6 * M + 1) ×ˢ range (6 * M + 1)).finite_toSet.subset
    intro x hx
    have hE := Int.toNat_le.mp hx
    have h0 := two_pFC_exp x.1 x.2.1 x.2.2
    have a1 : (x.2.1 : ℤ) ≤ (x.2.1 : ℤ) ^ 2 := by nlinarith
    have a2 : (x.2.2 : ℤ) - x.2.1 ≤ ((x.2.1 : ℤ) - x.2.2) ^ 2 := by nlinarith
    have a3 : 2 * (x.1 : ℤ) - x.2.2 ≤ ((x.2.2 : ℤ) - 2 * x.1) ^ 2 := by nlinarith
    have s1 := sq_nonneg ((x.2.1 : ℤ) - x.2.2)
    have s2 := sq_nonneg ((x.2.2 : ℤ) - 2 * x.1)
    have s3 := sq_nonneg (x.2.1 : ℤ)
    have s4 : (0 : ℤ) ≤ x.1 := by positivity
    have b1 : (x.1 : ℤ) < 6 * M + 1 := by linarith
    have b2 : (x.2.1 : ℤ) < 6 * M + 1 := by linarith
    have b3 : (x.2.2 : ℤ) < 6 * M + 1 := by linarith
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨by exact_mod_cast b1, by exact_mod_cast b2, by exact_mod_cast b3⟩

/-- Durfee reduction, first form: `(q;q)_∞ f₀ = ∑_s (Q;Q)_s^{-1} ∑_{k ≤ 2s} [2s,k] ∑_m thC s k m`. -/
lemma f0CC_durfee_aux : HasSum (fun s ↦ Ring.inverse (fp (-1) 2 2 s) *
      ∑ k ∈ range (2 * s + 1), gqC (2 * s) k * ∑' m, thC s k m) (ip (-1) 1 1 * ∑' x, f0CC x) := by
  have hA : HasSum (fun c ↦ (∑' p, pFC c p) * Ring.inverse (fp (-1) 2 2 c)) (∑' x, f0CC x) :=
    summable_f0CC.hasSum.prod_fiberwise (fun c ↦ by
      simp only [f0CC]; exact (summable_pFC c).hasSum.mul_right (Ring.inverse (fp (-1) 2 2 c)))
  have := hA.mul_left (ip (-1) 1 1)
  refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
  funext c; rw [← pFC_durfee]; ring

/-! ### The theta functions and the parity split -/

/-- `φ` as a sum over `ℤ`. -/
lemma hasSum_phiZ : HasSum (fun r : ℤ ↦ Xz (r ^ 2)) phiS := by
  unfold phiS
  have n1 := (summable_sq_pow (fun _ ↦ 1)).hasSum
  have m1 := (summable_sq_pow' (fun _ ↦ 1)).hasSum
  simp only [one_mul] at n1 m1
  apply HasSum.of_nat_of_neg_add_one
  · refine (congrArg (fun f ↦ HasSum f _) ?_).mp n1
    funext n; rw [show ((n : ℤ) ^ 2) = ((n ^ 2 : ℕ) : ℤ) by push_cast; ring, Xz_nat]
  · refine (congrArg (fun f ↦ HasSum f _) ?_).mp m1
    funext n; rw [show ((-((n : ℤ) + 1)) ^ 2) = (((n + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring, Xz_nat]

/-- `Ψ(q) = ∑_{r∈ℤ} q^{r²+r} = 2 ∑_{n ≥ 0} q^{n²+n}`. -/
noncomputable def psiS : ℤ⟦X⟧ := 2 * ∑' n : ℕ, (X : ℤ⟦X⟧) ^ (n ^ 2 + n)

lemma summable_psiN : Summable fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (n ^ 2 + n) := by
  apply summable_of_dvd; intro N
  filter_upwards [eventually_ge_atTop N] with n hn
  exact pow_dvd_pow _ (by nlinarith)

lemma hasSum_psiZ : HasSum (fun r : ℤ ↦ Xz (r ^ 2 + r)) psiS := by
  unfold psiS
  rw [two_mul]
  apply HasSum.of_nat_of_neg_add_one
  · refine (congrArg (fun f ↦ HasSum f _) ?_).mp summable_psiN.hasSum
    funext n; rw [show ((n : ℤ) ^ 2 + n) = ((n ^ 2 + n : ℕ) : ℤ) by push_cast; ring, Xz_nat]
  · refine (congrArg (fun f ↦ HasSum f _) ?_).mp summable_psiN.hasSum
    funext n
    rw [show ((-((n : ℤ) + 1)) ^ 2 + -((n : ℤ) + 1)) = ((n ^ 2 + n : ℕ) : ℤ) by push_cast; ring, Xz_nat]

lemma thC_even (j l : ℕ) (m : ℤ) :
    thC (j + l) (2 * l) m = X ^ (2 * j ^ 2 + l ^ 2) * Xz ((m + l) ^ 2) := by
  unfold thC
  rw [← Xz_nat, Xz_mul_Xz (by positivity) (by positivity)]
  congr 1
  have h1 := two_wC m
  have h2 := two_hf_of (2 * ((j + l : ℕ) : ℤ) - ((2 * l : ℕ) : ℤ)) (((2 * l : ℕ) : ℤ) + m) (m % 2)
    (by push_cast; omega)
  push_cast at h1 h2 ⊢
  nlinarith

lemma thC_odd (j l : ℕ) (m : ℤ) :
    thC (j + l + 1) (2 * l + 1) m = X ^ (2 * j ^ 2 + 2 * j + 1 + l ^ 2 + l) * Xz ((m + l) ^ 2 + (m + l)) := by
  unfold thC
  have hnn : 0 ≤ (m + l) ^ 2 + (m + l) := by nlinarith [sq_nonneg (2 * (m + l) + 1)]
  rw [← Xz_nat, Xz_mul_Xz (by positivity) hnn]
  congr 1
  have h1 := two_wC m
  have h2 := two_hf_of (2 * ((j + l + 1 : ℕ) : ℤ) - ((2 * l + 1 : ℕ) : ℤ)) (((2 * l + 1 : ℕ) : ℤ) + m)
    (m % 2) (by push_cast; omega)
  push_cast at h1 h2 ⊢
  nlinarith

lemma hasSum_thC_even (j l : ℕ) :
    HasSum (thC (j + l) (2 * l)) (X ^ (2 * j ^ 2 + l ^ 2) * phiS) := by
  have h := ((Equiv.addRight (l : ℤ)).hasSum_iff.mpr hasSum_phiZ).mul_left (X ^ (2 * j ^ 2 + l ^ 2))
  refine (congrArg (fun f ↦ HasSum f _) ?_).mp h
  funext m; rw [thC_even]; rfl

lemma hasSum_thC_odd (j l : ℕ) :
    HasSum (thC (j + l + 1) (2 * l + 1)) (X ^ (2 * j ^ 2 + 2 * j + 1 + l ^ 2 + l) * psiS) := by
  have h := ((Equiv.addRight (l : ℤ)).hasSum_iff.mpr hasSum_psiZ).mul_left
    (X ^ (2 * j ^ 2 + 2 * j + 1 + l ^ 2 + l))
  refine (congrArg (fun f ↦ HasSum f _) ?_).mp h
  funext m; rw [thC_odd]; rfl

lemma fp11_even (n : ℕ) : fp (-1) 1 1 (2 * n) = fp (-1) 1 2 n * fp (-1) 2 2 n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, fp_succ, fp_succ, ih, fp_succ, fp_succ]
    ring_nf

lemma fp11_odd (n : ℕ) : fp (-1) 1 1 (2 * n + 1) = fp (-1) 1 2 (n + 1) * fp (-1) 2 2 n := by
  rw [fp_succ, fp11_even, fp_succ]; ring_nf

/-- `U`-summand, indexed by `(l, j)`. -/
noncomputable def uT (p : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * p.2 ^ 2 + p.1 ^ 2) * fp (-1) 1 2 (p.2 + p.1) *
    Ring.inverse (fp (-1) 1 1 (2 * p.1) * fp (-1) 1 1 (2 * p.2))

/-- `V`-summand, indexed by `(l, j)` (the factor `q` included). -/
noncomputable def vT (p : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * p.2 ^ 2 + 2 * p.2 + 1 + p.1 ^ 2 + p.1) * fp (-1) 1 2 (p.2 + p.1 + 1) *
    Ring.inverse (fp (-1) 1 1 (2 * p.1 + 1) * fp (-1) 1 1 (2 * p.2 + 1))

lemma summable_uT : Summable uT := by
  apply summable_of_exp_bound (fun p ↦ 2 * p.2 ^ 2 + p.1 ^ 2)
    (fun p ↦ fp (-1) 1 2 (p.2 + p.1) * Ring.inverse (fp (-1) 1 1 (2 * p.1) * fp (-1) 1 1 (2 * p.2)))
  · intro p; simp only [uT]; ring
  · intro M
    apply (range (M + 1) ×ˢ range (M + 1)).finite_toSet.subset
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    have h1 := Nat.le_self_pow (n := 2) (by norm_num) x.1
    have h2 := Nat.le_self_pow (n := 2) (by norm_num) x.2
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    omega

lemma summable_vT : Summable vT := by
  apply summable_of_exp_bound (fun p ↦ 2 * p.2 ^ 2 + 2 * p.2 + 1 + p.1 ^ 2 + p.1)
    (fun p ↦ fp (-1) 1 2 (p.2 + p.1 + 1) *
      Ring.inverse (fp (-1) 1 1 (2 * p.1 + 1) * fp (-1) 1 1 (2 * p.2 + 1)))
  · intro p; simp only [vT]; ring
  · intro M
    apply (range (M + 1) ×ˢ range (M + 1)).finite_toSet.subset
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    omega

lemma term_even (j l : ℕ) :
    Ring.inverse (fp (-1) 2 2 (j + l)) * (gqC (2 * (j + l)) (2 * l) * ∑' m, thC (j + l) (2 * l) m) =
      uT (l, j) * phiS := by
  rw [(hasSum_thC_even j l).tsum_eq]
  unfold gqC uT
  rw [show 2 * (j + l) - 2 * l = 2 * j by omega, fp11_even (j + l)]
  simp only
  rw [add_comm j l]
  have hu : fp (-1) 2 2 (l + j) * Ring.inverse (fp (-1) 2 2 (l + j)) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_fp _ (by norm_num) _ _)
  linear_combination (fp (-1) 1 2 (l + j) * Ring.inverse (fp (-1) 1 1 (2 * l) * fp (-1) 1 1 (2 * j)) *
    X ^ (2 * j ^ 2 + l ^ 2) * phiS) * hu

lemma term_odd (j l : ℕ) :
    Ring.inverse (fp (-1) 2 2 (j + l + 1)) *
      (gqC (2 * (j + l + 1)) (2 * l + 1) * ∑' m, thC (j + l + 1) (2 * l + 1) m) = vT (l, j) * psiS := by
  rw [(hasSum_thC_odd j l).tsum_eq]
  unfold gqC vT
  rw [show 2 * (j + l + 1) - (2 * l + 1) = 2 * j + 1 by omega, fp11_even (j + l + 1)]
  simp only
  rw [show j + l + 1 = l + j + 1 by ring]
  have hu : fp (-1) 2 2 (l + j + 1) * Ring.inverse (fp (-1) 2 2 (l + j + 1)) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_fp _ (by norm_num) _ _)
  linear_combination (fp (-1) 1 2 (l + j + 1) *
    Ring.inverse (fp (-1) 1 1 (2 * l + 1) * fp (-1) 1 1 (2 * j + 1)) *
    X ^ (2 * j ^ 2 + 2 * j + 1 + l ^ 2 + l) * psiS) * hu

lemma sum_range_two_mul_succ (f : ℕ → ℤ⟦X⟧) (s : ℕ) :
    ∑ k ∈ range (2 * s + 1), f k = ∑ l ∈ range (s + 1), f (2 * l) + ∑ l ∈ range s, f (2 * l + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2 * (s + 1) + 1 = 2 * s + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun l ↦ f (2 * l)) (s + 1), sum_range_succ (fun l ↦ f (2 * l + 1)) s]
    rw [show 2 * s + 1 + 1 = 2 * (s + 1) by ring]
    ring

/-- **Durfee reduction for `(C₃,T₁)`, `B = 0`** (preprint `eq:c3uv`):
`(q;q)_∞ f₀(q) = φ(q) U + Ψ(q) V`. -/
theorem f0C3_durfee : ip (-1) 1 1 * ∑' x, f0CC x = phiS * ∑' p, uT p + psiS * ∑' p, vT p := by
  have hE : HasSum (fun n : ℕ ↦ ∑ l ∈ range (n + 1), uT (l, n - l) * phiS) ((∑' p, uT p) * phiS) := by
    have := ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      (summable_uT.hasSum.mul_right phiS)).sigma (fun n ↦ hasSum_fintype _)
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
    funext n
    simp only [Function.comp, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [Finset.sum_coe_sort (antidiagonal n) (fun c ↦ uT c * phiS),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  set g : ℕ → ℤ⟦X⟧ := fun n ↦ ∑ l ∈ range n, vT (l, n - 1 - l) * psiS with hg
  have hO : HasSum g ((∑' p, vT p) * psiS) := by
    have := ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      (summable_vT.hasSum.mul_right psiS)).sigma (fun n ↦ hasSum_fintype _)
    have h2 : HasSum (fun n : ℕ ↦ g (n + 1)) ((∑' p, vT p) * psiS) := by
      refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
      funext n
      simp only [Function.comp, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply, hg,
        Nat.add_sub_cancel]
      rw [Finset.sum_coe_sort (antidiagonal n) (fun c ↦ vT c * psiS),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h3 := (hasSum_nat_add_iff 1).mp h2
    have h0 : ∑ i ∈ range 1, g i = 0 := by simp [hg]
    rwa [h0, add_zero] at h3
  have hS := hE.add hO
  have e : (fun n : ℕ ↦ ∑ l ∈ range (n + 1), uT (l, n - l) * phiS + g n) = fun s ↦ Ring.inverse (fp (-1) 2 2 s) *
      ∑ k ∈ range (2 * s + 1), gqC (2 * s) k * ∑' m, thC s k m := by
    funext s
    simp only [hg]
    rw [sum_range_two_mul_succ, mul_add, mul_sum, mul_sum]
    congr 1
    · apply sum_congr rfl
      intro l hl
      rw [mem_range] at hl
      obtain ⟨j, rfl⟩ : ∃ j, s = j + l := ⟨s - l, by omega⟩
      rw [term_even, Nat.add_sub_cancel]
    · apply sum_congr rfl
      intro l hl
      rw [mem_range] at hl
      obtain ⟨j, rfl⟩ : ∃ j, s = j + l + 1 := ⟨s - l - 1, by omega⟩
      rw [show j + l + 1 - 1 - l = j by omega, term_odd]
  rw [e] at hS
  rw [f0CC_durfee_aux.unique hS]
  ring

end QSeries
end Ramanujan
