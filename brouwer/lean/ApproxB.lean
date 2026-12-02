import Abebe
import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-!
# Weighted Gershgorin bound, Lew's Theorem 1.6, and approximate Conjecture B

Formalization of `brower/directions/11_second_pass.md` §2
(paper: `paper_simplicial/simplicial_brouwer.tex`, Lemma `lem:wg` and Theorem `thm:approxB`).

Notation as in `Abebe.lean`: `laplacian 𝓕 = ∑_{F ∈ 𝓕} b_F b_Fᵀ` indexed by all of `Finset V`,
`S_t = λ₁ + ⋯ + λ_t` with Mathlib's antitone `eigenvalues₀`, and
`ridgeDeg 𝓕 G = #{F ∈ 𝓕 | G is a codimension-one face of F}`.

* `topSum_le_weighted` / `weighted_gershgorin` (Lemma 2.1, weighted form): for weights
  `0 ≤ w_G ≤ 1` and `λ ≥ max_F ∑_{G ⊂ F} w_G d_G`, `S_t ≤ t λ + ∑_G (1 - w_G) d_G`.
* `weighted_gershgorin_min` (Lemma `lem:wg` as stated in the paper, `w_G = min(1, d/d_G)`).
* `lew_degree_sum` (Lew's Theorem 1.6): `S_t ≤ ∑_{G ∈ T} d_G` for a set `T` of at most `k t`
  ridges (so `S_t` is at most the sum of the `k t` largest ridge degrees).
* `approxB` / `approxB_shadow` (Theorem 2.2, combinatorial form):
  `S_t - (k-1) f ≤ #{F ∈ 𝓕 | all (k-1)-faces of F lie in T}` with `#T ≤ k t`; equivalently
  `S_t - (k-1) f ≤ #D` for some `D ⊆ 𝓕` with `#(∂ D) ≤ k t`.
* `approxB_KK` (Kruskal–Katona form, via Mathlib's `Finset.kruskal_katona`): the colex initial
  segment of `k`-sets of size `#D` has shadow of size `≤ k t`, i.e. `#D ≤ KK_k(k t)`.
* `approxB_lovasz` (Lovász form): if `k t < C(x, k-1)` with `k ≤ x ≤ #V`, then
  `S_t - (k-1) f < C(x, k)`.

The proof goes through the facet Gram matrix `∂ᵀ∂`, whose ordered eigenvalues coincide with those
of `∂∂ᵀ = laplacian 𝓕` because both are square matrices indexed by `Finset V` with the same
characteristic polynomial (`Matrix.charpoly_mul_comm`).
-/

open Finset Matrix

namespace Simplicial

/-! ### General tools -/

section Tools

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Equal characteristic polynomials give equal ordered eigenvalues. -/
lemma eigenvalues₀_eq_of_charpoly {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A.charpoly = B.charpoly) : hA.eigenvalues₀ = hB.eigenvalues₀ := by
  rw [← List.ofFn_inj, ← hA.sort_roots_charpoly_eq_eigenvalues₀,
    ← hB.sort_roots_charpoly_eq_eigenvalues₀, h]

/-- The quadratic form `xᵀ M x`. -/
def qf (M : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := x ⬝ᵥ (M *ᵥ x)

lemma qf_eq_sum (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    qf M x = ∑ i, ∑ j, x i * M i j * x j := by
  simp only [qf, dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma qf_add (M M' : Matrix ι ι ℝ) (x : ι → ℝ) : qf (M + M') x = qf M x + qf M' x := by
  simp only [qf, add_mulVec, dotProduct_add]

lemma qf_sub (M M' : Matrix ι ι ℝ) (x : ι → ℝ) : qf (M - M') x = qf M x - qf M' x := by
  simp only [qf, sub_mulVec, dotProduct_sub]

lemma qf_smul (c : ℝ) (M : Matrix ι ι ℝ) (x : ι → ℝ) : qf (c • M) x = c * qf M x := by
  simp only [qf, smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma qf_one (x : ι → ℝ) : qf 1 x = ∑ i, x i ^ 2 := by
  simp only [qf, one_mulVec, dotProduct, sq]

lemma qf_conj (S M : Matrix ι ι ℝ) (x : ι → ℝ) : qf (Sᵀ * M * S) x = qf M (S *ᵥ x) := by
  simp only [qf, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma one_sub_proj {R : Matrix ι ι ℝ} (hRs : Rᵀ = R) (hRi : R * R = R) :
    (1 - R)ᵀ = 1 - R ∧ (1 - R) * (1 - R) = 1 - R := by
  refine ⟨by rw [transpose_sub, transpose_one, hRs], ?_⟩
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hRi]; abel

/-- For an orthogonal projection, `xᵀ R x = ‖R x‖²`. -/
lemma qf_proj {R : Matrix ι ι ℝ} (hRs : Rᵀ = R) (hRi : R * R = R) (x : ι → ℝ) :
    qf R x = ∑ i, (R *ᵥ x) i ^ 2 := by
  have : R = Rᵀ * 1 * R := by rw [Matrix.mul_one, hRs, hRi]
  conv_lhs => rw [this]
  rw [qf_conj, qf_one]

lemma qf_proj_nonneg {R : Matrix ι ι ℝ} (hRs : Rᵀ = R) (hRi : R * R = R) (x : ι → ℝ) :
    0 ≤ qf R x := by
  rw [qf_proj hRs hRi]; exact sum_nonneg fun _ _ => sq_nonneg _

lemma qf_proj_le {R : Matrix ι ι ℝ} (hRs : Rᵀ = R) (hRi : R * R = R) (x : ι → ℝ) :
    qf R x ≤ ∑ i, x i ^ 2 := by
  obtain ⟨h1, h2⟩ := one_sub_proj hRs hRi
  have := qf_proj_nonneg h1 h2 x
  rw [qf_sub, qf_one] at this
  linarith

/-- For an orthogonal projection, `tr R = ∑_{i,j} R_{ij}²`. -/
lemma trace_proj {R : Matrix ι ι ℝ} (hRs : Rᵀ = R) (hRi : R * R = R) :
    R.trace = ∑ i, ∑ j, R i j ^ 2 := by
  conv_lhs => rw [← hRi]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sq, ← transpose_apply R j i, hRs]

/-- If `a² ∈ {0,1}` then `a² a = a`. -/
lemma sq_mul_self_of_idem (a : ℝ) (h : a ^ 2 * a ^ 2 = a ^ 2) : a ^ 2 * a = a := by
  have h2 : a ^ 2 * (a ^ 2 - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  rcases mul_eq_zero.1 h2 with h0 | h1
  · have : a = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h0
    simp [this]
  · rw [show a ^ 2 = 1 by linarith, one_mul]

end Tools

/-! ### The boundary matrix and the facet Gram matrix -/

section Gram

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Number of facets of `𝓕` containing `G` as a codimension-one face (the ridge degree `d_G`). -/
def ridgeDeg (𝓕 : Finset (Finset V)) (G : Finset V) : ℕ := #(𝓕.filter (IsCofacet G ·))

lemma ridgeDeg_eq_sum (𝓕 : Finset (Finset V)) (G : Finset V) :
    (ridgeDeg 𝓕 G : ℝ) = ∑ F ∈ 𝓕, ind G F := by
  unfold ridgeDeg ind; rw [sum_boole]

/-- The boundary matrix `∂`: rows are indexed by ridges `G`, columns by facets `F ∈ 𝓕`
(columns outside `𝓕` are zero). -/
noncomputable def bdryMat (𝓕 : Finset (Finset V)) : Matrix (Finset V) (Finset V) ℝ :=
  Matrix.of fun G F => if F ∈ 𝓕 then bdry F G else 0

variable (𝓕 : Finset (Finset V))

lemma laplacian_eq_bdryMat : laplacian 𝓕 = bdryMat 𝓕 * (bdryMat 𝓕)ᵀ := by
  ext G G'
  simp only [laplacian_apply, bdryMat, Matrix.mul_apply, transpose_apply, of_apply]
  have : ∀ F, (if F ∈ 𝓕 then bdry F G else 0) * (if F ∈ 𝓕 then bdry F G' else 0) =
      if F ∈ 𝓕 then bdry F G * bdry F G' else 0 := fun F => by split_ifs <;> simp
  simp only [this]
  rw [sum_ite_mem, univ_inter]

lemma gram_isHermitian : ((bdryMat 𝓕)ᵀ * bdryMat 𝓕).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [Matrix.mul_apply, mul_comm]

lemma bdryMat_sq (G F : Finset V) :
    bdryMat 𝓕 G F ^ 2 = if F ∈ 𝓕 then ind G F else 0 := by
  unfold bdryMat; rw [of_apply]
  split_ifs
  · exact bdry_isBoundaryLike F G
  · simp

lemma bdryMat_sq_idem (G F : Finset V) :
    bdryMat 𝓕 G F ^ 2 * bdryMat 𝓕 G F ^ 2 = bdryMat 𝓕 G F ^ 2 := by
  rw [bdryMat_sq]; split_ifs
  · exact ind_mul_self G F
  · simp

lemma sum_bdryMat_sq (G : Finset V) : ∑ F, bdryMat 𝓕 G F ^ 2 = ridgeDeg 𝓕 G := by
  simp only [bdryMat_sq]; rw [sum_ite_mem, univ_inter, ridgeDeg_eq_sum]

/-- The quadratic-form bound behind Gershgorin for `M_w = ∑_G w_G c_G c_Gᵀ`. -/
lemma weighted_quad_le (w : Finset V → ℝ) (hw0 : ∀ G, 0 ≤ w G) (lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam : ∀ F ∈ 𝓕, ∑ G, ind G F * (w G * ridgeDeg 𝓕 G) ≤ lam) (x : Finset V → ℝ) :
    ∑ G, w G * (∑ F, bdryMat 𝓕 G F * x F) ^ 2 ≤ lam * ∑ F, x F ^ 2 := by
  set a := bdryMat 𝓕
  -- Cauchy–Schwarz for each row
  have hCS : ∀ G, (∑ F, a G F * x F) ^ 2 ≤ (ridgeDeg 𝓕 G : ℝ) * ∑ F, a G F ^ 2 * x F ^ 2 := by
    intro G
    have h := sum_mul_sq_le_sq_mul_sq univ (fun F => a G F ^ 2) (fun F => a G F * x F)
    have e1 : ∀ F, a G F ^ 2 * (a G F * x F) = a G F * x F := fun F => by
      rw [← mul_assoc, sq_mul_self_of_idem _ (bdryMat_sq_idem 𝓕 G F)]
    have e2 : ∀ F, (a G F ^ 2) ^ 2 = a G F ^ 2 := fun F => by
      rw [sq (a G F ^ 2), bdryMat_sq_idem 𝓕 G F]
    simp only [e1, e2, mul_pow] at h
    rwa [sum_bdryMat_sq] at h
  have hdeg0 : ∀ G, (0 : ℝ) ≤ ridgeDeg 𝓕 G := fun G => Nat.cast_nonneg _
  calc ∑ G, w G * (∑ F, a G F * x F) ^ 2
      ≤ ∑ G, w G * ((ridgeDeg 𝓕 G : ℝ) * ∑ F, a G F ^ 2 * x F ^ 2) :=
        sum_le_sum fun G _ => mul_le_mul_of_nonneg_left (hCS G) (hw0 G)
    _ = ∑ F, x F ^ 2 * ∑ G, (w G * ridgeDeg 𝓕 G) * a G F ^ 2 := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun F _ => sum_congr rfl fun G _ => by ring
    _ ≤ ∑ F, x F ^ 2 * lam := by
        refine sum_le_sum fun F _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        simp only [a, bdryMat_sq]
        by_cases hF : F ∈ 𝓕
        · simp only [hF, if_true]
          refine le_trans (le_of_eq ?_) (hlam F hF)
          exact sum_congr rfl fun G _ => by ring
        · simp [hF, hlam0]
    _ = lam * ∑ F, x F ^ 2 := by rw [← sum_mul, mul_comm]

/-- **Facet-side trace bound.** For every orthogonal projection `R` of trace `t` on the facet
space, `tr (R ∂ᵀ∂) ≤ t λ + ∑_G (1 - w_G) d_G`. -/
theorem trace_mul_gram_le (w : Finset V → ℝ) (hw0 : ∀ G, 0 ≤ w G) (hw1 : ∀ G, w G ≤ 1)
    (lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam : ∀ F ∈ 𝓕, ∑ G, ind G F * (w G * ridgeDeg 𝓕 G) ≤ lam)
    {R : Matrix (Finset V) (Finset V) ℝ} (hRs : Rᵀ = R) (hRi : R * R = R) {t : ℕ}
    (hRt : R.trace = t) :
    (R * ((bdryMat 𝓕)ᵀ * bdryMat 𝓕)).trace ≤ t * lam + ∑ G, (1 - w G) * ridgeDeg 𝓕 G := by
  set a := bdryMat 𝓕
  set c : Finset V → Finset V → ℝ := fun G F => a G F with hc
  -- `tr (R ∂ᵀ∂) = ∑_G c_Gᵀ R c_G`
  have hsplit : (R * (aᵀ * a)).trace = ∑ G, qf R (c G) := by
    simp only [qf_eq_sum, hc]
    calc (R * (aᵀ * a)).trace = ∑ F, ∑ F', ∑ G, a G F * R F F' * a G F' := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply, mul_sum]
          exact sum_congr rfl fun F _ => sum_congr rfl fun F' _ => sum_congr rfl fun G _ => by ring
      _ = ∑ G, ∑ F, ∑ F', a G F * R F F' * a G F' :=
          (sum_congr rfl fun F _ => sum_comm).trans sum_comm
  -- the weighted part
  have hw : ∑ G, w G * qf R (c G) ≤ t * lam := by
    have e : ∀ G, qf R (c G) = ∑ j, (∑ F, a G F * R j F) ^ 2 := fun G => by
      rw [qf_proj hRs hRi]
      exact sum_congr rfl fun j _ => by
        simp only [mulVec, dotProduct, hc]; congr 1; exact sum_congr rfl fun F _ => mul_comm _ _
    simp only [e, mul_sum]
    rw [sum_comm]
    calc ∑ j, ∑ G, w G * (∑ F, a G F * R j F) ^ 2 ≤ ∑ j, lam * ∑ F, R j F ^ 2 :=
          sum_le_sum fun j _ => weighted_quad_le 𝓕 w hw0 lam hlam0 hlam (fun F => R j F)
      _ = t * lam := by rw [← mul_sum, ← trace_proj hRs hRi, hRt, mul_comm]
  -- the remainder
  have hr : ∀ G, qf R (c G) ≤ ridgeDeg 𝓕 G := fun G => by
    rw [← sum_bdryMat_sq]; exact qf_proj_le hRs hRi (c G)
  have hr' : ∑ G, (1 - w G) * qf R (c G) ≤ ∑ G, (1 - w G) * ridgeDeg 𝓕 G :=
    sum_le_sum fun G _ => mul_le_mul_of_nonneg_left (hr G) (sub_nonneg.2 (hw1 G))
  have hsum : ∑ G, qf R (c G) = ∑ G, w G * qf R (c G) + ∑ G, (1 - w G) * qf R (c G) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun G _ => by ring
  rw [hsplit, hsum]
  linarith

/-- `S_t` of `∂∂ᵀ` equals `S_t` of `∂ᵀ∂`. -/
lemma topSum_laplacian_eq_gram (t : ℕ) (ht : t ≤ Fintype.card (Finset V)) :
    ∑ i : Fin t, (laplacian_isHermitian 𝓕).eigenvalues₀ (Fin.castLE ht i) =
      ∑ i : Fin t, (gram_isHermitian 𝓕).eigenvalues₀ (Fin.castLE ht i) := by
  rw [eigenvalues₀_eq_of_charpoly (laplacian_isHermitian 𝓕) (gram_isHermitian 𝓕)
    (by rw [laplacian_eq_bdryMat]; exact charpoly_mul_comm _ _)]

/-- **Lemma 2.1, weighted form (indicator version).** -/
theorem topSum_le_weighted (w : Finset V → ℝ) (hw0 : ∀ G, 0 ≤ w G) (hw1 : ∀ G, w G ≤ 1)
    (lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam : ∀ F ∈ 𝓕, ∑ G, ind G F * (w G * ridgeDeg 𝓕 G) ≤ lam)
    (t : ℕ) (ht : t ≤ Fintype.card (Finset V)) :
    ∑ i : Fin t, (laplacian_isHermitian 𝓕).eigenvalues₀ (Fin.castLE ht i) ≤
      t * lam + ∑ G, (1 - w G) * ridgeDeg 𝓕 G := by
  rw [topSum_laplacian_eq_gram]
  exact sum_eigenvalues₀_le _ t ht _ fun R hRs hRi hRt =>
    trace_mul_gram_le 𝓕 w hw0 hw1 lam hlam0 hlam hRs hRi hRt

/-- Sum over the codimension-one faces of a `k`-set. -/
lemma sum_ind_mul {F : Finset V} {k : ℕ} (hF : #F = k) (hk : 1 ≤ k) (y : Finset V → ℝ) :
    ∑ G, ind G F * y G = ∑ G ∈ F.powersetCard (k - 1), y G := by
  simp only [ind, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  congr 1
  ext G
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

variable {𝓕} (k : ℕ) (h𝓕 : ∀ F ∈ 𝓕, #F = k) (hk : 1 ≤ k)
include h𝓕 hk

/-- **Lemma 2.1 (weighted Gershgorin), weighted form.** For a family `𝓕` of `k`-sets, weights
`0 ≤ w_G ≤ 1` on ridges and `λ ≥ 0` with `∑_{G ⊂ F, |G| = k-1} w_G d_G ≤ λ` for every facet `F`,
`λ₁ + ⋯ + λ_t ≤ t λ + ∑_G (1 - w_G) d_G`. -/
theorem weighted_gershgorin (w : Finset V → ℝ) (hw0 : ∀ G, 0 ≤ w G) (hw1 : ∀ G, w G ≤ 1)
    (lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam : ∀ F ∈ 𝓕, ∑ G ∈ F.powersetCard (k - 1), w G * ridgeDeg 𝓕 G ≤ lam)
    (t : ℕ) (ht : t ≤ Fintype.card (Finset V)) :
    ∑ i : Fin t, (laplacian_isHermitian 𝓕).eigenvalues₀ (Fin.castLE ht i) ≤
      t * lam + ∑ G, (1 - w G) * ridgeDeg 𝓕 G :=
  topSum_le_weighted 𝓕 w hw0 hw1 lam hlam0
    (fun F hF => by rw [sum_ind_mul (h𝓕 F hF) hk]; exact hlam F hF) t ht

/-- **Lemma `lem:wg` (paper form).** For every `d > 0` and `λ ≥ max_F ∑_{G ⊂ F} min(d_G, d)`,
`λ₁ + ⋯ + λ_t ≤ t λ + ∑_G (d_G - d)₊`. -/
theorem weighted_gershgorin_min (d : ℝ) (hd : 0 < d) (lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam : ∀ F ∈ 𝓕, ∑ G ∈ F.powersetCard (k - 1), min (ridgeDeg 𝓕 G : ℝ) d ≤ lam)
    (t : ℕ) (ht : t ≤ Fintype.card (Finset V)) :
    ∑ i : Fin t, (laplacian_isHermitian 𝓕).eigenvalues₀ (Fin.castLE ht i) ≤
      t * lam + ∑ G, max ((ridgeDeg 𝓕 G : ℝ) - d) 0 := by
  set w : Finset V → ℝ := fun G => if (ridgeDeg 𝓕 G : ℝ) ≤ d then 1 else d / ridgeDeg 𝓕 G
  have key : ∀ G, w G * ridgeDeg 𝓕 G = min (ridgeDeg 𝓕 G : ℝ) d ∧
      (1 - w G) * ridgeDeg 𝓕 G = max ((ridgeDeg 𝓕 G : ℝ) - d) 0 ∧ 0 ≤ w G ∧ w G ≤ 1 := by
    intro G
    simp only [w]
    split_ifs with h
    · refine ⟨by rw [one_mul, min_eq_left h], by rw [sub_self, zero_mul, max_eq_right (by linarith)],
        zero_le_one, le_rfl⟩
    · push_neg at h
      have hpos : (0 : ℝ) < ridgeDeg 𝓕 G := hd.trans h
      refine ⟨by rw [div_mul_cancel₀ _ hpos.ne', min_eq_right h.le], ?_,
        div_nonneg hd.le hpos.le, (div_le_one hpos).2 h.le⟩
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne', max_eq_left (by linarith)]
  have := weighted_gershgorin k h𝓕 hk w (fun G => (key G).2.2.1) (fun G => (key G).2.2.2) lam
    hlam0 (fun F hF => by simp only [fun G => (key G).1]; exact hlam F hF) t ht
  simpa only [fun G => (key G).2.1] using this

/-- **Lew's Theorem 1.6.** `λ₁ + ⋯ + λ_t ≤ ∑_{G ∈ T} d_G` for some set `T` of at most `k t`
ridges; in particular `λ₁ + ⋯ + λ_t` is at most the sum of the `k t` largest ridge degrees. -/
theorem lew_degree_sum (t : ℕ) (ht : t ≤ Fintype.card (Finset V)) :
    ∃ T : Finset (Finset V), #T ≤ k * t ∧
      ∑ i : Fin t, (laplacian_isHermitian 𝓕).eigenvalues₀ (Fin.castLE ht i) ≤
        ∑ G ∈ T, (ridgeDeg 𝓕 G : ℝ) := by
  set deg : Finset V → ℝ := fun G => (ridgeDeg 𝓕 G : ℝ) with hdeg
  set m := min (k * t) (Fintype.card (Finset V)) with hm
  obtain ⟨T, hT, hmax⟩ := exists_max_image (powersetCard m univ) (fun T => ∑ G ∈ T, deg G)
    (powersetCard_nonempty.2 (by simp [m]))
  rw [mem_powersetCard] at hT
  refine ⟨T, hT.2.le.trans (min_le_left _ _), ?_⟩
  have hswap : ∀ i ∉ T, ∀ j ∈ T, deg i ≤ deg j := by
    intro i hi j hj
    have hi' : i ∉ T.erase j := fun h => hi (mem_of_mem_erase h)
    have hpos : 0 < #T := card_pos.2 ⟨j, hj⟩
    have hmem : insert i (T.erase j) ∈ powersetCard m univ := by
      rw [mem_powersetCard]
      refine ⟨subset_univ _, ?_⟩
      rw [card_insert_of_notMem hi', card_erase_of_mem hj]
      omega
    have := hmax _ hmem
    rw [sum_insert hi', ← add_sum_erase T deg hj] at this
    linarith
  have hdeg0 : ∀ G, 0 ≤ deg G := fun G => Nat.cast_nonneg _
  by_cases hTe : T = ∅
  · have hcard : 0 < Fintype.card (Finset V) := Fintype.card_pos
    have hm0 : m = 0 := by rw [← hT.2, hTe, card_empty]
    have ht0 : t = 0 := by
      have : k * t = 0 := by omega
      rcases Nat.mul_eq_zero.1 this with h | h
      · omega
      · exact h
    subst ht0
    simp only [Finset.univ_eq_empty, sum_empty]
    exact sum_nonneg fun G _ => hdeg0 G
  have hTne : T.Nonempty := nonempty_iff_ne_empty.2 hTe
  set d : ℝ := if m = k * t then T.inf' hTne deg else 0 with hd
  have hd0 : 0 ≤ d := by
    simp only [hd]; split_ifs
    · exact le_inf' _ _ fun j _ => hdeg0 j
    · exact le_rfl
  have hdT : ∀ G ∈ T, d ≤ deg G := by
    intro G hG
    simp only [hd]; split_ifs
    · exact inf'_le _ hG
    · exact hdeg0 G
  have hdout : ∀ G ∉ T, deg G ≤ d := by
    intro G hG
    by_cases hmk : m = k * t
    · simp only [hd, if_pos hmk]; exact le_inf' _ _ fun j hj => hswap G hG j hj
    · exfalso
      have hmc : m = Fintype.card (Finset V) := by
        rcases min_cases (k * t) (Fintype.card (Finset V)) with h | h <;> omega
      have hTu : T = univ := eq_univ_of_card T (by rw [hT.2, hmc])
      exact hG (hTu ▸ mem_univ G)
  set w : Finset V → ℝ := fun G => if G ∈ T then d / deg G else 1 with hw
  have hw01 : ∀ G, 0 ≤ w G ∧ w G ≤ 1 := by
    intro G
    simp only [hw]
    split_ifs with hG
    · rcases (hdeg0 G).eq_or_lt with h0 | hpos
      · rw [← h0, div_zero]; exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨div_nonneg hd0 hpos.le, (div_le_one hpos).2 (hdT G hG)⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hwd : ∀ G, w G * deg G ≤ d := by
    intro G
    simp only [hw]
    split_ifs with hG
    · rcases (hdeg0 G).eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero]; exact hd0
      · rw [div_mul_cancel₀ _ hpos.ne']
    · rw [one_mul]; exact hdout G hG
  have h1w : ∀ G, (1 - w G) * deg G = if G ∈ T then deg G - d else 0 := by
    intro G
    simp only [hw]
    split_ifs with hG
    · rcases (hdeg0 G).eq_or_lt with h0 | hpos
      · have : d = 0 := le_antisymm (h0 ▸ hdT G hG) hd0
        rw [← h0, this]; ring
      · rw [sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
    · ring
  have hlam : ∀ F ∈ 𝓕, ∑ G, ind G F * (w G * ridgeDeg 𝓕 G) ≤ k * d := by
    intro F hF
    calc ∑ G, ind G F * (w G * ridgeDeg 𝓕 G) ≤ ∑ G, ind G F * d :=
          sum_le_sum fun G _ => mul_le_mul_of_nonneg_left (hwd G) (ind_nonneg G F)
      _ = k * d := by rw [← sum_mul, sum_ind, h𝓕 F hF]
  have hmain := topSum_le_weighted 𝓕 w (fun G => (hw01 G).1) (fun G => (hw01 G).2) (k * d)
    (mul_nonneg (Nat.cast_nonneg _) hd0) hlam t ht
  have hrest : ∑ G, (1 - w G) * (ridgeDeg 𝓕 G : ℝ) = ∑ G ∈ T, deg G - m * d := by
    have h1w' : ∀ G, (1 - w G) * (ridgeDeg 𝓕 G : ℝ) = if G ∈ T then deg G - d else 0 := h1w
    simp only [h1w']
    rw [sum_ite_mem, univ_inter, sum_sub_distrib, sum_const, hT.2, nsmul_eq_mul]
  rw [hrest] at hmain
  have hfin : (t : ℝ) * (k * d) - m * d ≤ 0 := by
    by_cases hmk : m = k * t
    · rw [hmk]; push_cast; ring_nf; exact le_rfl
    · simp only [hd, if_neg hmk]; ring_nf; exact le_rfl
  linarith

/-- **Theorem 2.2 (approximate Conjecture B), combinatorial form.** There is a set `T` of at most
`k t` ridges with `λ₁ + ⋯ + λ_t - (k-1) f ≤ #{F ∈ 𝓕 | every (k-1)-face of F lies in T}`. -/
theorem approxB (t : ℕ) (ht : t ≤ Fintype.card (Finset V)) :
    ∃ T : Finset (Finset V), #T ≤ k * t ∧
      ∑ i : Fin t, (laplacian_isHermitian 𝓕).eigenvalues₀ (Fin.castLE ht i) - (k - 1) * #𝓕 ≤
        #(𝓕.filter fun F => ∀ G, IsCofacet G F → G ∈ T) := by
  obtain ⟨T, hT, hle⟩ := lew_degree_sum k h𝓕 hk t ht
  refine ⟨T, hT, ?_⟩
  have hswap : ∑ G ∈ T, (ridgeDeg 𝓕 G : ℝ) = ∑ F ∈ 𝓕, ∑ G ∈ T, ind G F := by
    simp only [ridgeDeg_eq_sum]; exact sum_comm
  have hpt : ∀ F ∈ 𝓕, ∑ G ∈ T, ind G F ≤
      ((k : ℝ) - 1) + if (∀ G, IsCofacet G F → G ∈ T) then 1 else 0 := by
    intro F hF
    have htot : ∑ G, ind G F = k := by rw [sum_ind, h𝓕 F hF]
    split_ifs with hall
    · have : ∑ G ∈ T, ind G F ≤ ∑ G, ind G F :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun G _ _ => ind_nonneg G F
      linarith
    · push_neg at hall
      obtain ⟨G0, hG0, hG0T⟩ := hall
      have hsub : T ⊆ univ.erase G0 := fun G hG => mem_erase.2 ⟨fun h => hG0T (h ▸ hG), mem_univ _⟩
      have h1 : ∑ G ∈ T, ind G F ≤ ∑ G ∈ univ.erase G0, ind G F :=
        sum_le_sum_of_subset_of_nonneg hsub fun G _ _ => ind_nonneg G F
      have h2 := add_sum_erase univ (fun G => ind G F) (mem_univ G0)
      have h3 : ind G0 F = 1 := by unfold ind; rw [if_pos hG0]
      linarith
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole] at hsum
  rw [hswap] at hle
  linarith

/-- **Theorem 2.2, shadow form.** `λ₁ + ⋯ + λ_t - (k-1) f ≤ #D` for some subfamily `D ⊆ 𝓕` whose
shadow has at most `k t` elements. -/
theorem approxB_shadow (t : ℕ) (ht : t ≤ Fintype.card (Finset V)) :
    ∃ D ⊆ 𝓕, #(Finset.shadow D) ≤ k * t ∧
      ∑ i : Fin t, (laplacian_isHermitian 𝓕).eigenvalues₀ (Fin.castLE ht i) - (k - 1) * #𝓕 ≤ #D := by
  obtain ⟨T, hT, hle⟩ := approxB k h𝓕 hk t ht
  refine ⟨_, filter_subset _ _, le_trans (card_le_card ?_) hT, hle⟩
  intro G hG
  rw [mem_shadow_iff] at hG
  obtain ⟨F, hF, a, ha, rfl⟩ := hG
  exact (mem_filter.1 hF).2 _ ⟨erase_subset a F, card_erase_add_one ha⟩

omit h𝓕 hk in
/-- Shadows do not grow under relabelling the ground set. -/
lemma card_shadow_map_le {W : Type*} [DecidableEq W] (e : V ≃ W) (D : Finset (Finset V)) :
    #(Finset.shadow (D.map e.finsetCongr.toEmbedding)) ≤ #(Finset.shadow D) := by
  rw [← card_map (s := Finset.shadow D) e.finsetCongr.toEmbedding]
  refine card_le_card fun G hG => ?_
  rw [mem_shadow_iff] at hG
  obtain ⟨s', hs', a, ha, rfl⟩ := hG
  rw [mem_map] at hs'
  obtain ⟨s, hs, rfl⟩ := hs'
  simp only [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  rw [mem_map]
  refine ⟨s.erase b, erase_mem_shadow hs hb, ?_⟩
  simp [Equiv.finsetCongr_apply, map_erase]

/-- **Theorem 2.2, Kruskal–Katona form.** `λ₁ + ⋯ + λ_t - (k-1) f ≤ #D` where `D` is a family of
`k`-sets such that the colex initial segment of `k`-subsets of `Fin #V` of size `#D` (or smaller)
has shadow of size at most `k t`; i.e. `λ₁ + ⋯ + λ_t - (k-1) f ≤ KK_k(k t)`. -/
theorem approxB_KK (t : ℕ) (ht : t ≤ Fintype.card (Finset V)) :
    ∃ D ⊆ 𝓕,
      ∑ i : Fin t, (laplacian_isHermitian 𝓕).eigenvalues₀ (Fin.castLE ht i) - (k - 1) * #𝓕 ≤ #D ∧
      ∀ 𝒞 : Finset (Finset (Fin (Fintype.card V))), Finset.Colex.IsInitSeg 𝒞 k → #𝒞 ≤ #D →
        #(Finset.shadow 𝒞) ≤ k * t := by
  obtain ⟨D, hD, hsh, hle⟩ := approxB_shadow k h𝓕 hk t ht
  refine ⟨D, hD, hle, fun 𝒞 h𝒞 hcard => ?_⟩
  set e := Fintype.equivFin V
  set D' := D.map e.finsetCongr.toEmbedding
  have hsized : (D' : Set (Finset (Fin (Fintype.card V)))).Sized k := by
    intro s hs
    rw [mem_coe, mem_map] at hs
    obtain ⟨s0, hs0, rfl⟩ := hs
    simp [Equiv.finsetCongr_apply, h𝓕 _ (hD hs0)]
  have hKK := Finset.kruskal_katona hsized (by rw [card_map]; exact hcard) h𝒞
  exact hKK.trans ((card_shadow_map_le e D).trans hsh)

/-- **Theorem 2.2, Lovász form.** If `k ≤ x ≤ #V` and `k t < C(x, k-1)`, then
`λ₁ + ⋯ + λ_t - (k-1) f < C(x, k)`. -/
theorem approxB_lovasz (t : ℕ) (ht : t ≤ Fintype.card (Finset V)) (x : ℕ) (hkx : k ≤ x)
    (hxV : x ≤ Fintype.card V) (hlt : k * t < x.choose (k - 1)) :
    ∑ i : Fin t, (laplacian_isHermitian 𝓕).eigenvalues₀ (Fin.castLE ht i) - (k - 1) * #𝓕 <
      x.choose k := by
  obtain ⟨D, hD, hsh, hle⟩ := approxB_shadow k h𝓕 hk t ht
  set e := Fintype.equivFin V
  set D' := D.map e.finsetCongr.toEmbedding
  have hsized : (D' : Set (Finset (Fin (Fintype.card V)))).Sized k := by
    intro s hs
    rw [mem_coe, mem_map] at hs
    obtain ⟨s0, hs0, rfl⟩ := hs
    simp [Equiv.finsetCongr_apply, h𝓕 _ (hD hs0)]
  have hD : #D < x.choose k := by
    by_contra hcon
    push_neg at hcon
    have := Finset.kruskal_katona_lovasz_form (i := 1) hk hkx hxV hsized
      (by rw [card_map]; exact hcon)
    rw [Function.iterate_one] at this
    have := this.trans ((card_shadow_map_le e D).trans hsh)
    omega
  have : (#D : ℝ) < x.choose k := by exact_mod_cast hD
  linarith

end Gram

end Simplicial
