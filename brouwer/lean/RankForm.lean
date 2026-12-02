import DuvalReiner
import Cascade

/-!
# Theorem B(a) with `g_k`, the rank of a shifted family, and the rank statement

Formalization of `brower/directions/05_conjecture_B_shifted.md` and of the paper
`paper_simplicial/simplicial_brouwer.tex`, Theorem `thm:B`(a), Lemma `lem:shiftrank`, and the
statement of Theorem `thm:rank`. `g k t` is the cascade function of `Cascade.lean`.

* `conjB_shifted_g` (**Theorem B(a)**): for a shifted family `F` of `k`-sets (`k ≥ 2`) and
  `t ≤ #(Finset V)`, `λ₁ + ⋯ + λ_t - (k-1) f ≤ g_k(t)`.
* `shiftrank` (**Lemma `lem:shiftrank`**, rank part): for a shifted family and the least
  vertex `m`, `rank ∂ = d_m` (`∂ = bdryMat F`, whose nonzero columns are the `b_S`, `S ∈ F`).
* `shiftrank_card` (**Lemma `lem:shiftrank`**, bound): `#F ≤ g_k(rank ∂)`.
* `RankBound k` is the statement of Theorem `thm:rank` for `k`-sets on `Fin n`;
  `rankBound_shifted` proves it for shifted families. The general case is not formalized
  (see note 05, "Lean formalization (final round, shifted)").
-/

open Finset Matrix
open scoped FinsetFamily

namespace Simplicial

open Cascade

section RankTools

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma rank_eq_of_charpoly {X Y : Matrix ι ι ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (h : X.charpoly = Y.charpoly) : X.rank = Y.rank := by
  obtain ⟨U, h1, h2, hXY⟩ := exists_orth_of_charpoly hX hY h
  rw [hXY, rank_mul_eq_left_of_isUnit_det Uᵀ (U * Y) (isUnit_det_of_left_inverse h2),
    rank_mul_eq_right_of_isUnit_det U Y (isUnit_det_of_left_inverse h1)]

lemma rank_eq_of_ker_eq {M N : Matrix ι ι ℝ} (h : ∀ x, M *ᵥ x = 0 ↔ N *ᵥ x = 0) :
    M.rank = N.rank := by
  have hk : LinearMap.ker M.mulVecLin = LinearMap.ker N.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, h]
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  rw [hk] at h1
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
  omega

lemma qf_transpose_mul_self_nonneg (S : Matrix ι ι ℝ) (x : ι → ℝ) : 0 ≤ qf (Sᵀ * S) x := by
  rw [← Matrix.mul_one Sᵀ, qf_conj, qf_one]
  exact sum_nonneg fun _ _ => sq_nonneg _

end RankTools

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- **Theorem B(a).** Conjecture B holds for shifted complexes: for a shifted family `F` of
`k`-sets (`k ≥ 2`) and `t ≤ #(Finset V)`, `λ₁ + ⋯ + λ_t - (k-1) f ≤ g_k(t)`. -/
theorem conjB_shifted_g (F : Finset (Finset V)) (hF : IsShifted F) (k : ℕ) (hk : 2 ≤ k)
    (hFk : ∀ S ∈ F, #S = k) (t : ℕ) (ht : t ≤ Fintype.card (Finset V)) :
    ∑ i : Fin t, (laplacian_isHermitian F).eigenvalues₀ (Fin.castLE ht i) - (k - 1) * #F ≤
      g k t := by
  obtain ⟨D, hDF, hsh, hle⟩ := conjB_shifted F hF k (by omega) hFk t ht
  have hD := card_le_g_sub hk t D (fun s hs => hFk s (hDF hs)) hsh
  have hg := self_le_g hk t
  have h : ((t + #D : ℕ) : ℝ) ≤ (g k t : ℝ) := by exact_mod_cast (by omega : t + #D ≤ g k t)
  push_cast at h
  linarith

section ShiftRank

variable {m : V} {F : Finset (Finset V)}

lemma cone_isHermitian :
    (lkProj m F + (laplacian (dl m F) + (bdryMat (lk m F))ᵀ * bdryMat (lk m F))).IsHermitian :=
  (isHermitian_of_transpose_eq lkProj_transpose).add
    ((laplacian_isHermitian _).add (gram_isHermitian _))

lemma lkProj_isProj : (lkProj m F)ᵀ = lkProj m F ∧ lkProj m F * lkProj m F = lkProj m F :=
  ⟨lkProj_transpose, lkProj_mul_self⟩

/-- `P + L(D) + Bᵀ B` has the same kernel as `P`, hence rank `#Lk`. -/
lemma rank_cone (hnc : ∀ S ∈ F, m ∉ S → ∀ x ∈ S, insert m (S.erase x) ∈ F) :
    (lkProj m F + (laplacian (dl m F) + (bdryMat (lk m F))ᵀ * bdryMat (lk m F))).rank =
      #(lk m F) := by
  have hAP := lap_dl_mul_lkProj hnc
  have hBP : (bdryMat (lk m F))ᵀ * bdryMat (lk m F) * lkProj m F =
      (bdryMat (lk m F))ᵀ * bdryMat (lk m F) := by
    rw [Matrix.mul_assoc, bdryMat_lk_mul_lkProj]
  have hker : ∀ x, (lkProj m F + (laplacian (dl m F) +
      (bdryMat (lk m F))ᵀ * bdryMat (lk m F))) *ᵥ x = 0 ↔ lkProj m F *ᵥ x = 0 := by
    intro x
    constructor
    · intro h0
      have hq : qf (lkProj m F + (laplacian (dl m F) +
          (bdryMat (lk m F))ᵀ * bdryMat (lk m F))) x = 0 := by
        simp only [qf, h0, dotProduct_zero]
      rw [qf_add, qf_add] at hq
      have hA := qf_laplacian_nonneg (dl m F) x
      have hB := qf_transpose_mul_self_nonneg (bdryMat (lk m F)) x
      have hP := qf_proj (lkProj_transpose (m := m) (F := F)) (lkProj_mul_self (m := m) (F := F)) x
      have hP0 : ∑ i, (lkProj m F *ᵥ x) i ^ 2 = 0 := by
        have := sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg ((lkProj m F *ᵥ x) i)
        linarith
      funext i
      have := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ((lkProj m F *ᵥ x) j)).1 hP0 i
        (mem_univ i)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    · intro h0
      have hA0 : laplacian (dl m F) *ᵥ x = 0 := by
        rw [← hAP, ← mulVec_mulVec, h0, mulVec_zero]
      have hB0 : ((bdryMat (lk m F))ᵀ * bdryMat (lk m F)) *ᵥ x = 0 := by
        rw [← hBP, ← mulVec_mulVec, h0, mulVec_zero]
      rw [add_mulVec, add_mulVec, h0, hA0, hB0, add_zero, add_zero]
  rw [rank_eq_of_ker_eq hker, lkProj, rank_diagonal, Fintype.card_subtype]
  congr 1
  ext G
  simp

/-- **Lemma `lem:shiftrank`, rank part.** For a shifted family `F` and the least vertex `m`,
the boundary vectors `b_S` (`S ∈ F`) span a space of dimension `d_m`. -/
theorem shiftrank (F : Finset (Finset V)) (hF : IsShifted F) (m : V) (hm : ∀ v, m ≤ v) :
    (bdryMat F).rank = vdeg F m := by
  have hlow : ∀ S ∈ F, ∀ y ∈ S, m ≤ y := fun _ _ y _ => hm y
  have hnc : ∀ S ∈ F, m ∉ S → ∀ x ∈ S, insert m (S.erase x) ∈ F := fun S hS hmS x hx =>
    hF S hS x hx m (lt_of_le_of_ne (hm x) (fun h => hmS (h ▸ hx))) hmS
  rw [← rank_self_mul_transpose, ← laplacian_eq_bdryMat,
    rank_eq_of_charpoly (laplacian_isHermitian F) cone_isHermitian (charpoly_cone hlow hnc),
    rank_cone hnc, vdeg_cone (m := m) m, if_pos rfl]

/-- **Lemma `lem:shiftrank`, bound.** For a shifted family of `k`-sets (`k ≥ 2`) and the least
vertex `m`, `#F ≤ g_k(rank ∂) = g_k(d_m)`. -/
theorem shiftrank_card (F : Finset (Finset V)) (hF : IsShifted F) (k : ℕ) (hk : 2 ≤ k)
    (hFk : ∀ S ∈ F, #S = k) (m : V) (hm : ∀ v, m ≤ v) : #F ≤ g k (bdryMat F).rank := by
  rw [shiftrank F hF m hm]
  obtain ⟨D, hDF, hcard, hsh⟩ := shifted_card_le hF hm
  have h1 := card_le_g_sub hk _ D (fun s hs => hFk s (hDF hs)) hsh
  have h2 := self_le_g hk (vdeg F m)
  omega

end ShiftRank

/-- **Statement of Theorem `thm:rank`** for `k`-sets: every family `Y` of `k`-subsets of
`Fin n` satisfies `#Y ≤ g_k(rank{b_S : S ∈ Y})`. -/
def RankBound (k : ℕ) : Prop :=
  ∀ (n : ℕ) (Y : Finset (Finset (Fin n))), (∀ S ∈ Y, #S = k) → #Y ≤ g k (bdryMat Y).rank

/-- Theorem `thm:rank` for shifted families. -/
theorem rankBound_shifted (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (Y : Finset (Finset (Fin n)))
    (hY : IsShifted Y) (hYk : ∀ S ∈ Y, #S = k) : #Y ≤ g k (bdryMat Y).rank := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Y ⊆ {∅} := fun S _ => mem_singleton.2 (eq_empty_of_isEmpty S)
    have hY0 : Y = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro S hS
      have := hYk S hS
      rw [eq_empty_of_isEmpty S, card_empty] at this
      omega
    rw [hY0, card_empty]
    exact Nat.zero_le _
  · exact shiftrank_card Y hY k hk hYk ⟨0, hn⟩ fun v => Fin.le_iff_val_le_val.2 (Nat.zero_le _)

end Simplicial
