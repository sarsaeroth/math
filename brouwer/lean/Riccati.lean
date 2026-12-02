import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The split-graph Riccati equation

For cross weights `A : Matrix κ σ ℝ` with entries in `[0,1]` and `N = |κ|`, we construct
`X : Matrix σ κ ℝ` with `X ≥ 0`, column sums `≤ 1`, solving the nonsymmetric algebraic
Riccati equation (R)

  `X D₁ + (N I - D₂) X - X Ā X = Aᵀ`,

as the monotone limit of `X₀ = 0`, `X_{k+1} = Φ X_k`. We also prove the `ℓ¹` lemma that
replaces Gershgorin: a Z-matrix with nonnegative column sums has no eigenvector with a
negative real eigenvalue.
-/

open Finset Matrix Filter Topology

namespace Brouwer.Riccati

variable {κ σ : Type*} [Fintype κ] [Fintype σ] [DecidableEq κ] [DecidableEq σ]

/-- `Ā = J - A`. -/
def Abar (A : Matrix κ σ ℝ) : Matrix κ σ ℝ := Matrix.of fun i j => 1 - A i j

/-- Weighted degrees on the clique side. -/
def dK (A : Matrix κ σ ℝ) (i : κ) : ℝ := ∑ j, A i j

/-- Weighted degrees on the independent side. -/
def dS (A : Matrix κ σ ℝ) (j : σ) : ℝ := ∑ i, A i j

/-- Clique size as a real number. -/
abbrev Nr (κ : Type*) [Fintype κ] : ℝ := (Fintype.card κ : ℝ)

/-- The quadratic part `(Y Ā Y) j i`. -/
def quad (A : Matrix κ σ ℝ) (Y : Matrix σ κ ℝ) (j : σ) (i : κ) : ℝ :=
  ∑ l, (∑ k, Y j k * Abar A k l) * Y l i

/-- The fixed-point map `Φ Y = (Aᵀ + D₂ Y + Y Ā Y)(N + D₁)⁻¹`. -/
noncomputable def Φ (A : Matrix κ σ ℝ) (Y : Matrix σ κ ℝ) : Matrix σ κ ℝ :=
  Matrix.of fun j i => (A i j + dS A j * Y j i + quad A Y j i) / (Nr κ + dK A i)

/-- Iterates `X_k = Φ^k 0`. -/
noncomputable def iter (A : Matrix κ σ ℝ) (k : ℕ) : Matrix σ κ ℝ := (Φ A)^[k] 0

/-- Standing hypotheses: entries in `[0,1]`. -/
structure Weights (A : Matrix κ σ ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ A i j
  le_one : ∀ i j, A i j ≤ 1

variable {A : Matrix κ σ ℝ}

lemma Weights.abar_nonneg (hA : Weights A) (i : κ) (j : σ) : 0 ≤ Abar A i j := by
  simp [Abar, hA.le_one i j]

lemma Weights.dK_nonneg (hA : Weights A) (i : κ) : 0 ≤ dK A i :=
  sum_nonneg fun j _ => hA.nonneg i j

lemma Weights.dS_nonneg (hA : Weights A) (j : σ) : 0 ≤ dS A j :=
  sum_nonneg fun i _ => hA.nonneg i j

lemma sum_abar (l : σ) : ∑ k, Abar A k l = Nr κ - dS A l := by
  simp [Abar, dS, Finset.sum_sub_distrib]

lemma denom_pos [Nonempty κ] (hA : Weights A) (i : κ) : 0 < Nr κ + dK A i := by
  have : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  linarith [hA.dK_nonneg i]

lemma quad_mono (hA : Weights A) {Y Y' : Matrix σ κ ℝ} (h0 : ∀ j i, 0 ≤ Y j i)
    (h : ∀ j i, Y j i ≤ Y' j i) (j : σ) (i : κ) : quad A Y j i ≤ quad A Y' j i := by
  unfold quad
  refine sum_le_sum fun l _ => ?_
  have h1 : ∑ k, Y j k * Abar A k l ≤ ∑ k, Y' j k * Abar A k l :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h j k) (hA.abar_nonneg k l)
  have h2 : 0 ≤ ∑ k, Y j k * Abar A k l :=
    sum_nonneg fun k _ => mul_nonneg (h0 j k) (hA.abar_nonneg k l)
  exact mul_le_mul h1 (h l i) (h0 l i) (h2.trans h1)

lemma quad_nonneg (hA : Weights A) {Y : Matrix σ κ ℝ} (h0 : ∀ j i, 0 ≤ Y j i) (j : σ) (i : κ) :
    0 ≤ quad A Y j i :=
  sum_nonneg fun l _ => mul_nonneg
    (sum_nonneg fun k _ => mul_nonneg (h0 j k) (hA.abar_nonneg k l)) (h0 l i)

lemma Φ_nonneg [Nonempty κ] (hA : Weights A) {Y : Matrix σ κ ℝ} (h0 : ∀ j i, 0 ≤ Y j i)
    (j : σ) (i : κ) : 0 ≤ Φ A Y j i := by
  simp only [Φ, of_apply]
  refine div_nonneg ?_ (denom_pos hA i).le
  have := quad_nonneg hA h0 j i
  have := mul_nonneg (hA.dS_nonneg j) (h0 j i)
  linarith [hA.nonneg i j]

lemma Φ_mono [Nonempty κ] (hA : Weights A) {Y Y' : Matrix σ κ ℝ} (h0 : ∀ j i, 0 ≤ Y j i)
    (h : ∀ j i, Y j i ≤ Y' j i) (j : σ) (i : κ) : Φ A Y j i ≤ Φ A Y' j i := by
  simp only [Φ, of_apply]
  refine div_le_div_of_nonneg_right ?_ (denom_pos hA i).le
  have := quad_mono hA h0 h j i
  have := mul_le_mul_of_nonneg_left (h j i) (hA.dS_nonneg j)
  linarith

/-- Column sums of `Φ Y` are `≤ 1` if those of `Y` are. -/
lemma Φ_colsum [Nonempty κ] (hA : Weights A) {Y : Matrix σ κ ℝ} (h0 : ∀ j i, 0 ≤ Y j i)
    (hc : ∀ i, ∑ j, Y j i ≤ 1) (i : κ) : ∑ j, Φ A Y j i ≤ 1 := by
  simp only [Φ, of_apply, ← Finset.sum_div]
  rw [div_le_one (denom_pos hA i)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- bound the quadratic part
  have hq : ∑ j, quad A Y j i ≤ ∑ l, (Nr κ - dS A l) * Y l i := by
    unfold quad
    rw [Finset.sum_comm]
    refine sum_le_sum fun l _ => ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (h0 l i)
    rw [Finset.sum_comm, ← sum_abar]
    refine sum_le_sum fun k _ => ?_
    rw [← Finset.sum_mul]
    calc (∑ j, Y j k) * Abar A k l ≤ 1 * Abar A k l :=
          mul_le_mul_of_nonneg_right (hc k) (hA.abar_nonneg k l)
      _ = Abar A k l := one_mul _
  have hsum : ∑ j, dS A j * Y j i + ∑ l, (Nr κ - dS A l) * Y l i = Nr κ * ∑ j, Y j i := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  have hN : 0 ≤ Nr κ := by positivity
  have : Nr κ * ∑ j, Y j i ≤ Nr κ := by nlinarith [hc i]
  have hd : ∑ j, A i j = dK A i := rfl
  linarith

lemma iter_succ (k : ℕ) : iter A (k + 1) = Φ A (iter A k) := by
  simp [iter, Function.iterate_succ_apply']

/-- Combined invariant of the iteration. -/
lemma iter_props [Nonempty κ] (hA : Weights A) (k : ℕ) :
    (∀ j i, 0 ≤ iter A k j i) ∧ (∀ j i, iter A k j i ≤ iter A (k + 1) j i) ∧
      (∀ i, ∑ j, iter A k j i ≤ 1) := by
  induction k with
  | zero =>
    refine ⟨fun j i => by simp [iter], fun j i => ?_, fun i => by simp [iter]⟩
    rw [iter_succ]
    simpa [iter] using Φ_nonneg hA (Y := 0) (fun _ _ => le_refl _) j i
  | succ k ih =>
    obtain ⟨h0, hm, hc⟩ := ih
    have h0' : ∀ j i, 0 ≤ iter A (k + 1) j i := fun j i => (h0 j i).trans (hm j i)
    refine ⟨h0', fun j i => ?_, fun i => ?_⟩
    · calc iter A (k + 1) j i = Φ A (iter A k) j i := by rw [iter_succ]
        _ ≤ Φ A (iter A (k + 1)) j i := Φ_mono hA h0 hm j i
        _ = iter A (k + 1 + 1) j i := by rw [iter_succ (k + 1)]
    · rw [iter_succ]; exact Φ_colsum hA h0 hc i

lemma iter_le_one [Nonempty κ] (hA : Weights A) (k : ℕ) (j : σ) (i : κ) : iter A k j i ≤ 1 := by
  obtain ⟨h0, -, hc⟩ := iter_props hA k
  calc iter A k j i ≤ ∑ j', iter A k j' i :=
        single_le_sum (f := fun j' => iter A k j' i) (fun j' _ => h0 j' i) (mem_univ j)
    _ ≤ 1 := hc i

/-- The limit of the iteration. -/
noncomputable def sol (A : Matrix κ σ ℝ) : Matrix σ κ ℝ :=
  Matrix.of fun j i => ⨆ k, iter A k j i

lemma tendsto_iter [Nonempty κ] (hA : Weights A) (j : σ) (i : κ) :
    Tendsto (fun k => iter A k j i) atTop (𝓝 (sol A j i)) := by
  have hmono : Monotone (fun k => iter A k j i) :=
    monotone_nat_of_le_succ fun k => (iter_props hA k).2.1 j i
  have hbdd : BddAbove (Set.range fun k => iter A k j i) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact iter_le_one hA k j i⟩
  simpa [sol] using tendsto_atTop_ciSup hmono hbdd

lemma sol_nonneg [Nonempty κ] (hA : Weights A) (j : σ) (i : κ) : 0 ≤ sol A j i :=
  ge_of_tendsto (tendsto_iter hA j i) (Eventually.of_forall fun k => (iter_props hA k).1 j i)

lemma sol_colsum [Nonempty κ] (hA : Weights A) (i : κ) : ∑ j, sol A j i ≤ 1 := by
  have ht : Tendsto (fun k => ∑ j, iter A k j i) atTop (𝓝 (∑ j, sol A j i)) :=
    tendsto_finsetSum _ fun j _ => tendsto_iter hA j i
  exact le_of_tendsto ht (Eventually.of_forall fun k => (iter_props hA k).2.2 i)

lemma tendsto_Φ_iter [Nonempty κ] (hA : Weights A) (j : σ) (i : κ) :
    Tendsto (fun k => Φ A (iter A k) j i) atTop (𝓝 (Φ A (sol A) j i)) := by
  simp only [Φ, of_apply, quad]
  refine Tendsto.div_const ?_ _
  refine Tendsto.add (Tendsto.add tendsto_const_nhds
    (Tendsto.mul tendsto_const_nhds (tendsto_iter hA j i))) ?_
  refine tendsto_finsetSum _ fun l _ => Tendsto.mul ?_ (tendsto_iter hA l i)
  exact tendsto_finsetSum _ fun k _ => Tendsto.mul (tendsto_iter hA j k) tendsto_const_nhds

lemma sol_fixed [Nonempty κ] (hA : Weights A) : Φ A (sol A) = sol A := by
  ext j i
  have h1 := tendsto_Φ_iter hA j i
  have h2 : Tendsto (fun k => Φ A (iter A k) j i) atTop (𝓝 (sol A j i)) := by
    have := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_iter hA j i)
    simpa [iter_succ] using this
  exact tendsto_nhds_unique h1 h2

/-- The Riccati equation, entrywise:
`X j i · d_i + (N - f_j) X j i - (X Ā X) j i = A i j`. -/
lemma sol_riccati [Nonempty κ] (hA : Weights A) (j : σ) (i : κ) :
    sol A j i * dK A i + (Nr κ - dS A j) * sol A j i - quad A (sol A) j i = A i j := by
  have h := congrFun (congrFun (sol_fixed hA) j) i
  simp only [Φ, of_apply] at h
  have hp := (denom_pos hA i).ne'
  rw [div_eq_iff hp] at h
  linarith

/-! ### The `ℓ¹` lemma (replaces Gershgorin) -/

/-- If `T` has nonpositive off-diagonal entries and nonnegative column sums, then
`T z = c z` with `c < 0` forces `z = 0`. -/
theorem eq_zero_of_mulVec_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ)
    (hoff : ∀ j k, j ≠ k → T j k ≤ 0) (hcol : ∀ k, 0 ≤ ∑ j, T j k) (z : ι → ℝ) (c : ℝ)
    (hc : c < 0) (hz : T *ᵥ z = c • z) : z = 0 := by
  set s : ι → ℝ := fun j => if 0 ≤ z j then 1 else -1 with hs
  have hsz : ∀ j, s j * z j = |z j| := by
    intro j; simp only [hs]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hs1 : ∀ j, |s j| = 1 := by intro j; simp only [hs]; split_ifs <;> simp
  -- left side: ∑ s_j (T z)_j = c ∑ |z_j|
  have hL : ∑ j, s j * (T *ᵥ z) j = c * ∑ j, |z j| := by
    rw [hz, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← hsz]; ring
  -- right side is ≥ 0
  have hR : 0 ≤ ∑ j, s j * (T *ᵥ z) j := by
    have : ∑ j, s j * (T *ᵥ z) j = ∑ k, ∑ j, s j * T j k * z k := by
      simp only [mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
    rw [this]
    refine sum_nonneg fun k _ => ?_
    have hterm : ∀ j, |z k| * T j k ≤ s j * T j k * z k := by
      intro j
      by_cases hjk : j = k
      · subst hjk; rw [← hsz]; ring_nf; exact le_refl _
      · have hT := hoff j k hjk
        have h1 : |s j * z k| = |z k| := by rw [abs_mul, hs1, one_mul]
        have h3 : s j * z k ≤ |z k| := by rw [← h1]; exact le_abs_self _
        calc |z k| * T j k = T j k * |z k| := by ring
          _ ≤ T j k * (s j * z k) := mul_le_mul_of_nonpos_left h3 hT
          _ = s j * T j k * z k := by ring
    calc (0 : ℝ) ≤ |z k| * ∑ j, T j k := mul_nonneg (abs_nonneg _) (hcol k)
      _ = ∑ j, |z k| * T j k := Finset.mul_sum _ _ _
      _ ≤ ∑ j, s j * T j k * z k := sum_le_sum fun j _ => hterm j
  have hsum0 : ∑ j, |z j| ≤ 0 := by
    have : 0 ≤ c * ∑ j, |z j| := hL ▸ hR
    by_contra h
    push_neg at h
    nlinarith
  ext j
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (z j))).mp
    (le_antisymm hsum0 (sum_nonneg fun j _ => abs_nonneg _)) j (mem_univ j)
  simpa using this

end Brouwer.Riccati
