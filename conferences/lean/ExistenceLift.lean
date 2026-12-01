import Mathlib

/-! Existence track (work/existence/notes.md): exact algebraic identities.
  * `block_split`: Q of a 2×2 block matrix = Q(A₁₁)(x) + cross terms + Q(A₂₂)(y)   (used in §D, slow variation).
  * `lift_decomp`: a gadget-linear lift B((i,a),(j,b)) = [i = j] G_i(a,b) + [i ≠ j] A(i,j) P(a,b) has
      qf B X = Σ_{i,j} A i j · (Σ_{a,b} P a b X i a X j b) + Σ_i qf (G i) (X i)   when A has zero diagonal (§B).
  * `double_swap`: for the doubling D = [[A, B],[B, -A]] with B symmetric (A arbitrary),
      qf D (x,z) + qf D (z,x) = 4 · Σ x_i B_ij z_j   (§C: M(D) ≥ GB-type bound).
  qf is the quadratic form without the factor 1/2.
-/

open Finset BigOperators

namespace Quadratic.Existence

def qf {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := ∑ i, ∑ j, A i j * x i * x j

def bil {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, B i j * x i * y j

theorem block_split {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A₁₁ : Matrix ι ι ℝ) (A₁₂ : Matrix ι κ ℝ) (A₂₁ : Matrix κ ι ℝ) (A₂₂ : Matrix κ κ ℝ)
    (x : ι → ℝ) (y : κ → ℝ) :
    qf (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) (Sum.elim x y)
      = qf A₁₁ x + bil A₁₂ x y + bil A₂₁ y x + qf A₂₂ y := by
  simp only [qf, bil, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  ring

theorem bil_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    bil B.transpose y x = bil B x y := by
  simp only [bil, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Gadget-linear lift. -/
def lift {ι α : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (P : Matrix α α ℝ) (G : ι → Matrix α α ℝ) :
    Matrix (ι × α) (ι × α) ℝ :=
  fun p q => if p.1 = q.1 then G p.1 p.2 q.2 else A p.1 q.1 * P p.2 q.2

theorem lift_decomp {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : ∀ i, A i i = 0) (P : Matrix α α ℝ) (G : ι → Matrix α α ℝ)
    (X : ι → α → ℝ) :
    qf (lift A P G) (fun p => X p.1 p.2)
      = (∑ i, ∑ j, A i j * ∑ a, ∑ b, P a b * X i a * X j b) + ∑ i, qf (G i) (X i) := by
  simp only [qf, lift, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- reorder the sums to Σ_a Σ_j Σ_b → Σ_j Σ_a Σ_b
  rw [Finset.sum_comm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest : ∀ j ∈ Finset.univ.erase i,
      (∑ a, ∑ b, (if i = j then G i a b else A i j * P a b) * X i a * X j b)
        = A i j * ∑ a, ∑ b, P a b * X i a * X j b := by
    intro j hj
    have hij : i ≠ j := fun h => (Finset.mem_erase.mp hj).1 (h.symm)
    simp only [hij, ite_false, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [Finset.sum_congr rfl hrest]
  simp only [ite_true, hA i, zero_mul, zero_add]
  ring

/-- Doubling with the 2×2 Hadamard gadget: D = [[A, B],[B, -A]] (B = A + E in the notes). -/
theorem double_swap {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ)
    (hB : ∀ i j, B i j = B j i) (x z : ι → ℝ) :
    qf (Matrix.fromBlocks A B B (-A)) (Sum.elim x z) + qf (Matrix.fromBlocks A B B (-A)) (Sum.elim z x)
      = 4 * bil B x z := by
  rw [block_split, block_split]
  have h1 : bil B z x = bil B x z := by
    have : B.transpose = B := by ext i j; exact hB j i
    rw [← bil_transpose B x z, this]
  have h2 : qf (-A) z = - qf A z := by simp [qf, Finset.sum_neg_distrib]
  have h3 : qf (-A) x = - qf A x := by simp [qf, Finset.sum_neg_distrib]
  rw [h1, h2, h3]
  ring

end Quadratic.Existence
