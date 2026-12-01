import Mathlib

/-!
# Step 2 (fresh-seed two-step rounding): exact algebraic lemmas

Notes: `work/step2_direct/notes.md` (Theorems F_A and F). Only the exact, finite identities
used there are formalised; the probabilistic estimates (Lindeberg, Gaussian integration by
parts, Poincaré/Efron–Stein) are not.

* `flip_decomp`: every `f : {±1}² → ℝ` is `F₀ + e F₁ + h F₂ + e h F₃` (own-slot expansion).
* `flip_odd`: `f e h - f (-e) (-h) = 2 (e F₁ + h F₂)` (odd part under the joint own flip).
* `flip_split`: `Q(e+o) - Q(e-o) = 2 oᵀ A e` (the own-flip identity, Lemma 1).
* `rademacher_ibp`: `½ Σ_{e=±1} e f(e) = (f 1 - f (-1))/2`.
* `sign_sum_neg`: `Σ_σ g σ = Σ_σ g (-σ)` over sign vectors (exact evenness used for `f(s,π)`).
* `two_path_matrix`: `Σ_{i,j,l} a_ij u_i v_j W_jl f_l = u ⬝ (A (v ⊙ (W f)))` (two-path bookkeeping).
* `link_weight`: `a · (a / √d) = 1/√d` for `a = ±1`.
-/

open Matrix Finset

namespace QuadStep2

variable {n : ℕ}

/-- own-slot coefficients of `f` on `{±1}²` -/
noncomputable def F0 (f : ℝ → ℝ → ℝ) : ℝ := (f 1 1 + f 1 (-1) + f (-1) 1 + f (-1) (-1)) / 4
noncomputable def F1 (f : ℝ → ℝ → ℝ) : ℝ := (f 1 1 + f 1 (-1) - f (-1) 1 - f (-1) (-1)) / 4
noncomputable def F2 (f : ℝ → ℝ → ℝ) : ℝ := (f 1 1 - f 1 (-1) + f (-1) 1 - f (-1) (-1)) / 4
noncomputable def F3 (f : ℝ → ℝ → ℝ) : ℝ := (f 1 1 - f 1 (-1) - f (-1) 1 + f (-1) (-1)) / 4

theorem flip_decomp (f : ℝ → ℝ → ℝ) (e h : ℝ) (he : e = 1 ∨ e = -1) (hh : h = 1 ∨ h = -1) :
    f e h = F0 f + e * F1 f + h * F2 f + e * h * F3 f := by
  rcases he with rfl | rfl <;> rcases hh with rfl | rfl <;> simp [F0, F1, F2, F3] <;> ring

theorem flip_odd (f : ℝ → ℝ → ℝ) (e h : ℝ) (he : e = 1 ∨ e = -1) (hh : h = 1 ∨ h = -1) :
    f e h - f (-e) (-h) = 2 * (e * F1 f + h * F2 f) := by
  have h1 := flip_decomp f e h he hh
  have h2 := flip_decomp f (-e) (-h) (by rcases he with rfl | rfl <;> norm_num)
    (by rcases hh with rfl | rfl <;> norm_num)
  rw [h1, h2]; ring

noncomputable def Q (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ (A *ᵥ x) / 2

/-- Lemma 1: with `X = e + o`, `X° = e - o`, `Q X - Q X° = 2 oᵀ A e` (A symmetric). -/
theorem flip_split (A : Matrix (Fin n) (Fin n) ℝ) (hS : Aᵀ = A) (e o : Fin n → ℝ) :
    Q A (e + o) - Q A (e - o) = 2 * (o ⬝ᵥ (A *ᵥ e)) := by
  have h : e ⬝ᵥ (A *ᵥ o) = o ⬝ᵥ (A *ᵥ e) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS, dotProduct_comm]
  simp only [Q, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
    dotProduct_sub]
  linarith

theorem rademacher_ibp (f : ℝ → ℝ) :
    (1 * f 1 + (-1) * f (-1)) / 2 = (f 1 - f (-1)) / 2 := by ring

/-- exact evenness: summing over all sign vectors is invariant under `σ ↦ -σ`. -/
theorem sign_sum_neg (g : (Fin n → ℝ) → ℝ) (S : Finset (Fin n → ℝ))
    (hS : ∀ σ ∈ S, -σ ∈ S) : ∑ σ ∈ S, g σ = ∑ σ ∈ S, g (-σ) := by
  refine Finset.sum_nbij' (fun σ => -σ) (fun σ => -σ) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ; exact hS σ hσ
  · intro σ hσ; exact hS σ hσ
  · intro σ _; simp
  · intro σ _; simp
  · intro σ _; simp

/-- two-path bookkeeping: the triple sum is a single bilinear expression in `A` and `W`. -/
theorem two_path_matrix (A W : Matrix (Fin n) (Fin n) ℝ) (u v f : Fin n → ℝ) :
    ∑ i, ∑ j, ∑ l, A i j * u i * v j * W j l * f l = u ⬝ᵥ (A *ᵥ (fun j => v j * (W *ᵥ f) j)) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem link_weight (a d : ℝ) (ha : a = 1 ∨ a = -1) : a * (a / Real.sqrt d) = 1 / Real.sqrt d := by
  rcases ha with rfl | rfl <;> ring

end QuadStep2
