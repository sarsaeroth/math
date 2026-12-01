/-
Copyright (c) 2026. Released under Apache 2.0 license.

# Theorem A (function-field Catalan analogue): the deduction, machine-checked

Informal statement. Let `A = 𝔽_q[θ]`, `n ≥ 2`, `f ∈ A₊`, and let `X` be a set of distinct
Dirichlet characters mod `f` that are *non-Eulerian*: for each `χ ∈ X` there is `c ∈ 𝔽_q^×`
with `χ(c) ≠ cⁿ`. Then `π̃` and the Goss values `L(n,χ)`, `χ ∈ X`, are algebraically
independent over `k̄`.

What this file verifies. The proof combines two published inputs,
* (ANDTR) Anglès–Ngo Dac–Tavares Ribeiro, Adv. Math. 372 (2020), Thm 5.7: `L(n,χ)` times a
  Gauss–Thakur sum is the last coordinate of a `χ`-isotypic element `Z_χ` of the Taelman unit
  module, i.e. a `k̄`-linear form in last coordinates of logarithms of algebraic points;
* (GN) Gezmiş–Namoijam, arXiv:2407.18916 (Kyushu J. Math.), Thm "T:MaintTtr": for `C^{⊗n}`,
  `k`-linearly independent logarithms `Π_n, w₁, …, w_m` of algebraic points have algebraically
  independent last coordinates `π̃ⁿ, ℓ₁, …, ℓ_m`;

with the arguments of Steps 4–5 and the final transcendence bookkeeping. The two inputs, and the
standard facts used to set up the abstract data, enter as **hypotheses** of `theoremA` below:

| hypothesis       | source                                                                        |
|------------------|-------------------------------------------------------------------------------|
| `hGN`            | GN Thm T:MaintTtr (π̃ⁿ and the `ℓ_j` algebraically independent)               |
| `hrep`           | ANDTR Thm 5.7 + Steps 1–3 (coordinates of `b·Z_χ` in the basis `Π_n, w_j`)     |
| `hZiso`, `hZ0`   | ANDTR Thm 5.7 (`Z_χ ∈ e_χ(U ⊗ 𝔽)`, `ι(Z_χ) = L(n,χ) b(χ) g(χ) ≠ 0`)            |
| `hPst`, `hD`     | `Δ`-stability of the period lattice; `σ_c` acts on it by `cⁿ` (Step 4.3)        |
| `hker`           | injectivity of `ι_{w₀}` modulo periods (Step 5)                                |
| `hcard`          | `|Δ| = |(A/f)^×|` is prime to `p`                                              |
| `hnonEul`        | the non-Eulerian assumption, read on `D = {σ_c}`                               |

Everything else (the isotypic idempotents, the eigenvalue clash, the passage from
`𝔽(θ)`-linear independence to algebraic independence over `k̄`) is proved here.
-/
import LinearForms
import Isotypic
import CharSum

namespace CatalanFF

open Finset

/-- Adjoining a unit vector `e_none` to linearly independent rows (scaled by units and shifted in
the `none` coordinate) keeps them linearly independent. -/
theorem linearIndependent_option_rows {Kb X : Type*} [Field Kb] [Fintype X] {m : ℕ}
    (v : X → Fin m → Kb) (hv : LinearIndependent Kb v) (a β : X → Kb) (hβ : ∀ χ, β χ ≠ 0) :
    LinearIndependent Kb (fun o : Option X => fun s : Option (Fin m) =>
      match o, s with
      | none, none => 1
      | none, some _ => 0
      | some χ, none => a χ / β χ
      | some χ, some j => v χ j / β χ) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- coordinates `some j`
  have hsome : ∀ χ, g (some χ) = 0 := by
    have h1 : ∑ χ, (g (some χ) / β χ) • v χ = 0 := by
      funext j
      have := congrFun hg (some j)
      simp only [Fintype.sum_option, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_zero,
        zero_add, Pi.zero_apply] at this
      simpa [Finset.sum_apply, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
    intro χ
    have := Fintype.linearIndependent_iff.mp hv _ h1 χ
    rcases div_eq_zero_iff.mp this with h | h
    · exact h
    · exact absurd h (hβ χ)
  intro o
  cases o with
  | some χ => exact hsome χ
  | none =>
    have := congrFun hg none
    simpa [Fintype.sum_option, hsome] using this

/-- **Theorem A (deduction).** Under the hypotheses supplied by ANDTR Thm 5.7 and
GN Thm T:MaintTtr (see the module docstring), `π̃ⁿ` and the values `L(n,χ)` (`χ ∈ X`,
all non-Eulerian) are algebraically independent over `k̄`. -/
theorem theoremA
    -- Steps 4–5 data: `W = Lie ⊗_A k ⊗ 𝔽` over `E = 𝔽(θ)`, `Δ = Gal(F/k)`
    {E W Δ X : Type*} [Field E] [AddCommGroup W] [Module E W] [CommGroup Δ] [Fintype Δ]
    [Fintype X]
    (ρ : Representation E Δ W) (hcard : (Fintype.card Δ : E) ≠ 0)
    (P : Submodule E W) (hPst : ∀ δ, ∀ p ∈ P, ρ δ p ∈ P)
    (ψ : Δ → E) (D : Set Δ) (hD : ∀ d ∈ D, ∀ p ∈ P, ρ d p = ψ d • p)
    (chars : X → (Δ →* Eˣ)) (hinj : Function.Injective chars)
    (hnonEul : ∀ χ, ∃ d ∈ D, ((chars χ d : Eˣ) : E) ≠ ψ d)
    (Z : X → W) (hZ0 : ∀ χ, Z χ ≠ 0)
    (hZiso : ∀ χ δ, ρ δ (Z χ) = ((chars χ δ : Eˣ) : E) • Z χ)
    {m : ℕ} (c : W →ₗ[E] (Fin m → E)) (hker : ∀ w, c w = 0 → w ∈ P)
    -- transcendence data: `k̄ ⊆ ℂ_∞`, `E = 𝔽(θ) ⊆ k̄`
    {Kb C : Type*} [Field Kb] [Field C] [Algebra Kb C] [Algebra E Kb] [FaithfulSMul E Kb]
    (πn : C) (ℓ : Fin m → C)
    (hGN : AlgebraicIndependent Kb (fun o : Option (Fin m) => o.elim πn ℓ))
    (L : X → C) (a β : X → Kb) (hβ : ∀ χ, β χ ≠ 0)
    (hrep : ∀ χ, algebraMap Kb C (β χ) * L χ
      = algebraMap Kb C (a χ) * πn + ∑ j, algebraMap Kb C (algebraMap E Kb (c (Z χ) j)) * ℓ j) :
    AlgebraicIndependent Kb (fun o : Option X => o.elim πn L) := by
  classical
  -- Steps 4–5: the coordinate vectors are `E`-linearly independent
  have hE : LinearIndependent E (fun χ => c (Z χ)) :=
    linearIndependent_isotypic ρ hcard P hPst ψ D hD chars hinj hnonEul Z hZ0 hZiso c hker
  -- base change `E → k̄`
  let v : X → Fin m → Kb := fun χ j => algebraMap E Kb (c (Z χ) j)
  have hv : LinearIndependent Kb v := by
    have := (linearIndependent_algebraMap_comp_iff (R := E) (S := Kb)
      (v := fun χ => c (Z χ))).mpr hE
    simpa [v, Function.comp_def] using this
  -- the coefficient matrix in the basis `π̃ⁿ, ℓ_j`
  let M : Option X → Option (Fin m) → Kb := fun o s =>
    match o, s with
    | none, none => 1
    | none, some _ => 0
    | some χ, none => a χ / β χ
    | some χ, some j => v χ j / β χ
  have hM : LinearIndependent Kb M := linearIndependent_option_rows v hv a β hβ
  have hforms : (fun o : Option X => o.elim πn L)
      = fun o => ∑ s, M o s • (fun s : Option (Fin m) => s.elim πn ℓ) s := by
    funext o
    cases o with
    | none => simp [M, Fintype.sum_option]
    | some χ =>
      have hb : algebraMap Kb C (β χ) ≠ 0 := by simpa using hβ χ
      simp only [Option.elim, Fintype.sum_option, M, Algebra.smul_def, map_div₀]
      apply mul_left_cancel₀ hb
      rw [hrep χ, mul_add, Finset.mul_sum]
      congr 1
      · field_simp
      · refine Finset.sum_congr rfl fun j _ => ?_
        field_simp
        simp only [v, mul_comm]
  rw [hforms]
  exact algebraicIndependent_linearForms hGN M hM

end CatalanFF
