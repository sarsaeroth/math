/-
Copyright (c) 2026. Released under Apache 2.0 license.

# Theorem B (all weights): the deduction, machine-checked

Informal statement. For pairwise Frobenius-inequivalent non-Eulerian pairs `(n,χ)` (for instance
distinct pairs with `p ∤ n`), `π̃` and the values `L(n,χ)` are algebraically independent over `k̄`.

Inputs entering as hypotheses of `theoremB`:

| hypothesis | source |
|------------|--------|
| `hC`       | Theorem C (multi-weight independence of `π̃` and the tractable coordinates `ℓ_s` of logarithms on `C^{⊗n}`, `n ∈ N`, no two weights with ratio in `p^ℤ`); its group-theoretic core is `addPoly_eq_zero_of_vanish` (`WeightSep.lean`) |
| `hblock`   | for each weight separately, the conclusion of `kbar_rows_of_isotypic` (Steps 4–5 of Theorem A) |
| `hsupp`    | the logarithms used for weight `n` live on `C^{⊗n}` |
| `hrep`     | ANDTR Thm 5.7 + Steps 1–3, as in Theorem A, with `π̃ⁿ` written as `π̃ ^ wt n` |
-/
import TheoremA
import WeightSep

namespace CatalanFF

open MvPolynomial

/-- Steps 4–5 of Theorem A, packaged: the coefficient rows, base-changed to `k̄`, are independent. -/
theorem kbar_rows_of_isotypic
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
    {Kb : Type*} [Field Kb] [Algebra E Kb] [FaithfulSMul E Kb] :
    LinearIndependent Kb (fun χ j => algebraMap E Kb (c (Z χ) j)) := by
  have hE : LinearIndependent E (fun χ => c (Z χ)) :=
    linearIndependent_isotypic ρ hcard P hPst ψ D hD chars hinj hnonEul Z hZ0 hZiso c hker
  have := (linearIndependent_algebraMap_comp_iff (R := E) (S := Kb)
    (v := fun χ => c (Z χ))).mpr hE
  simpa [Function.comp_def] using this

/-- Rows supported on blocks, independent within each block, are independent. -/
theorem linearIndependent_of_blocks {K S T N : Type*} [Field K] [Fintype S] [Fintype T]
    (bS : S → N) (bT : T → N) (γ : T → S → K)
    (hsupp : ∀ t s, γ t s ≠ 0 → bS s = bT t)
    (hblock : ∀ n, LinearIndependent K (fun t : {t // bT t = n} => γ t)) :
    LinearIndependent K γ := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg t0
  have hsub : ∑ t : {t // bT t = bT t0}, g t • γ t = 0 := by
    funext s
    have hs := congrFun hg s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs ⊢
    by_cases hbs : bS s = bT t0
    · rw [← hs, ← Finset.sum_subtype (Finset.univ.filter fun t => bT t = bT t0) (by simp)
        (fun x => g x * γ x s)]
      apply Finset.sum_filter_of_ne
      intro t _ h
      exact (hsupp t s (right_ne_zero_of_mul h)).symm.trans hbs
    · refine Finset.sum_eq_zero fun t _ => ?_
      have : γ t s = 0 := by
        by_contra h0
        exact hbs ((hsupp t s h0).trans t.2)
      rw [this, mul_zero]
  exact Fintype.linearIndependent_iff.mp (hblock (bT t0)) (fun t => g t) hsub ⟨t0, rfl⟩

/-- **Theorem B (deduction).** -/
theorem theoremB {Kb C : Type*} [Field Kb] [Field C] [Algebra Kb C]
    {N S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (wt : N → ℕ) (bS : S → N) (bT : T → N)
    (πt : C) (ℓ : S → C)
    (hC : AlgebraicIndependent Kb (fun o : Option S => o.elim πt ℓ))
    (L : T → C) (a β : T → Kb) (hβ : ∀ t, β t ≠ 0) (γ : T → S → Kb)
    (hsupp : ∀ t s, γ t s ≠ 0 → bS s = bT t)
    (hblock : ∀ n, LinearIndependent Kb (fun t : {t // bT t = n} => γ t))
    (hrep : ∀ t, algebraMap Kb C (β t) * L t
      = algebraMap Kb C (a t) * πt ^ wt (bT t) + ∑ s, algebraMap Kb C (γ t s) * ℓ s) :
    AlgebraicIndependent Kb (fun o : Option T => o.elim πt L) := by
  classical
  have hγ : LinearIndependent Kb γ := linearIndependent_of_blocks bS bT γ hsupp hblock
  let M : T → S → Kb := fun t s => (β t)⁻¹ * γ t s
  have hM : LinearIndependent Kb M := by
    have h' := hγ.units_smul (fun t => Units.mk0 (β t)⁻¹ (inv_ne_zero (hβ t)))
    convert h' using 1
    funext t s
    simp [M, Units.smul_def]
  let P : T → Polynomial Kb := fun t => Polynomial.C (a t / β t) * Polynomial.X ^ wt (bT t)
  have h := algebraicIndependent_shiftedLinearForms (S := S) (T := T)
    (x := fun o : Option S => o.elim πt ℓ) hC M hM P
  convert h using 1
  funext o
  cases o with
  | none => rfl
  | some t =>
    have hb : algebraMap Kb C (β t) ≠ 0 := by simpa using hβ t
    simp only [Option.elim, P, M, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      Algebra.smul_def, map_div₀]
    apply mul_left_cancel₀ hb
    rw [hrep t, mul_add, Finset.mul_sum]
    congr 1
    · field_simp
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_inv₀, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]

end CatalanFF
