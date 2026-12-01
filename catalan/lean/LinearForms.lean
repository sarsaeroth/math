/-
Copyright (c) 2026. Released under Apache 2.0 license.

# Linear forms in algebraically independent elements

If `x : S → A` is algebraically independent over a field `K` and `M : T → S → K` is a family of
coefficient vectors that is `K`-linearly independent, then the linear forms
`y t = ∑ s, M t s • x s` are again algebraically independent over `K`.

This is the transcendence bookkeeping at the end of the proof of Theorem A
(function-field Catalan analogue): `L(n,χ)` are linear forms in `π̃ⁿ, last(w₁), …, last(w_m)`.
-/
import Mathlib

open MvPolynomial

namespace CatalanFF

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

/-- The substitution `X t ↦ ∑ s, M t s • X s`. -/
noncomputable def linSubst (M : T → S → K) : MvPolynomial T K →ₐ[K] MvPolynomial S K :=
  aeval fun t => ∑ s, C (M t s) * X s

/-- A linear substitution with linearly independent coefficient rows is injective. -/
theorem linSubst_injective (M : T → S → K) (hM : LinearIndependent K M) :
    Function.Injective (linSubst M) := by
  -- the coefficient map `c ↦ ∑ t, c t • M t`
  let Lm : (T → K) →ₗ[K] (S → K) := Fintype.linearCombination K M
  have hker : LinearMap.ker Lm = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro g hg
    funext t
    exact Fintype.linearIndependent_iff.mp hM g (by simpa [Lm, Fintype.linearCombination_apply] using hg) t
  obtain ⟨ρ, hρ⟩ := Lm.exists_leftInverse_of_injective hker
  let ψ : MvPolynomial S K →ₐ[K] MvPolynomial T K :=
    aeval fun s => ∑ t', C (ρ (Pi.single s (1 : K) : S → K) t') * X t'
  have hcoef : ∀ t t', ∑ s, M t s * ρ (Pi.single s (1 : K) : S → K) t' = (Pi.single t (1 : K) : T → K) t' := by
    intro t t'
    have h1 : ρ (Lm (Pi.single t 1)) = Pi.single t 1 := by
      simpa using LinearMap.congr_fun hρ (Pi.single t 1)
    have h2 : Lm (Pi.single t 1) = ∑ s, M t s • (Pi.single s (1 : K) : S → K) := by
      ext s'
      simp [Lm, Fintype.linearCombination_apply, Pi.single_apply, ite_apply]
    rw [h2, map_sum] at h1
    have := congr_fun h1 t'
    simpa [map_smul, Finset.sum_apply] using this
  have key : ψ.comp (linSubst M) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro t
    calc ψ (linSubst M (X t))
        = ∑ s, C (M t s) * ∑ t', C (ρ (Pi.single s (1 : K) : S → K) t') * X t' := by
          simp [linSubst, ψ]
      _ = ∑ t', C (∑ s, M t s * ρ (Pi.single s (1 : K) : S → K) t') * X t' := by
          simp_rw [Finset.mul_sum, ← mul_assoc, ← C_mul]
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_mul, ← map_sum]
      _ = ∑ t', C ((Pi.single t (1 : K) : T → K) t') * X t' := by simp_rw [hcoef]
      _ = X t := by simp [Pi.single_apply]
  intro p q hpq
  have := congrArg ψ hpq
  simpa [← AlgHom.comp_apply, key] using this

/-- **Linear forms lemma.** Linear forms with `K`-linearly independent coefficient rows in an
algebraically independent family are algebraically independent. -/
theorem algebraicIndependent_linearForms {x : S → A} (hx : AlgebraicIndependent K x)
    (M : T → S → K) (hM : LinearIndependent K M) :
    AlgebraicIndependent K (fun t => ∑ s, M t s • x s) := by
  rw [algebraicIndependent_iff_injective_aeval]
  have hcomp : (aeval fun t => ∑ s, M t s • x s : MvPolynomial T K →ₐ[K] A)
      = (aeval x).comp (linSubst M) := by
    apply MvPolynomial.algHom_ext
    intro t
    simp [linSubst, Algebra.smul_def]
  rw [hcomp, AlgHom.coe_comp]
  exact Function.Injective.comp hx (linSubst_injective M hM)

end CatalanFF

namespace CatalanFF

open MvPolynomial

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

/-- Substitution fixing `X none` and sending `X (some t)` to `P_t(X none) + ∑ M t s X (some s)`. -/
noncomputable def shiftSubst (M : T → S → K) (P : T → Polynomial K) :
    MvPolynomial (Option T) K →ₐ[K] MvPolynomial (Option S) K :=
  aeval fun o => match o with
    | none => X none
    | some t => Polynomial.aeval (X none) (P t) + ∑ s, C (M t s) * X (some s)

theorem shiftSubst_injective (M : T → S → K) (hM : LinearIndependent K M)
    (P : T → Polynomial K) : Function.Injective (shiftSubst M P) := by
  let Lm : (T → K) →ₗ[K] (S → K) := Fintype.linearCombination K M
  have hker : LinearMap.ker Lm = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro g hg
    funext t
    exact Fintype.linearIndependent_iff.mp hM g (by simpa [Lm, Fintype.linearCombination_apply] using hg) t
  obtain ⟨ρ, hρ⟩ := Lm.exists_leftInverse_of_injective hker
  have hcoef : ∀ t t', ∑ s, M t s * ρ (Pi.single s (1 : K) : S → K) t'
      = (Pi.single t (1 : K) : T → K) t' := by
    intro t t'
    have h1 : ρ (Lm (Pi.single t 1)) = Pi.single t 1 := by
      simpa using LinearMap.congr_fun hρ (Pi.single t 1)
    have h2 : Lm (Pi.single t 1) = ∑ s, M t s • (Pi.single s (1 : K) : S → K) := by
      ext s'
      simp [Lm, Fintype.linearCombination_apply, Pi.single_apply, ite_apply]
    rw [h2, map_sum] at h1
    have := congr_fun h1 t'
    simpa [map_smul, Finset.sum_apply] using this
  let ψ : MvPolynomial (Option S) K →ₐ[K] MvPolynomial (Option T) K :=
    aeval fun o => match o with
      | none => X none
      | some s => ∑ t', C (ρ (Pi.single s (1 : K) : S → K) t') *
          (X (some t') - Polynomial.aeval (X none) (P t'))
  have hψnone : ∀ Q : Polynomial K, ψ (Polynomial.aeval (X none) Q) = Polynomial.aeval (X none) Q := by
    intro Q
    rw [← AlgHom.comp_apply]
    exact congrArg (fun F : Polynomial K →ₐ[K] MvPolynomial (Option T) K => F Q)
      (Polynomial.algHom_ext (by simp [ψ]))
  have key : ψ.comp (shiftSubst M P) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro o
    cases o with
    | none => simp [shiftSubst, ψ]
    | some t =>
      calc ψ (shiftSubst M P (X (some t)))
          = Polynomial.aeval (X none) (P t) + ∑ s, C (M t s) * ∑ t', C (ρ (Pi.single s (1 : K) : S → K) t') *
              (X (some t') - Polynomial.aeval (X none) (P t')) := by
            simp only [shiftSubst, aeval_X, map_add, map_sum, map_mul, algHom_C]
            rw [hψnone]
            simp [ψ]
        _ = Polynomial.aeval (X none) (P t) + ∑ t', C (∑ s, M t s * ρ (Pi.single s (1 : K) : S → K) t') *
              (X (some t') - Polynomial.aeval (X none) (P t')) := by
            congr 1
            simp_rw [Finset.mul_sum, ← mul_assoc, ← C_mul]
            rw [Finset.sum_comm]
            simp_rw [← Finset.sum_mul, ← map_sum]
        _ = X (some t) := by
            simp_rw [hcoef]
            simp [Pi.single_apply]
  intro p q hpq
  have := congrArg ψ hpq
  simpa [← AlgHom.comp_apply, key] using this

/-- **Shifted linear forms.** If `x : Option S → A` is algebraically independent and the rows
`M t` are linearly independent, then `x none` together with
`P_t(x none) + ∑ s, M t s • x (some s)` is algebraically independent. -/
theorem algebraicIndependent_shiftedLinearForms {x : Option S → A}
    (hx : AlgebraicIndependent K x) (M : T → S → K) (hM : LinearIndependent K M)
    (P : T → Polynomial K) :
    AlgebraicIndependent K (fun o : Option T => match o with
      | none => x none
      | some t => Polynomial.aeval (x none) (P t) + ∑ s, M t s • x (some s)) := by
  rw [algebraicIndependent_iff_injective_aeval]
  have hcomp : (aeval fun o : Option T => match o with
      | none => x none
      | some t => Polynomial.aeval (x none) (P t) + ∑ s, M t s • x (some s) :
        MvPolynomial (Option T) K →ₐ[K] A)
      = (aeval x).comp (shiftSubst M P) := by
    apply MvPolynomial.algHom_ext
    intro o
    cases o with
    | none => simp [shiftSubst]
    | some t =>
      simp only [AlgHom.comp_apply, shiftSubst, aeval_X, map_add, map_sum, map_mul, aeval_C,
        Algebra.smul_def]
      congr 1
      rw [← AlgHom.comp_apply]
      exact (congrArg (fun F : Polynomial K →ₐ[K] A => F (P t))
        (Polynomial.algHom_ext (by simp))).symm
  rw [hcomp, AlgHom.coe_comp]
  exact Function.Injective.comp hx (shiftSubst_injective M hM P)

end CatalanFF
