/-
Copyright (c) 2026. Released under Apache 2.0 license.

# Steps 4–5 of Theorem A: isotypic vectors are independent modulo a "wrong-eigenvalue" submodule

Setting (abstracting `Lie(C^{⊗n})(F_∞) ⊗_A k ⊗_{𝔽_q} 𝔽` with its `Δ = Gal(F/k)`-action):
* `E` a field, `W` an `E`-vector space, `Δ` a finite commutative group acting `E`-linearly
  (`ρ : Representation E Δ W`) with `|Δ|` invertible in `E`;
* `P ≤ W` a `Δ`-stable subspace (the periods), on which every `d` in a set `D ⊆ Δ`
  (the decomposition group at `∞`) acts by a scalar `ψ d` (namely `cⁿ`);
* nonzero vectors `Z χ` that are `χ`-isotypic for pairwise distinct characters `χ`, each of which
  differs from `ψ` somewhere on `D` (non-Eulerian);
* a linear map `c : W → V` whose kernel lies in `P` (injectivity of `ι_{w₀}` modulo periods).

Conclusion: the vectors `c (Z χ)` are linearly independent.
-/
import Mathlib

namespace CatalanFF

open Finset

attribute [local instance] Classical.propDecidable

variable {E W Δ : Type*} [Field E] [AddCommGroup W] [Module E W] [CommGroup Δ] [Fintype Δ]

/-- The isotypic idempotent `e_χ = |Δ|⁻¹ ∑_δ χ(δ)⁻¹ ρ(δ)`. -/
noncomputable def isoProj (ρ : Representation E Δ W) (χ : Δ →* Eˣ) : W →ₗ[E] W :=
  (Fintype.card Δ : E)⁻¹ • ∑ δ, ((χ δ)⁻¹ : Eˣ) • ρ δ

/-- Orthogonality of characters, in the form used for the idempotents. -/
theorem sum_char_ratio (χ χ' : Δ →* Eˣ) :
    ∑ δ, (((χ δ)⁻¹ * χ' δ : Eˣ) : E) = if χ = χ' then (Fintype.card Δ : E) else 0 := by
  let f : Δ →* E := (Units.coeHom E).comp (χ⁻¹ * χ')
  have hf : ∀ δ, f δ = (((χ δ)⁻¹ * χ' δ : Eˣ) : E) := fun δ => by
    simp [f]
  simp_rw [← hf]
  split_ifs with h
  · subst h
    simp [f]
  · apply sum_hom_units_eq_zero
    intro h1
    apply h
    ext δ
    have := congrArg (fun g : Δ →* E => g δ) h1
    simp only [f, MonoidHom.comp_apply, Units.coeHom_apply, MonoidHom.one_apply,
      MonoidHom.mul_apply, MonoidHom.inv_apply] at this
    have hu : (χ δ)⁻¹ * χ' δ = 1 := Units.ext (by simpa using this)
    have := (inv_mul_eq_one.mp hu)
    rw [this]

variable (ρ : Representation E Δ W)

/-- Unfolding `e_χ`. -/
theorem isoProj_apply (χ : Δ →* Eˣ) (w : W) :
    isoProj ρ χ w = (Fintype.card Δ : E)⁻¹ • ∑ δ, (((χ δ)⁻¹ : Eˣ) : E) • ρ δ w := by
  simp only [isoProj, LinearMap.smul_apply, LinearMap.sum_apply, Units.smul_def]

/-- `e_χ` acts on a `χ'`-isotypic vector by `δ_{χχ'}`. -/
theorem isoProj_isotypic (hcard : (Fintype.card Δ : E) ≠ 0) (χ χ' : Δ →* Eˣ) {z : W}
    (hz : ∀ δ, ρ δ z = ((χ' δ : Eˣ) : E) • z) :
    isoProj ρ χ z = if χ = χ' then z else 0 := by
  have h : isoProj ρ χ z = ((Fintype.card Δ : E)⁻¹ * ∑ δ, (((χ δ)⁻¹ * χ' δ : Eˣ) : E)) • z := by
    rw [isoProj_apply, mul_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [hz, smul_smul, Units.val_mul]
  rw [h, sum_char_ratio]
  split_ifs
  · rw [inv_mul_cancel₀ hcard, one_smul]
  · rw [mul_zero, zero_smul]

/-- `ρ(d) ∘ e_χ = χ(d) e_χ`. -/
theorem rho_isoProj (χ : Δ →* Eˣ) (d : Δ) (w : W) :
    ρ d (isoProj ρ χ w) = ((χ d : Eˣ) : E) • isoProj ρ χ w := by
  have key : ∀ δ, (((χ δ)⁻¹ : Eˣ) : E) • ρ d (ρ δ w)
      = ((χ d : Eˣ) : E) • ((((χ (d * δ))⁻¹ : Eˣ) : E) • ρ (d * δ) w) := by
    intro δ
    rw [map_mul ρ, Module.End.mul_apply, smul_smul, ← Units.val_mul, map_mul, mul_inv_rev,
      ← mul_assoc, mul_comm (χ d), mul_assoc, mul_inv_cancel, mul_one]
  rw [isoProj_apply, map_smul, map_sum, smul_comm ((χ d : Eˣ) : E)]
  congr 1
  simp only [map_smul]
  simp_rw [key, ← Finset.smul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft d) (fun δ => (((χ δ)⁻¹ : Eˣ) : E) • ρ δ w)

/-- **Eigenvalue clash** (Step 4): `e_χ` kills every period when `χ ≠ ψ` somewhere on `D`. -/
theorem isoProj_period_eq_zero (P : Submodule E W) (hPst : ∀ δ, ∀ p ∈ P, ρ δ p ∈ P)
    (ψ : Δ → E) (D : Set Δ) (hD : ∀ d ∈ D, ∀ p ∈ P, ρ d p = ψ d • p)
    (χ : Δ →* Eˣ) (hχ : ∃ d ∈ D, ((χ d : Eˣ) : E) ≠ ψ d) {p : W} (hp : p ∈ P) :
    isoProj ρ χ p = 0 := by
  obtain ⟨d, hdD, hne⟩ := hχ
  have hmem : isoProj ρ χ p ∈ P := by
    rw [isoProj_apply]
    exact P.smul_mem _ (P.sum_mem fun δ _ => P.smul_mem _ (hPst δ p hp))
  have h1 := rho_isoProj ρ χ d p
  rw [hD d hdD _ hmem] at h1
  have : (ψ d - ((χ d : Eˣ) : E)) • isoProj ρ χ p = 0 := by rw [sub_smul, h1, sub_self]
  exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hne))

/-- **Steps 4–5.** Nonzero isotypic vectors for distinct non-Eulerian characters stay linearly
independent after a linear map whose kernel consists of periods. -/
theorem linearIndependent_isotypic {X V : Type*} [Fintype X] [AddCommGroup V] [Module E V]
    (hcard : (Fintype.card Δ : E) ≠ 0)
    (P : Submodule E W) (hPst : ∀ δ, ∀ p ∈ P, ρ δ p ∈ P)
    (ψ : Δ → E) (D : Set Δ) (hD : ∀ d ∈ D, ∀ p ∈ P, ρ d p = ψ d • p)
    (chars : X → (Δ →* Eˣ)) (hinj : Function.Injective chars)
    (hnonEul : ∀ χ, ∃ d ∈ D, ((chars χ d : Eˣ) : E) ≠ ψ d)
    (Z : X → W) (hZ0 : ∀ χ, Z χ ≠ 0)
    (hZiso : ∀ χ δ, ρ δ (Z χ) = ((chars χ δ : Eˣ) : E) • Z χ)
    (c : W →ₗ[E] V) (hker : ∀ w, c w = 0 → w ∈ P) :
    LinearIndependent E (fun χ => c (Z χ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg χ0
  have hw : (∑ χ, g χ • Z χ) ∈ P := hker _ (by simpa [map_sum, map_smul] using hg)
  have h0 := isoProj_period_eq_zero ρ P hPst ψ D hD (chars χ0) (hnonEul χ0) hw
  have h1 : isoProj ρ (chars χ0) (∑ χ, g χ • Z χ) = g χ0 • Z χ0 := by
    simp only [map_sum, map_smul]
    rw [Finset.sum_eq_single χ0]
    · rw [isoProj_isotypic ρ hcard _ _ (hZiso χ0), if_pos rfl]
    · intro χ _ hχ
      rw [isoProj_isotypic ρ hcard _ _ (hZiso χ), if_neg (fun h => hχ (hinj h).symm), smul_zero]
    · simp
  rw [h1] at h0
  exact (smul_eq_zero.mp h0).resolve_right (hZ0 χ0)

end CatalanFF
