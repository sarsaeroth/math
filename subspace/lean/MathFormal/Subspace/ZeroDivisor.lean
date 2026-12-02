import MathFormal.Subspace.Hilden
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Proposition 5.2 of the Bishop paper: approximate zero divisors give hyperinvariant subspaces

Abstract form. `T` acts on a Banach space `X`; `x : ℤ → X` is a two-sided orbit
(`T (x n) = x (n + 1)`) and `y : ℤ → X*` a two-sided dual orbit (`y n ∘ T = y (n + 1)`). A Laurent
polynomial `φ = ∑ cₙ zⁿ` acts by `φ[x] = ∑ cₙ x n`. If `φₖ[x] → x∞ ≠ 0` in norm, `ψₖ[y] → y∞ ≠ 0`
weak*, and `(φₖ ψₖ)[x] → 0` in norm, then the closed commutant orbit of `x∞` is a nontrivial
hyperinvariant subspace annihilated by `y∞`.

For the Bishop operator, `x n = T̃ⁿ x` (backward iterates for `n < 0`).
-/

open Filter Topology

namespace MathFormal.Subspace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Action of a Laurent polynomial on a two-sided orbit. -/
noncomputable def lev (φ : ℤ →₀ ℂ) (x : ℤ → X) : X := φ.sum fun n c => c • x n

/-- Action on a dual orbit. -/
noncomputable def levD (ψ : ℤ →₀ ℂ) (y : ℤ → X →L[ℂ] ℂ) : X →L[ℂ] ℂ := ψ.sum fun n d => d • y n

/-- Action of the product `φψ` on the orbit. -/
noncomputable def lprod (φ ψ : ℤ →₀ ℂ) (x : ℤ → X) : X :=
  φ.sum fun m c => ψ.sum fun n d => (c * d) • x (m + n)

theorem dual_orbit_shift (T A : X →L[ℂ] X) (hA : Commute A T) (x : ℤ → X)
    (hx : ∀ n, T (x n) = x (n + 1)) (y : ℤ → X →L[ℂ] ℂ) (hy : ∀ n, (y n).comp T = y (n + 1)) :
    ∀ n m : ℤ, y n (A (x m)) = y 0 (A (x (m + n))) := by
  have hstep : ∀ n m : ℤ, y (n + 1) (A (x m)) = y n (A (x (m + 1))) := by
    intro n m
    rw [← hy n, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_apply, ← hA.eq,
      ContinuousLinearMap.mul_apply, hx]
  intro n
  induction n using Int.induction_on with
  | zero => intro m; simp
  | succ n ih =>
    intro m
    rw [hstep, ih]
    congr 3; ring
  | pred n ih =>
    intro m
    have := hstep (-(n : ℤ) - 1) (m - 1)
    rw [show -(n : ℤ) - 1 + 1 = -n by ring, sub_add_cancel] at this
    rw [← this, ih]
    congr 3; ring

theorem pairing_eq (T A : X →L[ℂ] X) (hA : Commute A T) (x : ℤ → X)
    (hx : ∀ n, T (x n) = x (n + 1)) (y : ℤ → X →L[ℂ] ℂ) (hy : ∀ n, (y n).comp T = y (n + 1))
    (φ ψ : ℤ →₀ ℂ) : levD ψ y (A (lev φ x)) = y 0 (A (lprod φ ψ x)) := by
  have hs := dual_orbit_shift T A hA x hx y hy
  unfold levD lev lprod Finsupp.sum
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hs n m]
  ring

/-- **Proposition 5.2** (abstract form). -/
theorem zero_divisor_hyperinvariant (T : X →L[ℂ] X) (x : ℤ → X) (hx : ∀ n, T (x n) = x (n + 1))
    (y : ℤ → X →L[ℂ] ℂ) (hy : ∀ n, (y n).comp T = y (n + 1)) (φ ψ : ℕ → ℤ →₀ ℂ)
    (xinf : X) (yinf : X →L[ℂ] ℂ) (hxinf : xinf ≠ 0) (hyinf : yinf ≠ 0)
    (h1 : Tendsto (fun k => lev (φ k) x) atTop (𝓝 xinf))
    (h2 : ∀ z, Tendsto (fun k => levD (ψ k) y z) atTop (𝓝 (yinf z)))
    (h3 : Tendsto (fun k => lprod (φ k) (ψ k) x) atTop (𝓝 0)) :
    let M := (commutantOrbit T xinf).topologicalClosure
    IsHyperinvariant T M ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ z ∈ M, yinf z = 0 := by
  intro M
  -- uniform bound on the weak* convergent sequence
  obtain ⟨C, hC⟩ : ∃ C, ∀ k, ‖levD (ψ k) y‖ ≤ C := by
    refine banach_steinhaus fun z => ?_
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (h2 z)).exists_norm_le
    exact ⟨C, fun k => hC _ ⟨k, rfl⟩⟩
  -- the key orthogonality
  have key : ∀ A : X →L[ℂ] X, Commute A T → yinf (A xinf) = 0 := by
    intro A hA
    have hL : Tendsto (fun k => levD (ψ k) y (A (lev (φ k) x))) atTop (𝓝 (yinf (A xinf))) := by
      have hA1 : Tendsto (fun k => A (lev (φ k) x)) atTop (𝓝 (A xinf)) :=
        (A.continuous.tendsto _).comp h1
      have hdiff : Tendsto (fun k => levD (ψ k) y (A (lev (φ k) x)) -
          levD (ψ k) y (A xinf)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) (g := fun k =>
          C * ‖A (lev (φ k) x) - A xinf‖) ?_
        · rw [← map_sub]
          exact ((levD (ψ k) y).le_opNorm _).trans (by gcongr; exact hC k)
        · have := (tendsto_iff_norm_sub_tendsto_zero.mp hA1).const_mul C
          simpa using this
      simpa using hdiff.add (h2 (A xinf))
    have hR : Tendsto (fun k => levD (ψ k) y (A (lev (φ k) x))) atTop (𝓝 0) := by
      have := ((y 0).continuous.comp A.continuous).tendsto 0 |>.comp h3
      rw [Function.comp_apply, map_zero, map_zero] at this
      refine this.congr fun k => ?_
      exact (pairing_eq T A hA x hx y hy (φ k) (ψ k)).symm
    exact tendsto_nhds_unique hL hR
  have horb : ∀ z ∈ commutantOrbit T xinf, yinf z = 0 := by
    rintro z ⟨A, hA, rfl⟩
    exact key A hA
  have hM : ∀ z ∈ M, yinf z = 0 := by
    have hle : commutantOrbit T xinf ≤ LinearMap.ker (yinf : X →ₗ[ℂ] ℂ) := fun z hz => horb z hz
    have hcl : IsClosed ((LinearMap.ker (yinf : X →ₗ[ℂ] ℂ) : Submodule ℂ X) : Set X) :=
      yinf.isClosed_ker
    intro z hz
    exact Submodule.topologicalClosure_minimal _ hle hcl hz
  refine ⟨⟨Submodule.isClosed_topologicalClosure _, fun B hB z hz => ?_⟩, ?_, ?_, hM⟩
  · -- `B` maps the orbit into itself, hence its closure
    have hmap : ∀ w ∈ commutantOrbit T xinf, B w ∈ commutantOrbit T xinf := by
      rintro w ⟨A, hA, rfl⟩
      exact ⟨B * A, hB.mul_left hA, rfl⟩
    have hz' : z ∈ closure (commutantOrbit T xinf : Set X) := by
      rw [← Submodule.topologicalClosure_coe]; exact hz
    have := map_mem_closure B.continuous hz' hmap
    rw [← Submodule.topologicalClosure_coe] at this
    exact this
  · intro h
    apply hxinf
    have : xinf ∈ M := Submodule.le_topologicalClosure _ ⟨1, Commute.one_left T, rfl⟩
    rw [h] at this
    exact (Submodule.mem_bot ℂ).mp this
  · intro h
    apply hyinf
    ext z
    exact hM z (h ▸ Submodule.mem_top)

end MathFormal.Subspace
