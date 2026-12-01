/-
Copyright: see repository README.

# Semilocal rings and modules of finite length

* `IsSemilocalRing R`: `R ⧸ J` is a semisimple ring (`J = Ring.jacobson R`). Semiprimary, and in
  particular left artinian, rings are semilocal.
* `jacobson_le_annihilator_of_isSimpleModule`: `J` kills every simple module.
* `IsSemilocalRing.isSemisimpleModule_of_jacobson_le`: over a semilocal ring, a module killed by
  `J` is semisimple.
* `exists_jacobson_pow_le_annihilator` (any ring): a module of finite length is killed by a power
  of `J` (Nakayama on the stable value of `Jⁿ M`).
* `IsSemilocalRing.isArtinian_of_jacobson_pow_le`: over a semilocal ring, a noetherian module
  killed by a power of `J` is artinian, hence of finite length.
* `IsSemilocalRing.isFiniteLength_iff_exists_jacobson_pow_le` and its finitely generated version
  over a left noetherian ring: for such `M`, finite length ⇔ `Jⁿ M = 0` for some `n`.
-/
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Jacobson.Semiprimary

universe u

namespace JacobsonConjecture

variable (R : Type*) [Ring R]

/-- A ring is **semilocal** if `R ⧸ J(R)` is a semisimple ring. -/
class IsSemilocalRing : Prop where
  isSemisimpleRing : IsSemisimpleRing (R ⧸ Ring.jacobson R)

attribute [instance] IsSemilocalRing.isSemisimpleRing

/-- Semiprimary rings (in particular left artinian rings) are semilocal. -/
instance (priority := 100) IsSemilocalRing.of_isSemiprimaryRing [IsSemiprimaryRing R] :
    IsSemilocalRing R :=
  ⟨IsSemiprimaryRing.isSemisimpleRing⟩

example [IsArtinianRing R] : IsSemilocalRing R := inferInstance

variable {R}
variable {M : Type u} [AddCommGroup M] [Module R M]

/-- The Jacobson radical kills every simple module. -/
theorem jacobson_le_annihilator_of_isSimpleModule [IsSimpleModule R M] :
    Ring.jacobson R ≤ Module.annihilator R M :=
  IsSemisimpleModule.jacobson_le_annihilator R M

/-- Over a semilocal ring, a module killed by `J` is semisimple. -/
theorem IsSemilocalRing.isSemisimpleModule_of_jacobson_le [IsSemilocalRing R]
    (h : Ring.jacobson R ≤ Module.annihilator R M) : IsSemisimpleModule R M := by
  rw [← SetLike.coe_subset_coe, ← Module.isTorsionBySet_iff_subset_annihilator] at h
  let _ := h.module
  exact (h.semilinearMap.isSemisimpleModule_iff_of_bijective Function.bijective_id).2
    inferInstance

/-- Over a semilocal ring, a noetherian module killed by `J` is artinian. -/
theorem IsSemilocalRing.isArtinian_of_jacobson_le [IsSemilocalRing R] [IsNoetherian R M]
    (h : Ring.jacobson R ≤ Module.annihilator R M) : IsArtinian R M := by
  have := IsSemilocalRing.isSemisimpleModule_of_jacobson_le h
  infer_instance

/-- `Jⁿ` kills `M` iff `Jⁿ M = 0`. -/
theorem jacobson_pow_le_annihilator_iff {n : ℕ} :
    Ring.jacobson R ^ n ≤ Module.annihilator R M ↔
      Ring.jacobson R ^ n • (⊤ : Submodule R M) = ⊥ := by
  rw [← Submodule.annihilator_top, Submodule.le_annihilator_iff]

/-- **A module of finite length is killed by a power of the Jacobson radical** (any ring). -/
theorem exists_jacobson_pow_le_annihilator [IsNoetherian R M] [IsArtinian R M] :
    ∃ n : ℕ, Ring.jacobson R ^ n ≤ Module.annihilator R M := by
  let f : ℕ →o (Submodule R M)ᵒᵈ :=
    ⟨fun n => OrderDual.toDual (Ring.jacobson R ^ n • (⊤ : Submodule R M)), fun m n hmn =>
      OrderDual.toDual_le_toDual.mpr (Submodule.smul_mono_left (Ideal.pow_le_pow_right hmn))⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_artinian.mpr inferInstance f
  refine ⟨n, jacobson_pow_le_annihilator_iff.mpr ?_⟩
  set N : Submodule R M := Ring.jacobson R ^ n • ⊤ with hN
  have hstab : Ring.jacobson R • N = N := by
    have h1 : f n = f (n + 1) := hn (n + 1) (Nat.le_succ n)
    have h2 : N = Ring.jacobson R ^ (n + 1) • ⊤ := congrArg OrderDual.ofDual h1
    rw [hN, Ideal.IsTwoSided.pow_succ, Submodule.mul_smul] at h2
    exact h2.symm
  by_contra hne
  exact (Submodule.FG.jacobson_smul_lt hne (IsNoetherian.noetherian N)).ne hstab

/-- A module of finite length is killed by a power of the Jacobson radical. -/
theorem exists_jacobson_pow_le_annihilator_of_isFiniteLength (h : IsFiniteLength R M) :
    ∃ n : ℕ, Ring.jacobson R ^ n ≤ Module.annihilator R M := by
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp h).1
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp h).2
  exact JacobsonConjecture.exists_jacobson_pow_le_annihilator

/-- **Over a semilocal ring, a noetherian module killed by `Jⁿ` is artinian** (so of finite
length): induct on `n` along `0 → J M → M → M ⧸ J M → 0`. -/
theorem IsSemilocalRing.isArtinian_of_jacobson_pow_le [IsSemilocalRing R] (n : ℕ)
    (M : Type u) [AddCommGroup M] [Module R M] [IsNoetherian R M]
    (h : Ring.jacobson R ^ n ≤ Module.annihilator R M) : IsArtinian R M := by
  induction n generalizing M with
  | zero =>
    refine IsSemilocalRing.isArtinian_of_jacobson_le (le_top.trans ?_)
    rwa [Submodule.pow_zero, Ideal.one_eq_top] at h
  | succ n ih =>
    let N : Submodule R M := Ring.jacobson R • ⊤
    have hN : Ring.jacobson R ^ n ≤ Module.annihilator R N := by
      rwa [← Submodule.annihilator_top, Submodule.le_annihilator_iff, Submodule.pow_succ,
        Submodule.mul_smul, ← Submodule.le_annihilator_iff] at h
    have hQ : Ring.jacobson R ≤ Module.annihilator R (M ⧸ N) := by
      rw [← SetLike.coe_subset_coe, ← Module.isTorsionBySet_iff_subset_annihilator,
        Module.isTorsionBySet_quotient_iff]
      exact fun m i hi => Submodule.smul_mem_smul hi trivial
    have := ih N hN
    have := IsSemilocalRing.isArtinian_of_jacobson_le hQ
    exact (isArtinian_iff_submodule_quotient N).mpr ⟨inferInstance, inferInstance⟩

/-- Over a semilocal ring, a noetherian module is artinian iff a power of `J` kills it. -/
theorem IsSemilocalRing.isArtinian_iff_exists_jacobson_pow_le [IsSemilocalRing R]
    [IsNoetherian R M] :
    IsArtinian R M ↔ ∃ n : ℕ, Ring.jacobson R ^ n ≤ Module.annihilator R M :=
  ⟨fun _ => exists_jacobson_pow_le_annihilator,
    fun ⟨n, h⟩ => IsSemilocalRing.isArtinian_of_jacobson_pow_le n M h⟩

/-- **Over a semilocal ring, a noetherian module has finite length iff some `Jⁿ` kills it.** -/
theorem IsSemilocalRing.isFiniteLength_iff_exists_jacobson_pow_le [IsSemilocalRing R]
    [IsNoetherian R M] :
    IsFiniteLength R M ↔ ∃ n : ℕ, Ring.jacobson R ^ n ≤ Module.annihilator R M := by
  rw [isFiniteLength_iff_isNoetherian_isArtinian, ← isArtinian_iff_exists_jacobson_pow_le]
  exact ⟨fun h => h.2, fun h => ⟨inferInstance, h⟩⟩

/-- Over a left noetherian semilocal ring, a finitely generated module has finite length iff
`Jⁿ M = 0` for some `n`. -/
theorem IsSemilocalRing.isFiniteLength_iff_exists_jacobson_pow_smul_eq_bot [IsSemilocalRing R]
    [IsNoetherianRing R] [Module.Finite R M] :
    IsFiniteLength R M ↔ ∃ n : ℕ, Ring.jacobson R ^ n • (⊤ : Submodule R M) = ⊥ := by
  rw [isFiniteLength_iff_exists_jacobson_pow_le]
  simp only [jacobson_pow_le_annihilator_iff]

end JacobsonConjecture
