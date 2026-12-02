/-
Copyright: see repository README.

# Gabriel–Rentschler Krull dimension of modules

`kdim R M := dev (⊥ : Submodule R M) ⊤ : WithTop (WithBot Ordinal)` is the deviation of the
lattice of submodules (McConnell–Robson §6.2, Goodearl–Warfield ch. 15), for a module over an
arbitrary (noncommutative) ring. `⊤` means "`M` has no Krull dimension", `⊥` means `M = 0`
(Krull dimension `−∞`). This is *not* Mathlib's `Order.krullDim` (chain length).

Ring-level: `lK R := kdim R R` (left module `ᵣR`), `rK R := kdim Rᵐᵒᵖ Rᵐᵒᵖ`; following the
repository conventions a right ideal of `R` is a left ideal of `Rᵐᵒᵖ`, so `rK R` is the right
Krull dimension of `R`, and "right noetherian" is `IsNoetherianRing Rᵐᵒᵖ`. `rK_eq_kdim_self`
identifies `rK R` with the Krull dimension of `R` as a right `R`-module (an `Rᵐᵒᵖ`-module).

Main results.
* `kdim_submodule`, `kdim_quotient`: `Kdim N = dev [0, N]`, `Kdim (M/N) = dev [N, M]`.
* `kdim_submodule_le`, `kdim_quotient_le`, `kdim_le_of_injective`, `kdim_le_of_surjective`.
* `kdim_congr`: invariance under linear equivalence.
* `kdim_eq_max`, `kdim_eq_max_of_exact`: `Kdim M = max (Kdim N) (Kdim (M/N))`, and for short
  exact sequences.
* `kdim_eq_bot_iff`: `Kdim M = −∞ ↔ M = 0`; `kdim_eq_zero_iff`: `Kdim M = 0 ↔ M ≠ 0` artinian.
* `kdim_ne_top`: noetherian modules have Krull dimension.
* `kdim_quotient_range_lt`: **drop lemma** — for `f : M → M` injective,
  `Kdim (M / f M) < Kdim M` (McConnell–Robson 6.3.9 / Goodearl–Warfield 15.?).
* `lK_quotient_span_lt`, `rK_quotient_span_lt`, `rK_quotient_mul_lt`: for `c` with zero right
  annihilator in a right noetherian ring, `rK (R / cR) < rK R` (and the left version).
-/
import Deviation
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Noetherian.Basic

universe u v

namespace JacobsonConjecture

open Deviation Submodule Function

section Module

variable (R : Type u) [Ring R]

/-- The (Gabriel–Rentschler) Krull dimension of a module: the deviation of its lattice of
submodules. Values in `WithTop (WithBot Ordinal)`: `⊤` = does not exist, `⊥` = `−∞`. -/
noncomputable def kdim (M : Type v) [AddCommGroup M] [Module R M] :
    WithTop (WithBot Ordinal.{v}) :=
  dev (⊥ : Submodule R M) ⊤

variable {R} {M : Type v} [AddCommGroup M] [Module R M]

/-- `Kdim N = dev [0, N]` inside the submodule lattice of `M`. -/
theorem kdim_submodule (N : Submodule R M) : kdim R N = dev (⊥ : Submodule R M) N := by
  apply le_antisymm
  · refine dev_le_dev_of_imp fun α h => ?_
    refine DevLE.of_strictMono (map_strictMono_of_injective N.injective_subtype) bot_le ?_
    rwa [Submodule.map_bot, map_subtype_top]
  · refine dev_le_dev_of_imp fun α h => ?_
    refine DevLE.of_map (comap N.subtype) (bot_le : (⊥ : Submodule R M) ≤ N)
      (fun s t _ hst _ => comap_mono hst) (fun s t _ hst ht he => ?_) ?_
    · have hs : s ≤ N := hst.trans ht
      rw [← inf_eq_right.2 hs, ← inf_eq_right.2 ht, ← map_comap_subtype, ← map_comap_subtype, he]
    · rwa [Submodule.comap_bot, ker_subtype, comap_subtype_self]

/-- `Kdim (M/N) = dev [N, M]` inside the submodule lattice of `M`. -/
theorem kdim_quotient (N : Submodule R M) : kdim R (M ⧸ N) = dev N ⊤ := by
  apply le_antisymm
  · refine dev_le_dev_of_imp fun α h => ?_
    refine DevLE.of_map (comap N.mkQ) bot_le (fun s t _ hst _ => comap_mono hst)
      (fun s t _ _ _ he => comap_injective_of_surjective N.mkQ_surjective he) ?_
    rwa [Submodule.comap_bot, ker_mkQ, comap_top]
  · refine dev_le_dev_of_imp fun α h => ?_
    refine DevLE.of_map (map N.mkQ) (le_top : N ≤ ⊤) (fun s t _ hst _ => map_mono hst)
      (fun s t hs hst _ he => ?_) ?_
    · have ht : N ≤ t := hs.trans hst
      rw [← sup_eq_right.2 hs, ← sup_eq_right.2 ht, ← comap_map_mkQ, ← comap_map_mkQ, he]
    · rwa [mkQ_map_self, Submodule.map_top, range_mkQ]

theorem kdim_submodule_le (N : Submodule R M) : kdim R N ≤ kdim R M := by
  rw [kdim_submodule]
  exact dev_mono_interval le_rfl bot_le le_top

theorem kdim_quotient_le (N : Submodule R M) : kdim R (M ⧸ N) ≤ kdim R M := by
  rw [kdim_quotient]
  exact dev_mono_interval bot_le le_top le_rfl

/-- Krull dimension is invariant under linear equivalence. -/
theorem kdim_congr {M' : Type v} [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') :
    kdim R M = kdim R M' := by
  have := dev_orderIso (Submodule.orderIsoMapComap e) ⊥ ⊤
  rw [OrderIso.map_bot, OrderIso.map_top] at this
  exact this.symm

theorem kdim_le_of_injective {N : Type v} [AddCommGroup N] [Module R N] (f : N →ₗ[R] M)
    (hf : Injective f) : kdim R N ≤ kdim R M := by
  rw [kdim_congr (LinearEquiv.ofInjective f hf)]
  exact kdim_submodule_le _

theorem kdim_le_of_surjective {P : Type v} [AddCommGroup P] [Module R P] (g : M →ₗ[R] P)
    (hg : Surjective g) : kdim R P ≤ kdim R M := by
  rw [← kdim_congr (g.quotKerEquivOfSurjective hg)]
  exact kdim_quotient_le _

/-- **Extensions**: `Kdim M = max (Kdim N) (Kdim (M/N))`. -/
theorem kdim_eq_max (N : Submodule R M) : kdim R M = max (kdim R N) (kdim R (M ⧸ N)) := by
  rw [kdim_submodule, kdim_quotient]
  exact dev_eq_max bot_le le_top

/-- **Short exact sequences**: for `0 → N → M → P → 0` exact,
`Kdim M = max (Kdim N) (Kdim P)`. -/
theorem kdim_eq_max_of_exact {N P : Type v} [AddCommGroup N] [Module R N] [AddCommGroup P]
    [Module R P] (f : N →ₗ[R] M) (g : M →ₗ[R] P) (hf : Injective f) (hg : Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) : kdim R M = max (kdim R N) (kdim R P) := by
  rw [kdim_eq_max (LinearMap.ker g), kdim_congr (LinearEquiv.ofInjective f hf),
    kdim_congr (LinearEquiv.ofEq _ _ hfg), kdim_congr (g.quotKerEquivOfSurjective hg)]

theorem bot_ne_top_iff_nontrivial : (⊥ : Submodule R M) ≠ ⊤ ↔ Nontrivial M := by
  rw [← Submodule.nontrivial_iff (R := R)]
  constructor
  · intro h
    exact ⟨⟨⊥, ⊤, h⟩⟩
  · intro h
    exact bot_ne_top

/-- `Kdim M = −∞` iff `M = 0`. -/
theorem kdim_eq_bot_iff : kdim R M = ⊥ ↔ Subsingleton M := by
  rw [kdim, dev_eq_bot_iff, ← not_nontrivial_iff_subsingleton, ← bot_ne_top_iff_nontrivial (R := R),
    not_not]

/-- **`Kdim M = 0` iff `M` is a nonzero artinian module.** -/
theorem kdim_eq_zero_iff :
    kdim R M = (((0 : Ordinal.{v}) : WithBot Ordinal.{v}) : WithTop (WithBot Ordinal.{v})) ↔
      Nontrivial M ∧ IsArtinian R M := by
  rw [kdim, dev_eq_zero_iff, devLE_zero_bot_top_iff, bot_ne_top_iff_nontrivial]

/-- **Existence**: a noetherian module has Krull dimension. -/
theorem kdim_ne_top [IsNoetherian R M] : kdim R M ≠ ⊤ :=
  dev_ne_top le_top

/-- **Drop lemma** (McConnell–Robson 6.3.9): if `f : M → M` is injective and `M ≠ 0` has
Krull dimension, then `Kdim (M / f(M)) < Kdim M`. -/
theorem kdim_quotient_range_lt [Nontrivial M] (f : M →ₗ[R] M) (hf : Injective f)
    (h : kdim R M ≠ ⊤) : kdim R (M ⧸ LinearMap.range f) < kdim R M := by
  rw [kdim_quotient]
  have := dev_lt_of_strictMono (map_strictMono_of_injective hf) (b := (⊤ : Submodule R M))
    le_top bot_ne_top h
  rwa [Submodule.map_top] at this

/-- **Drop lemma**, noetherian form. -/
theorem kdim_quotient_range_lt_of_isNoetherian [Nontrivial M] [IsNoetherian R M]
    (f : M →ₗ[R] M) (hf : Injective f) : kdim R (M ⧸ LinearMap.range f) < kdim R M :=
  kdim_quotient_range_lt f hf kdim_ne_top

end Module

/-! ### Ring level -/

section Ring

variable (R : Type u) [Ring R]

/-- Left Krull dimension: `Kdim` of `R` as a left module over itself. -/
noncomputable abbrev lK : WithTop (WithBot Ordinal.{u}) := kdim R R

/-- Right Krull dimension: `Kdim` of `R` as a right module over itself, i.e. of `Rᵐᵒᵖ` as a
left `Rᵐᵒᵖ`-module (right ideals of `R` = left ideals of `Rᵐᵒᵖ`). -/
noncomputable abbrev rK : WithTop (WithBot Ordinal.{u}) := kdim Rᵐᵒᵖ Rᵐᵒᵖ

/-- `op : R ≃ Rᵐᵒᵖ` as an isomorphism of right `R`-modules (left `Rᵐᵒᵖ`-modules). -/
def opLinearEquivSelf : R ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ where
  toFun := MulOpposite.op
  invFun := MulOpposite.unop
  map_add' _ _ := MulOpposite.op_add _ _
  map_smul' r x := by
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.op_mul, MulOpposite.op_unop, smul_eq_mul,
      RingHom.id_apply]
  left_inv _ := MulOpposite.unop_op _
  right_inv _ := MulOpposite.op_unop _

/-- `rK R` is the Krull dimension of `R` as a right `R`-module. -/
theorem rK_eq_kdim_self : rK R = kdim Rᵐᵒᵖ R :=
  (kdim_congr (opLinearEquivSelf R)).symm

variable {R}

/-- **Left drop**: if `d` has zero left annihilator in a left noetherian ring, then
`lK (R / R d) < lK R`. -/
theorem lK_quotient_span_lt [Nontrivial R] [IsNoetherianRing R] (d : R)
    (hd : ∀ x : R, x * d = 0 → x = 0) : kdim R (R ⧸ R ∙ d) < lK R := by
  have hinj : Injective (LinearMap.toSpanSingleton R R d) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact hd x (by simpa using hx)
  have := kdim_quotient_range_lt_of_isNoetherian _ hinj
  rwa [LinearMap.range_toSpanSingleton] at this

/-- **Right drop** (repository form): if `c` has zero right annihilator in a right noetherian
ring, then `rK (R / cR) < rK R`, where `cR` is the left ideal `Rᵐᵒᵖ · op c` of `Rᵐᵒᵖ`. -/
theorem rK_quotient_span_lt [Nontrivial R] [IsNoetherianRing Rᵐᵒᵖ] (c : R)
    (hc : ∀ x : R, c * x = 0 → x = 0) :
    kdim Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Rᵐᵒᵖ ∙ MulOpposite.op c) < rK R := by
  refine lK_quotient_span_lt (MulOpposite.op c) fun x hx => ?_
  have : c * x.unop = 0 := by
    have := congrArg MulOpposite.unop hx
    simpa using this
  simpa using congrArg MulOpposite.op (hc _ this)

/-- Left multiplication by `c`, as an endomorphism of the right module `R_R`. -/
def mulLeftRight (c : R) : R →ₗ[Rᵐᵒᵖ] R where
  toFun x := c * x
  map_add' x y := mul_add c x y
  map_smul' r x := by
    simp only [MulOpposite.smul_eq_mul_unop, RingHom.id_apply, mul_assoc]

/-- **Right drop** (right-module form): for `c` with zero right annihilator in a right
noetherian ring, `Kdim (R / cR)_R < Kdim R_R`. -/
theorem rK_quotient_mul_lt [Nontrivial R] [IsNoetherianRing Rᵐᵒᵖ] (c : R)
    (hc : ∀ x : R, c * x = 0 → x = 0) :
    kdim Rᵐᵒᵖ (R ⧸ LinearMap.range (mulLeftRight c)) < kdim Rᵐᵒᵖ R := by
  have : IsNoetherian Rᵐᵒᵖ R := isNoetherian_of_linearEquiv (opLinearEquivSelf R).symm
  refine kdim_quotient_range_lt_of_isNoetherian _ ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  exact hc

end Ring

end JacobsonConjecture
