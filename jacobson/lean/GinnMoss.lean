/-
Copyright: see repository README.

# The Ginn–Moss theorem

**Ginn–Moss** (1975; paper `thm:gm`): a ring noetherian on both sides whose socle is essential is
artinian. The paper states it for the right socle as a right ideal; the library works with left
modules, so `ginnMoss` is the left mirror: if `soc R R` (the left socle) is an essential left
ideal, then `R` is left and right artinian.

The proof follows the paper's sketch:
* `S = soc R R` is a two-sided ideal of finite left length, so by Lenagan's theorem
  (`isArtinian_right_of_left`) it has finite right length;
* with `S = R s₁ + ⋯ + R sᵤ`, the map `r ↦ (sᵢ r)ᵢ` embeds `R / Y` (right modules) in `Sᵘ`,
  where `Y = r.ann(S)`; so `R / Y` is right artinian;
* every `y ∈ Y` has `l.ann(y) ⊇ S` essential, so `y` lies in the left singular ideal, which is nil
  (`isNilpotent_of_mem_singularIdeal`); `Y` is a nil ideal, so it lies in the largest nilpotent
  ideal `N` of `Rᵐᵒᵖ` (`le_of_isNil`);
* `Rᵐᵒᵖ / N` is artinian and `N` is nilpotent, so `Rᵐᵒᵖ` is artinian
  (`isArtinianRing_of_isNilpotent_of_quotient`), i.e. `R` is right artinian;
* finally `R` is left artinian by Lenagan's theorem for `I = R` (`isArtinianRing_iff_op`).

Auxiliary results: images of noetherian rings are noetherian (`isNoetherianRing_of_surjective_ringHom`,
also for `(R ⧸ I)ᵐᵒᵖ`), nil left ideals lie in the largest nilpotent ideal.
-/
import Lenagan

universe u

namespace JacobsonConjecture

open Submodule nonZeroDivisors Function MulOpposite

set_option linter.style.haveILetI false

section Surj

variable {A A₁ : Type*} [Ring A] [Ring A₁]

/-- A surjective image of a left noetherian ring is left noetherian. -/
theorem isNoetherianRing_of_surjective_ringHom [IsNoetherianRing A] (f : A →+* A₁)
    (hf : Surjective f) : IsNoetherianRing A₁ := by
  letI : Module A A₁ := Module.compHom A₁ f
  let g : A →ₗ[A] A₁ :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun a b => f.map_mul a b }
  haveI : IsNoetherian A A₁ := isNoetherian_of_surjective g (LinearMap.range_eq_top.mpr hf)
  exact (isNoetherian_iff_of_surjective f hf (fun _ _ => rfl)).mpr this

/-- A factor ring of a right noetherian ring is right noetherian. -/
instance isNoetherianRing_op_quotient {R : Type*} [Ring R] [IsNoetherianRing Rᵐᵒᵖ] (I : Ideal R)
    [I.IsTwoSided] : IsNoetherianRing (R ⧸ I)ᵐᵒᵖ :=
  isNoetherianRing_of_surjective_ringHom (Ideal.Quotient.mk I).op fun y => by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y.unop
    exact ⟨op x, by rw [← op_unop y, ← hx]; rfl⟩

end Surj

section Nil

/-- A nil left ideal lies in every two-sided ideal `N` with `S ⧸ N` semiprime (left
noetherian `S`). -/
theorem le_of_isNil {S : Type*} [Ring S] [IsNoetherianRing S] {N : Ideal S} [N.IsTwoSided]
    (hN : IsSemiprimeRing (S ⧸ N)) {Y : Ideal S} (hY : ∀ y ∈ Y, IsNilpotent y) : Y ≤ N := by
  have hmap : Y.map (Ideal.Quotient.mk N) = ⊥ := by
    refine hN.eq_bot_of_isNil fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hz
    exact (hY y hy).map _
  intro y hy
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have := Ideal.mem_map_of_mem (Ideal.Quotient.mk N) hy
  rwa [hmap, Submodule.mem_bot] at this

end Nil

section NilpotentFiltration

/-- If `X` is a nilpotent two-sided ideal of a left noetherian ring `A` and `A ⧸ X` is left
artinian, then `A` is left artinian (dévissage along `Xⁱ M`). -/
theorem isArtinianRing_of_isNilpotent_of_quotient {A : Type u} [Ring A] [IsNoetherianRing A]
    (X : Ideal A) [X.IsTwoSided] {k : ℕ} (hX : X ^ k = ⊥) (hA : IsArtinian A (A ⧸ X)) :
    IsArtinianRing A := by
  haveI : IsArtinianRing (A ⧸ X) :=
    (isArtinian_iff_of_surjective (Ideal.Quotient.mk X) Ideal.Quotient.mk_surjective
      (quotient_mk_smul_eq X)).mpr hA
  have key : ∀ i : ℕ, ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M],
      X ^ i • (⊤ : Submodule A M) = ⊥ → IsArtinian A M := by
    intro i
    induction i with
    | zero =>
      intro M _ _ _ h
      rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul] at h
      haveI : Subsingleton M := not_nontrivial_iff_subsingleton.mp fun hM =>
        (bot_ne_top_iff_nontrivial (R := A)).mpr hM h.symm
      infer_instance
    | succ i ih =>
      intro M _ _ _ h
      set p := X ^ i • (⊤ : Submodule A M)
      rw [isArtinian_iff_submodule_quotient p]
      constructor
      · have htor : Module.IsTorsionBySet A p X := by
          intro x n
          have hmem : (n : A) • (x : M) ∈ X ^ (i + 1) • (⊤ : Submodule A M) := by
            rw [Ideal.IsTwoSided.pow_succ, Submodule.mul_smul]
            exact Submodule.smul_mem_smul n.2 x.2
          rw [h] at hmem
          exact Subtype.ext ((Submodule.mem_bot A).mp hmem)
        letI : Module (A ⧸ X) p := htor.module
        haveI : IsScalarTower A (A ⧸ X) p := ⟨fun s q x => by
          induction q using Quotient.inductionOn' with
          | h r => exact mul_smul s r x⟩
        haveI : Module.Finite (A ⧸ X) p := Module.Finite.of_restrictScalars_finite A _ _
        exact (isArtinian_iff_of_surjective (Ideal.Quotient.mk X) Ideal.Quotient.mk_surjective
          (fun _ _ => rfl)).mp inferInstance
      · refine ih (M ⧸ p) ?_
        have hmap : (X ^ i • (⊤ : Submodule A M)).map p.mkQ =
            X ^ i • (⊤ : Submodule A (M ⧸ p)) := by
          rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
        rw [← hmap, Submodule.mkQ_map_self]
  exact key k A (by rw [hX, Submodule.bot_smul])

end NilpotentFiltration

section GinnMoss

variable (R : Type u) [Ring R]

/-- The left socle is a two-sided ideal. -/
instance soc_isTwoSided : Ideal.IsTwoSided (soc R R) :=
  ⟨fun {_} b ha => map_soc_le (LinearMap.toSpanSingleton R R b) (Submodule.mem_map_of_mem ha)⟩

variable {R}

/-- **Ginn–Moss theorem** (left mirror of paper `thm:gm`). A ring noetherian on both sides
whose left socle is an essential left ideal is left and right artinian. -/
theorem ginnMoss [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (h : IsEssential (soc R R)) :
    IsArtinianRing R ∧ IsArtinianRing Rᵐᵒᵖ := by
  set S := soc R R with hSdef
  haveI : IsArtinian R S := inferInstance
  have hSr : IsArtinian Rᵐᵒᵖ (opIdeal S) := isArtinian_right_of_left S this
  obtain ⟨u, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := S)
  let φ : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] (Fin u → opIdeal S) := LinearMap.pi fun i =>
    LinearMap.toSpanSingleton Rᵐᵒᵖ (opIdeal S) ⟨op (s i : R), (s i).2⟩
  set X := LinearMap.ker φ
  have hXart : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ X) :=
    isArtinian_of_injective (X.liftQ φ le_rfl)
      (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
  have hXnil : ∀ a ∈ X, IsNilpotent a := by
    intro a ha
    have hai : ∀ i, (s i : R) * a.unop = 0 := by
      intro i
      have h1 := congrFun (LinearMap.mem_ker.mp ha) i
      have h2 := congrArg (fun z : opIdeal S => (z : Rᵐᵒᵖ).unop) h1
      simpa [φ] using h2
    have hall : ∀ x ∈ S, x * a.unop = 0 := by
      intro x hx
      let ψ : S →ₗ[R] R := (LinearMap.toSpanSingleton R R a.unop).comp S.subtype
      have hψ : ψ = 0 := LinearMap.ext_on hs (by
        rintro _ ⟨i, rfl⟩
        exact hai i)
      exact congrArg (fun f : S →ₗ[R] R => f ⟨x, hx⟩) hψ
    have hsing : a.unop ∈ singularIdeal R := by
      rw [mem_singularIdeal]
      exact h.mono fun x hx => mem_leftAnn_singleton.mpr (hall x hx)
    obtain ⟨n, hn⟩ := isNilpotent_of_mem_singularIdeal hsing
    exact ⟨n, by rw [← op_unop a, ← op_pow, hn, op_zero]⟩
  obtain ⟨N, _, k, hNk, hNsp⟩ := exists_nilpotent_semiprime (S := Rᵐᵒᵖ)
  have hXN : X ≤ N := le_of_isNil hNsp hXnil
  have hNart : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ N) := by
    refine isArtinian_of_surjective _ (X.mapQ N LinearMap.id hXN) fun y => ?_
    induction y using Submodule.Quotient.induction_on with
    | H x => exact ⟨Submodule.Quotient.mk x, rfl⟩
  haveI hop : IsArtinianRing Rᵐᵒᵖ := isArtinianRing_of_isNilpotent_of_quotient N hNk hNart
  exact ⟨isArtinianRing_iff_op.mpr hop, hop⟩

end GinnMoss

end JacobsonConjecture
