/-
Copyright: see repository README.

# Primes with artinian factor ring are closed under links (paper Lemma `lem:artclique`)

Goodearl–Warfield (2nd ed.) Thm 7.11 ("Lenagan's lemma"): in a ring noetherian on both sides, if
`Q ⇝ P` then `R/Q` is artinian iff `R/P` is. The proof uses Lenagan's theorem in bimodule form
(`lenagan_bimodule`, `Lenagan.lean`) for the linking bimodule `(Q ∩ P)/A`, together with:

* `IsPrimeRing.isSemisimpleRing_of_soc_ne_bot`: a prime left noetherian ring with a minimal left
  ideal is semisimple (the socle is a nonzero two-sided ideal, so it contains a regular element `c`,
  and `R ≅ Rc ⊆ soc`).
* `isArtinian_quotient_of_simple_torsionFree`, `isArtinian_quotient_of_torsionFree`: if a prime
  `P` of a left noetherian ring annihilates a nonzero artinian module that is torsion-free over
  `R/P`, then `R/P` is left artinian (Goldie: the annihilator of an element is not essential).
* `isArtinian_quotient_iff_op`: for `R` noetherian on both sides, `R/P` is left artinian iff it is
  right artinian (Lenagan for the bimodule `R/P`).
* `isArtinian_of_finite_of_annihilated`: a finitely generated module killed by `J` with `S/J`
  artinian is artinian.

Main results: **`isLinked_isArtinian_iff`** (`lem:artclique`, first sentence) and
**`LinkClique.isArtinian_iff`** (the set of primes with artinian factor ring is a union of cliques).

"`R/P` is artinian" is written `IsArtinian R (R ⧸ P)` (left artinian; by
`isArtinian_quotient_iff_op` this is side-independent for rings noetherian on both sides).
Sorry-free, standard axioms only.
-/
import Links
import Lenagan
import Mathlib.LinearAlgebra.Quotient.Pi

universe u

namespace JacobsonConjecture

open Submodule MulOpposite Function nonZeroDivisors

variable {R : Type u} [Ring R]

/-! ### Prime rings with nonzero socle -/

/-- The left socle of a ring is a two-sided ideal. -/
theorem isTwoSided_soc_left (S : Type*) [Ring S] : Ideal.IsTwoSided (soc S S : Ideal S) :=
  ⟨fun b ha => by
    have := map_soc_le (LinearMap.mulRight S b) (Submodule.mem_map_of_mem ha)
    simpa using this⟩

/-- A prime left noetherian ring with a nonzero left socle is semisimple. -/
theorem IsPrimeRing.isSemisimpleRing_of_soc_ne_bot {S : Type*} [Ring S] [IsNoetherianRing S]
    (hS : IsPrimeRing S) (h : soc S S ≠ ⊥) : IsSemisimpleRing S := by
  have := isTwoSided_soc_left S
  obtain ⟨c, hc, hreg⟩ := hS.exists_mem_nonZeroDivisors (I := (soc S S : Ideal S)) h
  let f : S →ₗ[S] soc S S :=
    LinearMap.codRestrict (soc S S) (LinearMap.mulRight S c) fun y => by
      simpa using (soc S S).smul_mem y hc
  have hf : Injective f := fun y₁ y₂ hy => by
    have e : y₁ * c = y₂ * c := congrArg Subtype.val hy
    have : (y₁ - y₂) * c = 0 := by rw [sub_mul, e, sub_self]
    exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 hreg).2 _ this)
  exact IsSemisimpleModule.of_injective f hf

/-! ### Torsion-free artinian modules over prime factors -/

section TorsionFree

variable {V : Type*} [AddCommGroup V] [Module R V]

/-- If a prime `P` of a left noetherian ring annihilates a simple module `V` which is torsion-free
over `R/P`, then `R/P` is left artinian. -/
theorem isArtinian_quotient_of_simple_torsionFree [IsNoetherianRing R] {P : Ideal R}
    [P.IsTwoSided] (hP : IsPrimeTwoSided P) [IsSimpleModule R V] (hPV : ∀ p ∈ P, ∀ v : V, p • v = 0)
    (htf : ∀ c : R, RegMod P c → ∀ v : V, c • v = 0 → v = 0) : IsArtinian R (R ⧸ P) := by
  have : IsNoetherianRing (R ⧸ P) := isNoetherianRing_quotient P
  have hRbar : IsPrimeRing (R ⧸ P) := isPrimeRing_quotient hP
  have := IsSimpleModule.nontrivial R V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let ψ : (R ⧸ P) →ₗ[R] V := P.liftQ (LinearMap.toSpanSingleton R V v) fun p hp => by
    simpa using hPV p hp v
  have hψ : ∀ r : R, ψ (Ideal.Quotient.mk P r) = r • v := fun r => rfl
  have hψmul : ∀ (a y : R ⧸ P), ∃ a' : R, ψ (a * y) = a' • ψ y := by
    intro a y
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨a', ?_⟩
    rw [← smul_eq_mul, quotient_mk_smul_eq, map_smul]
  let E : Ideal (R ⧸ P) :=
    { carrier := {y | ψ y = 0}
      add_mem' := fun {a b} ha hb => by
        show ψ (a + b) = 0
        rw [map_add, show ψ a = 0 from ha, show ψ b = 0 from hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun a y hy => by
        obtain ⟨a', ha'⟩ := hψmul a y
        show ψ (a * y) = 0
        rw [ha', show ψ y = 0 from hy, smul_zero] }
  have hE : ¬ IsEssential E := by
    intro hess
    obtain ⟨c', hc'E, hc'⟩ := exists_mem_nonZeroDivisors_of_isEssential hRbar.isSemiprimeRing hess
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
    have hcv : c • v = 0 := by rw [← hψ]; exact hc'E
    exact hv (htf c (regMod_iff.2 hc') v hcv)
  obtain ⟨K, hEK, hK⟩ : ∃ K : Ideal (R ⧸ P), Disjoint E K ∧ K ≠ ⊥ := by
    by_contra hcon
    push Not at hcon
    exact hE hcon
  have hinj : ∀ k ∈ K, ψ k = 0 → k = 0 := fun k hk h0 =>
    (Submodule.disjoint_def.1 hEK) k h0 hk
  have hatom : IsAtom K := by
    refine ⟨hK, fun K' hK'K => ?_⟩
    by_contra hK'
    obtain ⟨k', hk'K', hk'⟩ := (Submodule.ne_bot_iff K').1 hK'
    apply (lt_irrefl K) (lt_of_le_of_lt ?_ hK'K)
    intro k hk
    have hψk' : ψ k' ≠ 0 := fun h0 => hk' (hinj k' (hK'K.le hk'K') h0)
    have hmem : ψ k ∈ span R {ψ k'} := by
      rw [IsSimpleModule.span_singleton_eq_top R hψk']
      exact Submodule.mem_top
    obtain ⟨a', ha'⟩ := mem_span_singleton.1 hmem
    have hdiff : Ideal.Quotient.mk P a' * k' - k = 0 := by
      refine hinj _ (K.sub_mem (K.smul_mem _ (hK'K.le hk'K')) hk) ?_
      rw [map_sub, ← smul_eq_mul, quotient_mk_smul_eq, map_smul, ha', sub_self]
    rw [← sub_eq_zero.1 hdiff]
    exact K'.smul_mem _ hk'K'
  have : IsSimpleModule (R ⧸ P) K := isSimpleModule_iff_isAtom.2 hatom
  have hsoc : soc (R ⧸ P) (R ⧸ P) ≠ ⊥ := fun h0 => hK (eq_bot_iff.2 (h0 ▸ le_soc K))
  have := hRbar.isSemisimpleRing_of_soc_ne_bot hsoc
  have : IsArtinianRing (R ⧸ P) := inferInstance
  exact (isArtinian_iff_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
    (quotient_mk_smul_eq P)).1 this

/-- If a prime `P` of a left noetherian ring annihilates a nonzero artinian module `V` which is
torsion-free over `R/P`, then `R/P` is left artinian. -/
theorem isArtinian_quotient_of_torsionFree [IsNoetherianRing R] {P : Ideal R} [P.IsTwoSided]
    (hP : IsPrimeTwoSided P) [IsArtinian R V] [Nontrivial V] (hPV : ∀ p ∈ P, ∀ v : V, p • v = 0)
    (htf : ∀ c : R, RegMod P c → ∀ v : V, c • v = 0 → v = 0) : IsArtinian R (R ⧸ P) := by
  obtain ⟨S, -, hS⟩ := exists_isSimpleModule_le (L := (⊤ : Submodule R V)) top_ne_bot
  exact isArtinian_quotient_of_simple_torsionFree (V := S) hP
    (fun p hp v => Subtype.ext (hPV p hp v))
    (fun c hc v hcv => Subtype.ext (htf c hc v (congrArg Subtype.val hcv)))

end TorsionFree

/-! ### Finitely generated modules over artinian factor rings -/

/-- A finitely generated module killed by `J`, with `S/J` artinian, is artinian. -/
theorem isArtinian_of_finite_of_annihilated {S : Type*} [Ring S] (J : Ideal S)
    [IsArtinian S (S ⧸ J)] (N : Type*) [AddCommGroup N] [Module S N] [Module.Finite S N]
    (hJ : ∀ j ∈ J, ∀ n : N, j • n = 0) : IsArtinian S N := by
  classical
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' S N
  let ψ : Fin n → (S ⧸ J) →ₗ[S] N := fun i =>
    Submodule.liftQ J (LinearMap.toSpanSingleton S N (f (Pi.single i 1))) fun j hj => by
      simpa using hJ j hj _
  let g : (Fin n → S ⧸ J) →ₗ[S] N := ∑ i, (ψ i).comp (LinearMap.proj i)
  refine isArtinian_of_surjective _ g fun y => ?_
  obtain ⟨x, rfl⟩ := hf y
  refine ⟨fun i => Submodule.mkQ J (x i), ?_⟩
  have e : x = ∑ i, x i • Pi.single i (1 : S) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [e]
  rw [map_sum]
  simp only [g, ψ, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, mkQ_apply, liftQ_apply, LinearMap.toSpanSingleton_apply, map_smul]

/-! ### Left versus right artinian factor rings -/

section OpPrime

private lemma isPrimeTwoSided_opIdeal' {P : Ideal R} [P.IsTwoSided] (hP : IsPrimeTwoSided P) :
    IsPrimeTwoSided (opIdeal P) := by
  obtain ⟨hne, h⟩ := isPrimeTwoSided_iff.1 hP
  refine isPrimeTwoSided_iff.2 ⟨fun htop => hne (eq_top_iff.2 fun x _ => ?_), fun a b hab => ?_⟩
  · have : op x ∈ opIdeal P := htop ▸ Submodule.mem_top
    simpa using mem_opIdeal.1 this
  · rcases h b.unop a.unop (fun r => by
      have := mem_opIdeal.1 (hab (op r))
      simpa [mul_assoc] using this) with hb | ha
    · exact Or.inr (mem_opIdeal.2 hb)
    · exact Or.inl (mem_opIdeal.2 ha)

private lemma regMod_unop'' {P : Ideal R} [P.IsTwoSided] {c : Rᵐᵒᵖ} (hc : RegMod (opIdeal P) c) :
    RegMod P c.unop := fun x =>
  ⟨fun hx => by
      have := (hc (op x)).2 (mem_opIdeal.2 (by simpa using hx))
      simpa using mem_opIdeal.1 this,
    fun hx => by
      have := (hc (op x)).1 (mem_opIdeal.2 (by simpa using hx))
      simpa using mem_opIdeal.1 this⟩

end OpPrime

section LeftRight

variable (P : Ideal R) [P.IsTwoSided]

/-- For a ring noetherian on both sides, `R ⧸ P` is left artinian iff it is right artinian
(Lenagan's theorem for the bimodule `R ⧸ P`). -/
theorem isArtinian_quotient_iff_op [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] :
    IsArtinian R (R ⧸ P) ↔ IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ opIdeal P) := by
  letI : Module Rᵐᵒᵖ (R ⧸ P) := quotBimodule P (op_smul_mem_of_isTwoSided P)
  have : SMulCommClass R Rᵐᵒᵖ (R ⧸ P) :=
    quotBimodule_smulCommClass P (op_smul_mem_of_isTwoSided P)
  have : SMulCommClass Rᵐᵒᵖ R (R ⧸ P) := SMulCommClass.symm R Rᵐᵒᵖ (R ⧸ P)
  let g : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] R ⧸ P := LinearMap.toSpanSingleton Rᵐᵒᵖ (R ⧸ P) (P.mkQ 1)
  have hg : ∀ a : Rᵐᵒᵖ, g a = P.mkQ a.unop := by
    intro a
    show P.mkQ ((a • (1 : R) : R)) = _
    rw [MulOpposite.smul_eq_mul_unop, one_mul]
  have hgs : Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := P.mkQ_surjective y
    exact ⟨op x, by rw [hg, unop_op]⟩
  have hker : LinearMap.ker g = opIdeal P := by
    ext a
    rw [LinearMap.mem_ker, hg, mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_opIdeal]
  let e : (Rᵐᵒᵖ ⧸ opIdeal P) ≃ₗ[Rᵐᵒᵖ] R ⧸ P :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective g hgs)
  have : Module.Finite Rᵐᵒᵖ (R ⧸ P) := Module.Finite.of_surjective g hgs
  constructor
  · intro h
    have : IsArtinian Rᵐᵒᵖ (R ⧸ P) := lenagan_bimodule (S := Rᵐᵒᵖ) (S' := R) (R ⧸ P)
    exact isArtinian_of_linearEquiv e.symm
  · intro h
    have : IsArtinian Rᵐᵒᵖ (R ⧸ P) := isArtinian_of_linearEquiv e
    exact lenagan_bimodule (S := R) (S' := Rᵐᵒᵖ) (R ⧸ P)

end LeftRight

/-! ### Lenagan's lemma: GW Thm 7.11 -/

section ArtClique

variable [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]

/-- One direction of GW 7.11: if `Q ⇝ P` (via `A`) and `R/Q` is artinian, then `R/P` is artinian.
Stated for the linking bimodule; both directions are deduced below. -/
private theorem linked_aux {Q P A : Ideal R} [Q.IsTwoSided] [P.IsTwoSided] [A.IsTwoSided]
    (hQ : IsPrimeTwoSided Q) (hP : IsPrimeTwoSided P) (hA : IsLinkingIdeal Q P A) :
    (IsArtinian R (R ⧸ Q) → IsArtinian R (R ⧸ P)) ∧
      (IsArtinian R (R ⧸ P) → IsArtinian R (R ⧸ Q)) := by
  let I : Ideal R := Q ⊓ P
  letI := idealRightModule I
  have := subBimodule_smulCommClass I (op_smul_mem_of_isTwoSided I)
  let A' : Submodule R I := Submodule.comap (Submodule.subtype I) A
  have hA'mem : ∀ x : I, x ∈ A' ↔ (x : R) ∈ A := fun x => Iff.rfl
  have hA' : ∀ (a : Rᵐᵒᵖ) (x : I), x ∈ A' → a • x ∈ A' := fun a x hx =>
    (hA'mem _).2 (A.mul_mem_right a.unop ((hA'mem x).1 hx))
  letI : Module Rᵐᵒᵖ (I ⧸ A') := quotBimodule A' hA'
  have : SMulCommClass R Rᵐᵒᵖ (I ⧸ A') := quotBimodule_smulCommClass A' hA'
  have : SMulCommClass Rᵐᵒᵖ R (I ⧸ A') := SMulCommClass.symm R Rᵐᵒᵖ (I ⧸ A')
  have : IsNoetherian Rᵐᵒᵖ I :=
    isNoetherian_of_injective (idealRightModuleEquiv I).toLinearMap
      (idealRightModuleEquiv I).injective
  have : Module.Finite Rᵐᵒᵖ (I ⧸ A') :=
    Module.Finite.of_surjective (quotBimoduleMk A' hA') (quotBimoduleMk_surjective A' hA')
  -- the bimodule is nonzero
  have : Nontrivial (I ⧸ A') := by
    obtain ⟨x, hxI, hxA⟩ := SetLike.exists_of_lt hA.lt_inf
    refine ⟨⟨A'.mkQ ⟨x, hxI⟩, 0, fun h0 => hxA ?_⟩⟩
    exact (hA'mem _).1 ((Submodule.Quotient.mk_eq_zero A').1 h0)
  -- the actions
  have hsmul : ∀ (r : R) (x : I), r • A'.mkQ x = A'.mkQ ⟨r * x, I.mul_mem_left r x.2⟩ :=
    fun r x => rfl
  have hopsmul : ∀ (a : Rᵐᵒᵖ) (x : I), a • A'.mkQ x = A'.mkQ ⟨x * a.unop, I.mul_mem_right _ x.2⟩ :=
    fun a x => rfl
  have hQkill : ∀ q ∈ Q, ∀ y : I ⧸ A', q • y = 0 := by
    intro q hq y
    obtain ⟨x, rfl⟩ := A'.mkQ_surjective y
    rw [hsmul]
    exact (Submodule.Quotient.mk_eq_zero A').2 ((hA'mem _).2 (hA.mul_mem q hq _ x.2.2))
  have hPkill : ∀ p ∈ opIdeal P, ∀ y : I ⧸ A', p • y = 0 := by
    intro p hp y
    obtain ⟨x, rfl⟩ := A'.mkQ_surjective y
    rw [hopsmul]
    exact (Submodule.Quotient.mk_eq_zero A').2 ((hA'mem _).2 (hA.mul_mem _ x.2.1 _ (mem_opIdeal.1 hp)))
  have hQtf : ∀ c : R, RegMod Q c → ∀ y : I ⧸ A', c • y = 0 → y = 0 := by
    intro c hc y hcy
    obtain ⟨x, rfl⟩ := A'.mkQ_surjective y
    rw [hsmul] at hcy
    exact (Submodule.Quotient.mk_eq_zero A').2
      ((hA'mem _).2 (hA.left_tf c hc x x.2 ((hA'mem _).1 ((Submodule.Quotient.mk_eq_zero A').1 hcy))))
  have hPtf : ∀ c : Rᵐᵒᵖ, RegMod (opIdeal P) c → ∀ y : I ⧸ A', c • y = 0 → y = 0 := by
    intro c hc y hcy
    obtain ⟨x, rfl⟩ := A'.mkQ_surjective y
    rw [hopsmul] at hcy
    exact (Submodule.Quotient.mk_eq_zero A').2
      ((hA'mem _).2 (hA.right_tf _ (regMod_unop'' hc) x x.2
        ((hA'mem _).1 ((Submodule.Quotient.mk_eq_zero A').1 hcy))))
  constructor
  · intro hQA
    have : IsArtinian R (I ⧸ A') := isArtinian_of_finite_of_annihilated Q _ hQkill
    have : IsArtinian Rᵐᵒᵖ (I ⧸ A') := lenagan_bimodule (S := Rᵐᵒᵖ) (S' := R) (I ⧸ A')
    have := isArtinian_quotient_of_torsionFree (R := Rᵐᵒᵖ) (V := I ⧸ A')
      (isPrimeTwoSided_opIdeal' hP) hPkill hPtf
    exact (isArtinian_quotient_iff_op P).2 this
  · intro hPA
    have : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ opIdeal P) := (isArtinian_quotient_iff_op P).1 hPA
    have : IsArtinian Rᵐᵒᵖ (I ⧸ A') := isArtinian_of_finite_of_annihilated (opIdeal P) _ hPkill
    have : IsArtinian R (I ⧸ A') := lenagan_bimodule (S := R) (S' := Rᵐᵒᵖ) (I ⧸ A')
    exact isArtinian_quotient_of_torsionFree hQ hQkill hQtf

/-- **Lemma `lem:artclique`** (GW Thm 7.11, Lenagan's lemma): in a ring noetherian on both sides,
if `Q ⇝ P` then `R/Q` is artinian iff `R/P` is. -/
theorem isLinked_isArtinian_iff {Q P : Ideal R} [Q.IsTwoSided] [P.IsTwoSided]
    (hQ : IsPrimeTwoSided Q) (hP : IsPrimeTwoSided P) (h : IsLinked Q P) :
    IsArtinian R (R ⧸ Q) ↔ IsArtinian R (R ⧸ P) := by
  obtain ⟨A, hA2, hA⟩ := h
  exact ⟨(linked_aux hQ hP hA).1, (linked_aux hQ hP hA).2⟩

/-- Links between primes, with the ideals bundled with their primality. -/
def IsPrimeLinked (Q P : {I : Ideal R // IsPrimeTwoSided I}) : Prop := IsLinked Q.1 P.1

/-- **Lemma `lem:artclique`, second sentence**: the set of primes with artinian factor ring is a
union of cliques (cliques taken in the link graph on prime ideals). -/
theorem LinkClique.isArtinian_iff {Q P : {I : Ideal R // IsPrimeTwoSided I}}
    (h : Relation.EqvGen IsPrimeLinked Q P) :
    IsArtinian R (R ⧸ Q.1) ↔ IsArtinian R (R ⧸ P.1) := by
  induction h with
  | rel a b hab =>
    have := a.2.isTwoSided
    have := b.2.isTwoSided
    exact isLinked_isArtinian_iff a.2 b.2 hab
  | refl => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

end ArtClique

end JacobsonConjecture
