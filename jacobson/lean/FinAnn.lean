/-
Copyright: see repository README.

# Finite annihilation (paper `thm:finann`, `cor:fbn`, `thm:finanncrit`)

Left-module mirrors of:
* **`thm:finann`** (`finann`): let `R` be noetherian (both sides) and `W` a finitely generated
  module with essential socle. If `ann W` is the annihilator of finitely many elements of `W`,
  then `W` has finite length and `Jᵏ W = 0` for some `k`. The proof embeds `R ⧸ ann W` in `Wᵗ`,
  whose socle is essential (`isEssential_soc_pi`), so `R ⧸ ann W` has essential socle and is
  artinian by Ginn–Moss (`ginnMoss`).
* **`cor:fbn`** (a) `not_isFinitelyAnnihilated_of_witness`, (b) `exists_jacobson_pow_smul_eq_bot_of_bimodule`.
* **`thm:finanncrit`**, second statement: (FA_k) ⇒ (JT_k) (`JT_of_FA`), and the full criterion
  (`jOmega_eq_bot_of_FA`, `finanncrit`).

`IsFinitelyAnnihilated R M`: some finite family `w` has `∀ r, (∀ i, r wᵢ = 0) → r M = 0`.
-/
import GinnMoss
import ResidualJT

universe u

namespace JacobsonConjecture

open Submodule Function

set_option linter.style.haveILetI false

/-! ### Socles under ring change, products and embeddings -/

section SocTransfer

variable {S S₁ M : Type*} [Ring S] [Ring S₁] [AddCommGroup M] [Module S M] [Module S₁ M]
  (f : S →+* S₁) (hf : Surjective f) (hfM : ∀ (s : S) (m : M), f s • m = s • m)

include hf hfM in
theorem submoduleRestrictIso_soc :
    submoduleRestrictIso f hf hfM (soc S₁ M) = soc S M := by
  let e := submoduleRestrictIso f hf hfM
  have hset : {m : Submodule S M | IsSimpleModule S m} = e '' {m | IsSimpleModule S₁ m} := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_image, isSimpleModule_iff_isAtom]
    constructor
    · intro hm
      refine ⟨e.symm m, ?_, e.apply_symm_apply m⟩
      rwa [← e.isAtom_iff, e.apply_symm_apply]
    · rintro ⟨m', hm', rfl⟩
      exact (e.isAtom_iff m').mpr hm'
  rw [soc, soc, hset, e.map_sSup, sSup_image]

include hf hfM in
theorem isEssential_soc_iff_of_surjective : IsEssential (soc S₁ M) ↔ IsEssential (soc S M) := by
  let e := submoduleRestrictIso f hf hfM
  rw [← submoduleRestrictIso_soc f hf hfM]
  constructor
  · intro h L hL
    have h1 : Disjoint (soc S₁ M) (e.symm L) := by
      have := hL.map_orderIso e.symm
      rwa [e.symm_apply_apply] at this
    have h2 := h _ h1
    rw [← e.apply_symm_apply L, h2, e.map_bot]
  · intro h L hL
    have h1 := h _ (hL.map_orderIso e)
    rw [← e.symm_apply_apply L, h1, e.symm.map_bot]

end SocTransfer

section SocProd

variable {R : Type*} [Ring R]

theorem isEssential_soc_prod {M P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup P]
    [Module R P] (hM : IsEssential (soc R M)) (hP : IsEssential (soc R P)) :
    IsEssential (soc R (M × P)) := by
  rw [isEssential_iff_exists_smul] at hM hP ⊢
  have hmem : ∀ a b, a ∈ soc R M → b ∈ soc R P → ((a, b) : M × P) ∈ soc R (M × P) := by
    intro a b ha hb
    have h1 : LinearMap.inl R M P a ∈ soc R (M × P) :=
      map_soc_le (LinearMap.inl R M P) (Submodule.mem_map_of_mem ha)
    have h2 : LinearMap.inr R M P b ∈ soc R (M × P) :=
      map_soc_le (LinearMap.inr R M P) (Submodule.mem_map_of_mem hb)
    have := Submodule.add_mem _ h1 h2
    simpa using this
  rintro ⟨m, p⟩ hx
  by_cases hm : m = 0
  · subst hm
    have hp : p ≠ 0 := fun hp => hx (by rw [hp]; rfl)
    obtain ⟨r, hr, hr0⟩ := hP p hp
    refine ⟨r, ?_, ?_⟩
    · simpa using hmem 0 (r • p) (Submodule.zero_mem _) hr
    · intro h
      exact hr0 (congrArg Prod.snd h)
  · obtain ⟨r, hr, hr0⟩ := hM m hm
    by_cases hp : r • p = 0
    · refine ⟨r, ?_, ?_⟩
      · simpa [hp] using hmem (r • m) 0 hr (Submodule.zero_mem _)
      · intro h
        exact hr0 (congrArg Prod.fst h)
    · obtain ⟨r', hr', hr'0⟩ := hP (r • p) hp
      refine ⟨r' * r, ?_, ?_⟩
      · simpa [mul_smul] using hmem (r' • r • m) (r' • r • p) (Submodule.smul_mem _ r' hr) hr'
      · intro h
        apply hr'0
        have := congrArg Prod.snd h
        simpa [mul_smul] using this

theorem isEssential_soc_of_linearEquiv {M P : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] (e : M ≃ₗ[R] P) (hM : IsEssential (soc R M)) :
    IsEssential (soc R P) := by
  have h1 : IsEssential ((soc R M).map (e : M →ₗ[R] P)) :=
    hM.map e.injective (by rw [LinearMap.range_eq_top.mpr e.surjective]; exact isEssential_top)
  exact h1.mono (map_soc_le _)

theorem isEssential_soc_pi {W : Type*} [AddCommGroup W] [Module R W] (hW : IsEssential (soc R W)) :
    ∀ t : ℕ, IsEssential (soc R (Fin t → W))
  | 0 => by
    intro L _
    exact Subsingleton.elim _ _
  | t + 1 =>
    isEssential_soc_of_linearEquiv (Fin.consLinearEquiv R (fun _ : Fin (t + 1) => W))
      (isEssential_soc_prod hW (isEssential_soc_pi hW t))

/-- If `f : N → M` is injective and `M` has essential socle, so does `N`. -/
theorem isEssential_soc_of_injective {N M : Type*} [AddCommGroup N] [Module R N] [AddCommGroup M]
    [Module R M] (f : N →ₗ[R] M) (hf : Injective f) (hM : IsEssential (soc R M)) :
    IsEssential (soc R N) := by
  refine (hM.comap f).mono ?_
  haveI : IsSemisimpleModule R ((soc R M).comap f) :=
    IsSemisimpleModule.of_injective ((f.restrict (p := (soc R M).comap f) (q := soc R M)
      fun _ hx => hx)) (fun x y h => Subtype.ext (hf (congrArg Subtype.val h)))
  exact le_soc_of_isSemisimpleModule _

end SocProd

/-! ### `thm:finann` -/

section FinAnn

variable {R : Type u} [Ring R]

variable (R) in
/-- `M` is **finitely annihilated** if its annihilator is the annihilator of finitely many of its
elements. -/
def IsFinitelyAnnihilated (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  ∃ (t : ℕ) (w : Fin t → M), ∀ r : R, (∀ i, r • w i = 0) → ∀ x : M, r • x = 0

/-- **Theorem `thm:finann`** (left mirror). Let `R` be noetherian on both sides and `W` a
finitely generated module with essential socle. If `W` is finitely annihilated, then `W` is
artinian (so of finite length) and `Jᵏ W = 0` for some `k`. -/
theorem finann [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] {W : Type u} [AddCommGroup W]
    [Module R W] [Module.Finite R W] (hW : IsEssential (soc R W))
    (hfa : IsFinitelyAnnihilated R W) :
    IsArtinian R W ∧ ∃ k : ℕ, Ring.jacobson R ^ k • (⊤ : Submodule R W) = ⊥ := by
  obtain ⟨t, w, hw⟩ := hfa
  let φ : R →ₗ[R] (Fin t → W) := LinearMap.pi fun i => LinearMap.toSpanSingleton R W (w i)
  have hφ : ∀ r, φ r = fun i => r • w i := fun r => rfl
  set L := LinearMap.ker φ
  have hL : ∀ r, r ∈ L ↔ ∀ x : W, r • x = 0 := by
    intro r
    rw [LinearMap.mem_ker, hφ, funext_iff]
    exact ⟨fun h => hw r h, fun h i => h (w i)⟩
  haveI : Ideal.IsTwoSided L := ⟨fun {a} b ha => by
    rw [hL] at ha ⊢
    intro x
    rw [mul_smul]
    exact ha _⟩
  -- `R ⧸ L` embeds in `Wᵗ`, so it has essential socle
  let ψ := L.liftQ φ le_rfl
  have hψ : Injective ψ := LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  have hsoc : IsEssential (soc R (R ⧸ L)) :=
    isEssential_soc_of_injective ψ hψ (isEssential_soc_pi hW t)
  have hsocA : IsEssential (soc (R ⧸ L) (R ⧸ L)) :=
    (isEssential_soc_iff_of_surjective (Ideal.Quotient.mk L) Ideal.Quotient.mk_surjective
      (quotient_mk_smul_eq L)).mpr hsoc
  haveI : IsArtinianRing (R ⧸ L) := (ginnMoss hsocA).1
  -- `W` is a finitely generated `R ⧸ L`-module
  have htor : Module.IsTorsionBySet R W L := fun x a => (hL a).mp a.2 x
  letI : Module (R ⧸ L) W := htor.module
  haveI : IsScalarTower R (R ⧸ L) W := ⟨fun s q x => by
    induction q using Quotient.inductionOn' with
    | h r => exact mul_smul s r x⟩
  haveI : Module.Finite (R ⧸ L) W := Module.Finite.of_restrictScalars_finite R _ _
  haveI hart : IsArtinian R W :=
    (isArtinian_iff_of_surjective (Ideal.Quotient.mk L) Ideal.Quotient.mk_surjective
      (fun _ _ => rfl)).mp inferInstance
  obtain ⟨k, hk⟩ := exists_jacobson_pow_le_annihilator (R := R) (M := W)
  exact ⟨hart, k, jacobson_pow_le_annihilator_iff.mp hk⟩

/-- **Corollary `cor:fbn`(a)** (left mirror): a witness (a finitely generated subdirectly
irreducible module with `Jⁿ W ≠ 0` for all `n`) is never finitely annihilated. -/
theorem not_isFinitelyAnnihilated_of_witness [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    {W : Type u} [AddCommGroup W] [Module R W] [Module.Finite R W]
    (hsi : IsSubdirectlyIrreducible R W)
    (hpow : ∀ n : ℕ, Ring.jacobson R ^ n • (⊤ : Submodule R W) ≠ ⊥) :
    ¬ IsFinitelyAnnihilated R W := fun hfa =>
  let ⟨k, hk⟩ := (finann hsi.isEssential_soc hfa).2
  hpow k hk

/-- **Corollary `cor:fbn`(b)** (left mirror): if `R` is noetherian, `A` is any ring, and `M` is
an `R`-`A`-bimodule (commuting actions), finitely generated over both, whose `R`-socle is
essential, then `J(R)ᵏ M = 0` for some `k`. -/
theorem exists_jacobson_pow_smul_eq_bot_of_bimodule [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    {A : Type*} [Ring A] {M : Type u} [AddCommGroup M] [Module R M] [Module A M]
    [SMulCommClass R A M] [Module.Finite R M] [Module.Finite A M] (hM : IsEssential (soc R M)) :
    ∃ k : ℕ, Ring.jacobson R ^ k • (⊤ : Submodule R M) = ⊥ := by
  obtain ⟨t, g, hg⟩ := Module.Finite.exists_fin (R := A) (M := M)
  refine (finann hM ⟨t, g, fun r hr x => ?_⟩).2
  have hx : x ∈ (⊤ : Submodule A M) := trivial
  rw [← hg] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hr i
  | zero => exact smul_zero r
  | add y z _ _ hy hz => rw [smul_add, hy, hz, add_zero]
  | smul a y _ hy => rw [smul_comm, hy, smul_zero]

end FinAnn

/-! ### The finite-annihilation criterion -/

section Criterion

variable {R : Type u} [Ring R]

variable (R) in
/-- **Condition (FA_k)** (left mirror): every subdirectly irreducible quotient of the left module
`Jᵏ` is finitely annihilated. -/
def FA (k : ℕ) : Prop :=
  ∀ K : Submodule R ↥(Ring.jacobson R ^ k),
    IsSubdirectlyIrreducible R (↥(Ring.jacobson R ^ k) ⧸ K) →
      IsFinitelyAnnihilated R (↥(Ring.jacobson R ^ k) ⧸ K)

/-- **Theorem `thm:finanncrit`, second statement** (left mirror): for `R` noetherian,
(FA_k) ⇒ (JT_k). -/
theorem JT_of_FA [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (k : ℕ) (h : FA R k) : JT R k :=
  fun K hK => (finann hK.isEssential_soc (h K hK)).2

/-- (FA_k) implies Jacobson's conjecture `J_ω = 0` for a noetherian ring. -/
theorem jOmega_eq_bot_of_FA [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (k : ℕ) (h : FA R k) :
    jOmega R = ⊥ :=
  jOmega_eq_bot_of_JT_si k (JT_of_FA k h)

/-- **Theorem `thm:finanncrit`** (left mirror), both statements: for `R` noetherian on both
sides, (JT_k) ⇒ `J_ω = 0`, and (FA_k) ⇒ (JT_k). -/
theorem finanncrit [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (k : ℕ) :
    (JT R k → jOmega R = ⊥) ∧ (FA R k → JT R k) :=
  ⟨jOmega_eq_bot_of_JT_si k, JT_of_FA k⟩

end Criterion

end JacobsonConjecture
