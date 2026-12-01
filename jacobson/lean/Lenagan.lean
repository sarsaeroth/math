/-
Copyright: see repository README.

# Lenagan's theorem (bimodule form)

**Lenagan's theorem** (1975; Goodearl–Warfield 2nd ed. Thm 7.10, McConnell–Robson 4.1.6):
in a ring noetherian on both sides, a two-sided ideal that is artinian as a left module is
artinian as a right module, and conversely.

We prove the bimodule form (`lenagan_bimodule`): let `S` be a left noetherian ring, `S'` any
ring, and `B` an `S`-`S'`-bimodule (an `S`-module and an `S'`-module with commuting actions)
which is finitely generated over `S` and of finite length over `S'`. Then `B` is artinian (hence
of finite length) over `S`. Right modules are modules over the opposite ring, so with `S = R`,
`S' = Rᵐᵒᵖ` and `B = I` this says: a two-sided ideal of finite right length has finite left
length (`isArtinian_left_of_right`); with `S = Rᵐᵒᵖ`, `S' = R` it gives the converse
(`isArtinian_right_of_left`).

## Proof
Induction on the left Krull dimension `lK S`. Let `N` be the largest nilpotent ideal of `S`
(`exists_nilpotent_semiprime`); `S ⧸ N` is semiprime. The sub-bimodules `Nⁱ B` filter `B` with
factors killed by `N`, so it suffices to treat bimodules over the semiprime ring `S ⧸ N`.
Over a semiprime left noetherian ring `S` (`lenagan_semiprime`):
* the torsion part `t(B) = {b | c b = 0 for some regular c}` is a sub-bimodule (Ore condition).
  It is finitely generated torsion, so `Kdim t(B) < lK S` (drop lemma,
  `kdim_lt_lK_of_torsion`); `S ⧸ ann t(B)` embeds in `t(B)ᵐ`, so it has smaller left Krull
  dimension and induction applies.
* on the torsion-free part, left multiplication by a regular `c` is an injective `S'`-linear
  endomorphism of a module of finite length, so it is bijective; a chain argument in the
  noetherian `S`-module `Bᵐ` shows that its inverse is left multiplication by some `s ∈ S`
  (`exists_smul_smul_eq_self`). Hence every essential submodule contains `c b = b`… for all
  `b`, so it is everything, and the torsion-free part is semisimple
  (`isArtinian_of_torsionFree`).

Everything is sorry-free and uses only the standard axioms.
-/
import Goldie
import KrullDim
import Mathlib.RingTheory.FiniteLength
import Mathlib.Algebra.Module.Torsion.Basic

universe u v

set_option linter.style.haveILetI false

namespace JacobsonConjecture

open Submodule nonZeroDivisors Function

/-! ### Sub- and quotient bimodules -/

section Bimodule

variable {S S' B : Type*} [Ring S] [Ring S'] [AddCommGroup B] [Module S B] [Module S' B]
  [SMulCommClass S S' B]

variable (S) in
/-- Left multiplication by `a : S'`, as an `S`-linear endomorphism. -/
def smulEnd (a : S') : B →ₗ[S] B where
  toFun x := a • x
  map_add' := smul_add a
  map_smul' s x := (smul_comm s a x).symm

@[simp] lemma smulEnd_apply (a : S') (x : B) : smulEnd S a x = a • x := rfl

/-- An `S`-submodule stable under `S'` is an `S'`-module. -/
@[reducible] def subBimodule (p : Submodule S B) (hp : ∀ (a : S') (x : B), x ∈ p → a • x ∈ p) :
    Module S' p where
  smul a x := ⟨a • (x : B), hp a x x.2⟩
  one_smul x := Subtype.ext (one_smul S' (x : B))
  mul_smul a b x := Subtype.ext (mul_smul a b (x : B))
  smul_zero a := Subtype.ext (smul_zero a)
  smul_add a x y := Subtype.ext (smul_add a (x : B) y)
  add_smul a b x := Subtype.ext (add_smul a b (x : B))
  zero_smul x := Subtype.ext (zero_smul S' (x : B))

lemma subBimodule_smulCommClass (p : Submodule S B) (hp : ∀ (a : S') (x : B), x ∈ p → a • x ∈ p) :
    letI := subBimodule p hp
    SMulCommClass S S' p :=
  letI := subBimodule p hp
  ⟨fun s a x => Subtype.ext (smul_comm s a (x : B))⟩

/-- The inclusion of a sub-bimodule, as an `S'`-linear map. -/
def subBimoduleVal (p : Submodule S B) (hp : ∀ (a : S') (x : B), x ∈ p → a • x ∈ p) :
    letI := subBimodule p hp
    p →ₗ[S'] B :=
  letI := subBimodule p hp
  { toFun := Subtype.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- The action of `S'` on `B ⧸ p` by `S`-linear endomorphisms. -/
def quotAct (p : Submodule S B) (hp : ∀ (a : S') (x : B), x ∈ p → a • x ∈ p) :
    S' →+* Module.End S (B ⧸ p) where
  toFun a := p.mapQ p (smulEnd S a) (fun x hx => hp a x hx)
  map_one' := by
    ext x
    show Submodule.Quotient.mk ((1 : S') • x) = Submodule.Quotient.mk x
    rw [one_smul]
  map_mul' a b := by
    ext x
    show Submodule.Quotient.mk ((a * b) • x) = Submodule.Quotient.mk (a • b • x)
    rw [mul_smul]
  map_zero' := by
    ext x
    show Submodule.Quotient.mk ((0 : S') • x) = 0
    rw [zero_smul]
    rfl
  map_add' a b := by
    ext x
    show Submodule.Quotient.mk (p := p) ((a + b) • x) =
      Submodule.Quotient.mk (p := p) (a • x) + Submodule.Quotient.mk (p := p) (b • x)
    rw [add_smul]
    rfl

/-- A quotient of `B` by an `S'`-stable `S`-submodule is an `S'`-module. -/
@[reducible] def quotBimodule (p : Submodule S B) (hp : ∀ (a : S') (x : B), x ∈ p → a • x ∈ p) :
    Module S' (B ⧸ p) :=
  Module.compHom (B ⧸ p) (quotAct p hp)

lemma quotBimodule_smulCommClass (p : Submodule S B)
    (hp : ∀ (a : S') (x : B), x ∈ p → a • x ∈ p) :
    letI := quotBimodule p hp
    SMulCommClass S S' (B ⧸ p) :=
  letI := quotBimodule p hp
  ⟨fun s a q => ((quotAct p hp a).map_smul s q).symm⟩

/-- The projection onto a quotient bimodule, as an `S'`-linear map. -/
def quotBimoduleMk (p : Submodule S B) (hp : ∀ (a : S') (x : B), x ∈ p → a • x ∈ p) :
    letI := quotBimodule p hp
    B →ₗ[S'] B ⧸ p :=
  letI := quotBimodule p hp
  { toFun := p.mkQ
    map_add' := map_add _
    map_smul' := fun _ _ => rfl }

lemma quotBimoduleMk_surjective (p : Submodule S B)
    (hp : ∀ (a : S') (x : B), x ∈ p → a • x ∈ p) : Surjective (quotBimoduleMk p hp) :=
  p.mkQ_surjective

end Bimodule

/-! ### Changing the ring along a surjection -/

section Transfer

variable {S S₁ M : Type*} [Ring S] [Ring S₁] [AddCommGroup M] [Module S M] [Module S₁ M]
  (f : S →+* S₁) (hf : Surjective f) (hfM : ∀ (s : S) (m : M), f s • m = s • m)

/-- Along a surjective ring map compatible with the actions, submodules over the two rings
coincide. -/
def submoduleRestrictIso : Submodule S₁ M ≃o Submodule S M where
  toFun p :=
    { carrier := p
      add_mem' := p.add_mem
      zero_mem' := p.zero_mem
      smul_mem' := fun s m hm => by
        rw [← hfM]
        exact p.smul_mem _ hm }
  invFun q :=
    { carrier := q
      add_mem' := q.add_mem
      zero_mem' := q.zero_mem
      smul_mem' := fun t m hm => by
        obtain ⟨s, rfl⟩ := hf t
        rw [hfM]
        exact q.smul_mem s hm }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

include hf hfM in
theorem isArtinian_iff_of_surjective : IsArtinian S₁ M ↔ IsArtinian S M :=
  ⟨fun _ => (submoduleRestrictIso f hf hfM).symm.strictMono.wellFoundedLT,
    fun _ => (submoduleRestrictIso f hf hfM).strictMono.wellFoundedLT⟩

include hf hfM in
theorem isNoetherian_iff_of_surjective : IsNoetherian S₁ M ↔ IsNoetherian S M := by
  rw [isNoetherian_iff, isNoetherian_iff]
  exact ⟨fun _ => (submoduleRestrictIso f hf hfM).symm.strictMono.wellFoundedGT,
    fun _ => (submoduleRestrictIso f hf hfM).strictMono.wellFoundedGT⟩

end Transfer

section TransferKdim

variable {S S₁ : Type*} {M : Type v} [Ring S] [Ring S₁] [AddCommGroup M] [Module S M]
  [Module S₁ M]

theorem kdim_eq_of_surjective (f : S →+* S₁) (hf : Surjective f)
    (hfM : ∀ (s : S) (m : M), f s • m = s • m) : kdim S₁ M = kdim S M := by
  let e := submoduleRestrictIso f hf hfM
  have h := Deviation.dev_orderIso e ⊥ ⊤
  rw [e.map_bot, e.map_top] at h
  exact h.symm

end TransferKdim

section QuotientRing

variable {S : Type u} [Ring S] (L : Ideal S) [L.IsTwoSided]

lemma quotient_mk_smul_eq (s : S) (m : S ⧸ L) : Ideal.Quotient.mk L s • m = s • m := by
  induction m using Quotient.inductionOn' with
  | h x => rfl

instance isNoetherianRing_quotient [IsNoetherianRing S] : IsNoetherianRing (S ⧸ L) :=
  (isNoetherian_iff_of_surjective (Ideal.Quotient.mk L) Ideal.Quotient.mk_surjective
    (quotient_mk_smul_eq L)).mpr inferInstance

theorem lK_quotient_eq : lK (S ⧸ L) = kdim S (S ⧸ L) :=
  kdim_eq_of_surjective (Ideal.Quotient.mk L) Ideal.Quotient.mk_surjective (quotient_mk_smul_eq L)

theorem lK_quotient_le : lK (S ⧸ L) ≤ lK S := by
  rw [lK_quotient_eq]
  exact kdim_quotient_le L

end QuotientRing

/-! ### Krull dimension of finite powers and of torsion modules -/

section KdimPi

variable {R : Type*} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

theorem kdim_prod {P : Type v} [AddCommGroup P] [Module R P] :
    kdim R (M × P) = max (kdim R M) (kdim R P) :=
  kdim_eq_max_of_exact (LinearMap.inl R M P) (LinearMap.snd R M P) LinearMap.inl_injective
    LinearMap.snd_surjective (LinearMap.range_inl R M P)

theorem kdim_pi_le (n : ℕ) : kdim R (Fin n → M) ≤ kdim R M := by
  induction n with
  | zero =>
    have : kdim R (Fin 0 → M) = ⊥ := kdim_eq_bot_iff.mpr inferInstance
    rw [this]
    exact bot_le
  | succ n ih =>
    rw [← kdim_congr (Fin.consLinearEquiv R (fun _ : Fin (n + 1) => M)), kdim_prod]
    exact max_le le_rfl ih

end KdimPi

section Torsion

variable {S : Type*} [Ring S] [IsNoetherianRing S] (hS : IsSemiprimeRing S)
  {B : Type*} [AddCommGroup B] [Module S B]

include hS in
/-- Finitely many torsion elements are killed by one regular element (left Ore condition). -/
theorem exists_regular_smul_eq_zero (F : Finset B) (hF : ∀ x ∈ F, ∃ c ∈ S⁰, c • x = 0) :
    ∃ d ∈ S⁰, ∀ x ∈ F, d • x = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert y F _ ih =>
    obtain ⟨d, hd, hdF⟩ := ih (fun x hx => hF x (Finset.mem_insert_of_mem hx))
    obtain ⟨c, hc, hcy⟩ := hF y (Finset.mem_insert_self y F)
    obtain ⟨r', s', hs', h⟩ := exists_oreCondition hS d hc
    refine ⟨s' * d, mul_mem hs' hd, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [h, mul_smul, hcy, smul_zero]
    · rw [mul_smul, hdF x hx, smul_zero]

variable (B) in
/-- The torsion submodule `{b | c b = 0 for some regular c}` of a module over a semiprime left
noetherian ring. -/
def torsionSub : Submodule S B where
  carrier := {x | ∃ c ∈ S⁰, c • x = 0}
  zero_mem' := ⟨1, one_mem _, smul_zero _⟩
  add_mem' := by
    classical
    intro x y hx hy
    obtain ⟨d, hd, h⟩ := exists_regular_smul_eq_zero hS {x, y} (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · rw [Finset.mem_singleton.mp hz]
        exact hy)
    exact ⟨d, hd, by rw [smul_add, h x (by simp), h y (by simp), add_zero]⟩
  smul_mem' := by
    rintro r x ⟨c, hc, hcx⟩
    obtain ⟨r', s', hs', h⟩ := exists_oreCondition hS r hc
    exact ⟨s', hs', by rw [smul_smul, h, mul_smul, hcx, smul_zero]⟩

lemma mem_torsionSub {x : B} : x ∈ torsionSub hS B ↔ ∃ c ∈ S⁰, c • x = 0 := Iff.rfl

/-- The quotient by the torsion submodule is torsion-free. -/
lemma torsionFree_quotient_torsionSub {c : S} (hc : c ∈ S⁰) (q : B ⧸ torsionSub hS B)
    (hq : c • q = 0) : q = 0 := by
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨d, hd, hdx⟩ := hq
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨d * c, mul_mem hd hc, by rw [mul_smul, hdx]⟩

end Torsion

section TorsionDrop

/-- **Torsion drop**: a finitely generated torsion module over a nontrivial semiprime left
noetherian ring has Krull dimension `< lK S`. -/
theorem kdim_lt_lK_of_torsion {S : Type u} [Ring S] [IsNoetherianRing S] [Nontrivial S]
    (hS : IsSemiprimeRing S) {M : Type u} [AddCommGroup M] [Module S M] [Module.Finite S M]
    (hM : ∀ x : M, ∃ c ∈ S⁰, c • x = 0) : kdim S M < lK S := by
  classical
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := S) (M := M)
  obtain ⟨d, hd, hdg⟩ := exists_regular_smul_eq_zero hS (Finset.univ.image g)
    (fun x _ => hM x)
  have hdg' : ∀ i, d • g i = 0 := fun i => hdg (g i) (Finset.mem_image_of_mem g (Finset.mem_univ i))
  let ψ : Fin n → (S ⧸ S ∙ d) →ₗ[S] M := fun i =>
    (S ∙ d).liftQ (LinearMap.toSpanSingleton S M (g i)) (by
      rw [Submodule.span_le]
      rintro _ rfl
      simpa using hdg' i)
  let φ : (Fin n → S ⧸ S ∙ d) →ₗ[S] M := ∑ i, (ψ i).comp (LinearMap.proj i)
  have hφ : Surjective φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hg, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i (Submodule.Quotient.mk 1), ?_⟩
    simp only [φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · simp [ψ]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, map_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hdl : ∀ x : S, x * d = 0 → x = 0 := fun x hx => (mem_nonZeroDivisors_iff.mp hd).2 x hx
  calc kdim S M ≤ kdim S (Fin n → S ⧸ S ∙ d) := kdim_le_of_surjective φ hφ
    _ ≤ kdim S (S ⧸ S ∙ d) := kdim_pi_le n
    _ < lK S := lK_quotient_span_lt d hdl

end TorsionDrop

/-! ### The torsion-free case -/

section TorsionFree

variable {S B : Type*} [Ring S] [IsNoetherianRing S] [AddCommGroup B] [Module S B]
  [Module.Finite S B]

/-- If left multiplication by `c ∈ S` is injective on `B`, then it is bijective (finite length
over `S'`) and its inverse is left multiplication by some `s ∈ S`: the chain `S · μᵏ(g)` in the
noetherian `S`-module `Bⁿ` (`g` a generating tuple over `S'`, `μ` the inverse) stabilizes. -/
theorem exists_smul_smul_eq_self (S' : Type*) [Ring S'] [Module S' B] [SMulCommClass S S' B]
    [IsArtinian S' B] [Module.Finite S' B] {c : S} (hc : ∀ b : B, c • b = 0 → b = 0) :
    ∃ s : S, ∀ b : B, s • c • b = b := by
  let lc : Module.End S' B := DistribSMul.toLinearMap S' B c
  have hinj : Injective lc := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun b hb => hc b hb
  have hsurj : Surjective lc := IsArtinian.surjective_of_injective_endomorphism lc hinj
  let e := LinearEquiv.ofBijective lc ⟨hinj, hsurj⟩
  let μ : Module.End S' B := e.symm.toLinearMap
  have hμ : ∀ b, c • μ b = b := fun b => e.apply_symm_apply b
  have hμ' : ∀ b, μ (c • b) = b := fun b => e.symm_apply_apply b
  have hpow : ∀ k b, (μ ^ k) ((lc ^ k) b) = b := by
    intro k
    induction k with
    | zero => intro b; rfl
    | succ k ih =>
      intro b
      rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      exact (congrArg (μ ^ k) (hμ' _)).trans (ih b)
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := S') (M := B)
  let y : ℕ → (Fin n → B) := fun k i => (μ ^ k) (g i)
  have hy : ∀ k, y k = c • y (k + 1) := by
    intro k
    funext i
    simp only [y, Pi.smul_apply, pow_succ', mul_apply_eq_comp]
    exact (hμ _).symm
  have hmono : Monotone fun k => (S ∙ y k : Submodule S (Fin n → B)) := by
    refine monotone_nat_of_le_succ fun k => ?_
    rw [Submodule.span_singleton_le_iff_mem, hy k]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨k, hk⟩ := (monotone_stabilizes_iff_noetherian (R := S) (M := Fin n → B)).mpr
    inferInstance ⟨_, hmono⟩
  have hmem : y (k + 1) ∈ (S ∙ y k : Submodule S (Fin n → B)) := by
    have h := hk (k + 1) (Nat.le_succ k)
    simp only [OrderHom.coe_mk] at h
    rw [h]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hmem
  have hext : μ ^ (k + 1) = (DistribSMul.toLinearMap S' B s) ∘ₗ μ ^ k := by
    refine LinearMap.ext_on hg ?_
    rintro _ ⟨i, rfl⟩
    have := congrFun hs i
    simp only [y, Pi.smul_apply] at this
    simp only [LinearMap.comp_apply, DistribSMul.toLinearMap_apply]
    exact this.symm
  have hμs : ∀ b, μ b = s • b := by
    intro b
    have h1 : μ b = (μ ^ (k + 1)) ((lc ^ k) b) := by
      rw [pow_succ', mul_apply_eq_comp, hpow]
    rw [h1, hext, LinearMap.comp_apply, hpow, DistribSMul.toLinearMap_apply]
  refine ⟨s, fun b => ?_⟩
  rw [← hμs]
  exact hμ' b

/-- **Torsion-free case.** Over a semiprime left noetherian ring, a bimodule that is finitely
generated and torsion-free on the left and of finite length on the right is semisimple, hence
artinian, on the left. -/
theorem isArtinian_of_torsionFree (S' : Type*) [Ring S'] [Module S' B] [SMulCommClass S S' B]
    [IsArtinian S' B] [Module.Finite S' B] (hS : IsSemiprimeRing S)
    (htf : ∀ c ∈ S⁰, ∀ b : B, c • b = 0 → b = 0) : IsArtinian S B := by
  have : IsSemisimpleModule S B := isSemisimpleModule_of_forall_isEssential fun E hE => by
    rw [eq_top_iff]
    intro b _
    obtain ⟨c, hcE, hc⟩ := exists_mem_nonZeroDivisors_of_isEssential hS
      (hE.comap (LinearMap.toSpanSingleton S B b))
    obtain ⟨s, hs⟩ := exists_smul_smul_eq_self S' (htf c hc)
    rw [← hs b]
    refine E.smul_mem s ?_
    simpa using hcE
  infer_instance

end TorsionFree

/-! ### The largest nilpotent ideal -/

section Nilpotent

variable {S : Type*} [Ring S]

/-- The two-sided ideal `S x S` (as the left ideal spanned by `x S`). -/
def twoSidedSpan (x : S) : Ideal S := Submodule.span S (Set.range fun r : S => x * r)

instance (x : S) : (twoSidedSpan x).IsTwoSided where
  mul_mem_of_left := by
    intro b r hb
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r', rfl⟩ := hy
      rw [mul_assoc]
      exact Submodule.subset_span ⟨r' * r, rfl⟩
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [add_mul]; exact Submodule.add_mem _ hy hz
    | smul a y _ hy => rw [smul_eq_mul, mul_assoc]; exact Submodule.smul_mem _ a hy

lemma mem_twoSidedSpan_self (x : S) : x ∈ twoSidedSpan x :=
  Submodule.subset_span ⟨1, mul_one x⟩

/-- If `x S x ⊆ N` then `(S x S)² ⊆ N`. -/
lemma twoSidedSpan_mul_le {N : Ideal S} [N.IsTwoSided] {x : S} (hx : ∀ r, x * r * x ∈ N) :
    twoSidedSpan x * twoSidedSpan x ≤ N := by
  -- first: `(x r) b ∈ N` for every `b ∈ S x S` and every `r`
  have h1 : ∀ b ∈ twoSidedSpan x, ∀ r, x * r * b ∈ N := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r', rfl⟩ := hy
      intro r
      rw [← mul_assoc]
      exact N.mul_mem_right r' (hx r)
    | zero => intro r; rw [mul_zero]; exact N.zero_mem
    | add y z _ _ hy hz => intro r; rw [mul_add]; exact N.add_mem (hy r) (hz r)
    | smul a y _ hy =>
      intro r
      rw [smul_eq_mul, ← mul_assoc, mul_assoc x r a]
      exact hy (r * a)
  rw [Submodule.mul_le]
  intro a ha b hb
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨r', rfl⟩ := hy
    exact h1 b hb r'
  | zero => rw [zero_mul]; exact N.zero_mem
  | add y z _ _ hy hz => rw [add_mul]; exact N.add_mem hy hz
  | smul a y _ hy => rw [smul_eq_mul, mul_assoc]; exact N.mul_mem_left a hy

instance isTwoSided_sup (I K : Ideal S) [I.IsTwoSided] [K.IsTwoSided] : (I ⊔ K).IsTwoSided where
  mul_mem_of_left := by
    intro a b ha
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp ha
    rw [add_mul]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (I.mul_mem_right b hy))
      (Submodule.mem_sup_right (K.mul_mem_right b hz))

/-- **Largest nilpotent ideal.** A left noetherian ring has a nilpotent two-sided ideal `N`
with `S ⧸ N` semiprime. -/
theorem exists_nilpotent_semiprime [IsNoetherianRing S] :
    ∃ (N : Ideal S) (_ : N.IsTwoSided) (k : ℕ), N ^ k = ⊥ ∧ IsSemiprimeRing (S ⧸ N) := by
  let 𝒩 : Set (Ideal S) := {I | I.IsTwoSided ∧ ∃ k : ℕ, I ^ k = ⊥}
  have hne : 𝒩.Nonempty := ⟨⊥, inferInstance, 1, Submodule.pow_one _⟩
  obtain ⟨N, ⟨hN2, k, hNk⟩, hmax⟩ :=
    (set_has_maximal_iff_noetherian (R := S) (M := S)).2 inferInstance 𝒩 hne
  refine ⟨N, hN2, k, hNk, ?_⟩
  rw [isSemiprimeRing_iff]
  intro a ha
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hx : ∀ r, x * r * x ∈ N := fun r => by
    have := ha (Ideal.Quotient.mk N r)
    rwa [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at this
  let A := N ⊔ twoSidedSpan x
  have hA2 : A * A ≤ N := by
    simp only [A, Submodule.sup_mul, Submodule.mul_sup]
    refine sup_le (sup_le Ideal.mul_le_right Ideal.mul_le_right)
      (sup_le Ideal.mul_le_left (twoSidedSpan_mul_le hx))
  have hAj : ∀ j : ℕ, A ^ (2 * j) ≤ N ^ j := by
    intro j
    induction j with
    | zero => exact le_of_eq rfl
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, Ideal.IsTwoSided.pow_add, Submodule.pow_succ N]
      refine Ideal.mul_mono ih ?_
      rw [Submodule.pow_succ, Submodule.pow_one]
      exact hA2
  have hAk : A ^ (2 * k) = ⊥ := le_bot_iff.mp (hNk ▸ hAj k)
  have hA : A ∈ 𝒩 := ⟨inferInstance, 2 * k, hAk⟩
  have hNA : N ≤ A := le_sup_left
  have hxA : x ∈ A := le_sup_right (a := N) (mem_twoSidedSpan_self x)
  rw [Ideal.Quotient.eq_zero_iff_mem]
  by_contra hxN
  exact hmax A hA (lt_of_le_of_ne hNA fun h => hxN (h ▸ hxA))

end Nilpotent

/-! ### The induction on Krull dimension -/

section Main

variable (S' : Type u) [Ring S']

/-- The conclusion of Lenagan's theorem for a fixed left ring `S` and right ring `S'`: every
`S`-`S'`-bimodule that is finitely generated over `S` and of finite length over `S'` is
artinian over `S`. -/
def LenaganFor (S : Type u) [Ring S] : Prop :=
  ∀ (B : Type u) [AddCommGroup B] [Module S B] [Module S' B] [SMulCommClass S S' B]
    [Module.Finite S B] [IsArtinian S' B] [IsNoetherian S' B], IsArtinian S B

variable {S'}

/-- **Semiprime step.** If `S` is semiprime left noetherian and Lenagan's theorem holds for all
rings of smaller left Krull dimension, it holds for `S`. -/
theorem lenagan_semiprime {S : Type u} [Ring S] [IsNoetherianRing S] (hS : IsSemiprimeRing S)
    (IH : ∀ (S₁ : Type u) [Ring S₁] [IsNoetherianRing S₁], lK S₁ < lK S → LenaganFor S' S₁) :
    LenaganFor S' S := by
  intro B _ _ _ _ _ _ _
  set t := torsionSub hS B
  have ht : ∀ (a : S') (x : B), x ∈ t → a • x ∈ t := by
    rintro a x ⟨c, hc, hcx⟩
    exact ⟨c, hc, by rw [smul_comm, hcx, smul_zero]⟩
  rw [isArtinian_iff_submodule_quotient t]
  constructor
  · -- the torsion part: induction on the Krull dimension
    letI := subBimodule t ht
    haveI := subBimodule_smulCommClass t ht
    haveI : IsArtinian S' t :=
      isArtinian_of_injective (subBimoduleVal t ht) Subtype.val_injective
    haveI : IsNoetherian S' t :=
      isNoetherian_of_injective (subBimoduleVal t ht) Subtype.val_injective
    rcases subsingleton_or_nontrivial t with ht0 | ht0
    · infer_instance
    haveI : Nontrivial S := Module.nontrivial S t
    set L := Module.annihilator S t
    letI : Module (S ⧸ L) t := (Module.isTorsionBySet_annihilator (R := S) (M := t)).module
    haveI : SMulCommClass (S ⧸ L) S' t := ⟨fun q a x => by
      induction q using Quotient.inductionOn' with
      | h s => exact smul_comm s a x⟩
    haveI : IsScalarTower S (S ⧸ L) t := ⟨fun s q x => by
      induction q using Quotient.inductionOn' with
      | h r => exact mul_smul s r x⟩
    haveI : Module.Finite (S ⧸ L) t := Module.Finite.of_restrictScalars_finite S _ _
    have hlt : lK (S ⧸ L) < lK S := by
      obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := S') (M := t)
      let φ : S →ₗ[S] (Fin m → t) := LinearMap.pi fun j => LinearMap.toSpanSingleton S t (g j)
      have hφ : ∀ s, φ s = fun j => s • g j := fun s => rfl
      have hker : LinearMap.ker φ = L := by
        ext s
        rw [LinearMap.mem_ker, hφ, Module.mem_annihilator, funext_iff]
        constructor
        · intro hs x
          have hx : x ∈ (⊤ : Submodule S' t) := trivial
          rw [← hg] at hx
          induction hx using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨j, rfl⟩ := hy
            exact hs j
          | zero => exact smul_zero s
          | add y z _ _ hy hz => rw [smul_add, hy, hz, add_zero]
          | smul a y _ hy => rw [smul_comm, hy, smul_zero]
        · intro hs j
          exact hs (g j)
      have hinj : Injective ((LinearMap.ker φ).liftQ φ le_rfl) :=
        LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
      have htor : ∀ x : t, ∃ c ∈ S⁰, c • x = 0 := fun x => by
        obtain ⟨c, hc, hcx⟩ := x.2
        exact ⟨c, hc, Subtype.ext hcx⟩
      rw [lK_quotient_eq]
      calc kdim S (S ⧸ L) = kdim S (S ⧸ LinearMap.ker φ) := by rw [hker]
        _ ≤ kdim S (Fin m → t) := kdim_le_of_injective _ hinj
        _ ≤ kdim S t := kdim_pi_le m
        _ < lK S := kdim_lt_lK_of_torsion hS htor
    have := IH (S ⧸ L) hlt t
    exact (isArtinian_iff_of_surjective (Ideal.Quotient.mk L) Ideal.Quotient.mk_surjective
      (fun _ _ => rfl)).mp this
  · -- the torsion-free part is semisimple
    letI := quotBimodule t ht
    haveI := quotBimodule_smulCommClass t ht
    haveI : IsArtinian S' (B ⧸ t) :=
      isArtinian_of_surjective _ _ (quotBimoduleMk_surjective t ht)
    haveI : Module.Finite S' (B ⧸ t) :=
      Module.Finite.of_surjective _ (quotBimoduleMk_surjective t ht)
    exact isArtinian_of_torsionFree S' hS
      (fun c hc q hq => torsionFree_quotient_torsionSub hS hc q hq)

/-- Lenagan's theorem, by well-founded induction on `lK S = β`. -/
theorem lenagan_aux (β : WithBot Ordinal.{u}) :
    ∀ (S : Type u) [Ring S] [IsNoetherianRing S], lK S = (β : WithTop _) → LenaganFor S' S := by
  induction β using WellFoundedLT.induction with
  | ind β IH =>
  intro S _ _ hβ
  obtain ⟨N, hN2, k, hNk, hNsp⟩ := exists_nilpotent_semiprime (S := S)
  have IH' : ∀ (S₁ : Type u) [Ring S₁] [IsNoetherianRing S₁], lK S₁ < lK (S ⧸ N) →
      LenaganFor S' S₁ := by
    intro S₁ _ _ h
    have h' : lK S₁ < (β : WithTop _) := hβ ▸ lt_of_lt_of_le h (lK_quotient_le N)
    obtain ⟨β₁, hβ₁⟩ := WithTop.ne_top_iff_exists.mp
      (show lK S₁ ≠ ⊤ from kdim_ne_top (R := S₁) (M := S₁))
    rw [← hβ₁] at h'
    exact IH β₁ (WithTop.coe_lt_coe.mp h') S₁ hβ₁.symm
  have hsemi : LenaganFor S' (S ⧸ N) := lenagan_semiprime hNsp IH'
  -- dévissage along the filtration `Nⁱ B`
  have key : ∀ i : ℕ, ∀ (B : Type u) [AddCommGroup B] [Module S B] [Module S' B]
      [SMulCommClass S S' B] [Module.Finite S B] [IsArtinian S' B] [IsNoetherian S' B],
      N ^ i • (⊤ : Submodule S B) = ⊥ → IsArtinian S B := by
    intro i
    induction i with
    | zero =>
      intro B _ _ _ _ _ _ _ h
      rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul] at h
      haveI : Subsingleton B := not_nontrivial_iff_subsingleton.mp fun hB =>
        (bot_ne_top_iff_nontrivial (R := S)).mpr hB h.symm
      infer_instance
    | succ i ih =>
      intro B _ _ _ _ _ _ _ h
      set p := N ^ i • (⊤ : Submodule S B)
      have hp : ∀ (a : S') (x : B), x ∈ p → a • x ∈ p := by
        intro a x hx
        refine Submodule.smul_induction_on hx (fun n hn y _ => ?_) (fun y z hy hz => ?_)
        · rw [← smul_comm n a y]
          exact Submodule.smul_mem_smul hn trivial
        · rw [smul_add]
          exact Submodule.add_mem _ hy hz
      rw [isArtinian_iff_submodule_quotient p]
      constructor
      · have htor : Module.IsTorsionBySet S p N := by
          intro x n
          have hmem : (n : S) • (x : B) ∈ N ^ (i + 1) • (⊤ : Submodule S B) := by
            rw [Ideal.IsTwoSided.pow_succ, Submodule.mul_smul]
            exact Submodule.smul_mem_smul n.2 x.2
          rw [h] at hmem
          exact Subtype.ext ((Submodule.mem_bot S).mp hmem)
        letI := subBimodule p hp
        haveI := subBimodule_smulCommClass p hp
        haveI : IsArtinian S' p :=
          isArtinian_of_injective (subBimoduleVal p hp) Subtype.val_injective
        haveI : IsNoetherian S' p :=
          isNoetherian_of_injective (subBimoduleVal p hp) Subtype.val_injective
        letI : Module (S ⧸ N) p := htor.module
        haveI : SMulCommClass (S ⧸ N) S' p := ⟨fun q a x => by
          induction q using Quotient.inductionOn' with
          | h s => exact smul_comm s a x⟩
        haveI : IsScalarTower S (S ⧸ N) p := ⟨fun s q x => by
          induction q using Quotient.inductionOn' with
          | h r => exact mul_smul s r x⟩
        haveI : Module.Finite (S ⧸ N) p := Module.Finite.of_restrictScalars_finite S _ _
        exact (isArtinian_iff_of_surjective (Ideal.Quotient.mk N) Ideal.Quotient.mk_surjective
          (fun _ _ => rfl)).mp (hsemi p)
      · letI := quotBimodule p hp
        haveI := quotBimodule_smulCommClass p hp
        haveI : IsArtinian S' (B ⧸ p) :=
          isArtinian_of_surjective _ _ (quotBimoduleMk_surjective p hp)
        haveI : IsNoetherian S' (B ⧸ p) :=
          isNoetherian_of_surjective _ (LinearMap.range_eq_top.mpr (quotBimoduleMk_surjective p hp))
        refine ih (B ⧸ p) ?_
        have hmap : (N ^ i • (⊤ : Submodule S B)).map p.mkQ = N ^ i • (⊤ : Submodule S (B ⧸ p)) := by
          rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
        rw [← hmap, Submodule.mkQ_map_self]
  intro B _ _ _ _ _ _ _
  refine key k B ?_
  rw [hNk, Submodule.bot_smul]

/-- **Lenagan's theorem, bimodule form.** Let `S` be a left noetherian ring, `S'` any ring and
`B` an `S`-`S'`-bimodule (commuting actions), finitely generated over `S` and of finite length
(artinian and noetherian) over `S'`. Then `B` is artinian, hence of finite length, over `S`. -/
theorem lenagan_bimodule {S S' : Type u} [Ring S] [IsNoetherianRing S] [Ring S']
    (B : Type u) [AddCommGroup B] [Module S B] [Module S' B] [SMulCommClass S S' B]
    [Module.Finite S B] [IsArtinian S' B] [IsNoetherian S' B] : IsArtinian S B := by
  obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.mp (show lK S ≠ ⊤ from kdim_ne_top (R := S) (M := S))
  exact lenagan_aux (S' := S') β S hβ.symm B

end Main

/-! ### Ideal forms -/

section IdealForm

variable {R : Type u} [Ring R] (I : Ideal R) [I.IsTwoSided]

lemma op_smul_mem_of_isTwoSided (a : Rᵐᵒᵖ) (x : R) (hx : x ∈ I) : a • x ∈ I :=
  I.mul_mem_right a.unop hx

/-- A two-sided ideal with its right module structure (an `Rᵐᵒᵖ`-module). -/
abbrev idealRightModule : Module Rᵐᵒᵖ I := subBimodule I (op_smul_mem_of_isTwoSided I)

/-- The right module `I` is the left `Rᵐᵒᵖ`-ideal `opIdeal I`. -/
def idealRightModuleEquiv :
    letI := idealRightModule I
    I ≃ₗ[Rᵐᵒᵖ] opIdeal I :=
  letI := idealRightModule I
  { toFun := fun x => ⟨MulOpposite.op (x : R), x.2⟩
    invFun := fun y => ⟨(y : Rᵐᵒᵖ).unop, y.2⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- **Lenagan's theorem** (right to left): in a ring noetherian on both sides, a two-sided
ideal that is artinian as a right module is artinian as a left module. -/
theorem isArtinian_left_of_right [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (h : IsArtinian Rᵐᵒᵖ (opIdeal I)) : IsArtinian R I := by
  letI := idealRightModule I
  haveI := subBimodule_smulCommClass I (op_smul_mem_of_isTwoSided I)
  haveI : IsArtinian Rᵐᵒᵖ I :=
    isArtinian_of_injective (idealRightModuleEquiv I).toLinearMap (idealRightModuleEquiv I).injective
  haveI : IsNoetherian Rᵐᵒᵖ I :=
    isNoetherian_of_injective (idealRightModuleEquiv I).toLinearMap
      (idealRightModuleEquiv I).injective
  exact lenagan_bimodule (S' := Rᵐᵒᵖ) I

/-- **Lenagan's theorem** (left to right): in a ring noetherian on both sides, a two-sided
ideal that is artinian as a left module is artinian as a right module. -/
theorem isArtinian_right_of_left [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (h : IsArtinian R I) : IsArtinian Rᵐᵒᵖ (opIdeal I) := by
  letI := idealRightModule I
  haveI := subBimodule_smulCommClass I (op_smul_mem_of_isTwoSided I)
  haveI : SMulCommClass Rᵐᵒᵖ R I := SMulCommClass.symm R Rᵐᵒᵖ I
  haveI : IsNoetherian Rᵐᵒᵖ I :=
    isNoetherian_of_injective (idealRightModuleEquiv I).toLinearMap
      (idealRightModuleEquiv I).injective
  haveI : IsArtinian Rᵐᵒᵖ I := lenagan_bimodule (S := Rᵐᵒᵖ) (S' := R) I
  exact isArtinian_of_surjective _ (idealRightModuleEquiv I).toLinearMap
    (idealRightModuleEquiv I).surjective

/-- **Lenagan's theorem (1975).** In a ring noetherian on both sides, a two-sided ideal is
artinian as a left module iff it is artinian as a right module. -/
theorem lenagan [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] :
    IsArtinian R I ↔ IsArtinian Rᵐᵒᵖ (opIdeal I) :=
  ⟨isArtinian_right_of_left I, isArtinian_left_of_right I⟩

/-- Finite-length form of Lenagan's theorem. -/
theorem lenagan_isFiniteLength [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] :
    IsFiniteLength R I ↔ IsFiniteLength Rᵐᵒᵖ (opIdeal I) := by
  rw [isFiniteLength_iff_isNoetherian_isArtinian, isFiniteLength_iff_isNoetherian_isArtinian,
    lenagan I]
  exact ⟨fun h => ⟨inferInstance, h.2⟩, fun h => ⟨inferInstance, h.2⟩⟩

omit [I.IsTwoSided] in
lemma opIdeal_top : opIdeal (⊤ : Ideal R) = ⊤ := by
  ext x
  simp [mem_opIdeal]

/-- A ring noetherian on both sides is left artinian iff it is right artinian
(Lenagan with `I = R`). -/
theorem isArtinianRing_iff_op [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] :
    IsArtinianRing R ↔ IsArtinianRing Rᵐᵒᵖ := by
  have h := lenagan (⊤ : Ideal R)
  have e1 : (⊤ : Ideal R) ≃ₗ[R] R := Submodule.topEquiv
  have e2 : opIdeal (⊤ : Ideal R) ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
    (LinearEquiv.ofEq _ _ opIdeal_top).trans Submodule.topEquiv
  constructor
  · intro hR
    haveI : IsArtinian R (⊤ : Ideal R) := inferInstance
    haveI := h.mp this
    exact isArtinian_of_surjective _ e2.toLinearMap e2.surjective
  · intro hR
    haveI : IsArtinian Rᵐᵒᵖ (opIdeal (⊤ : Ideal R)) := inferInstance
    haveI := h.mpr this
    exact isArtinian_of_surjective _ e1.toLinearMap e1.surjective

end IdealForm

end JacobsonConjecture
