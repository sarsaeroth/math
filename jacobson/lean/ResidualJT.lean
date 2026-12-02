/-
Copyright: see repository README.

# Residual transfer, (JT_k) and the embedding of s.i. cyclic modules (paper §`sec:bimod`)

Left-module mirrors of:
* `jOmega_eq_bot_of_residual` (**Theorem `thm:residual`**): a family of submodules `K_j` of the
  module `Jᵏ` with `⋂ K_j = 0` and `⋂ₙ Jⁿ (Jᵏ/K_j) = 0` for all `j` forces `J_ω = 0`.
* `JT R k` (condition (JT_k)): every subdirectly irreducible quotient `W` of the module `Jᵏ` has
  `Jⁿ W = 0` for some `n`; `jOmega_eq_bot_of_JT_si` (**Theorem `thm:finanncrit`**, first
  statement): (JT_k) ⇒ JC, for left noetherian `R`.
* `exists_embedding_isSubdirectlyIrreducible_quotient` (**Lemma `lem:embedsi`**): if `Jᵏ` contains
  `c` with `l.ann(c) = 0`, every s.i. cyclic module embeds in an s.i. quotient of `Jᵏ`.
* `JT_iff_leftModuleJC` (**Theorem `thm:primeJT`(a)**): under the same hypothesis,
  (JT_k) ⇔ module JC.
* `iInf_pow_smul_eq_bot_of_layers` (**Proposition `prop:layers`**, first statement).
-/
import SemilocalAR

universe u

namespace JacobsonConjecture

open Ideal

section Residual

variable {R : Type u} [Ring R]

/-- An element of `J^{n+k}` lies in `Jⁿ · Jᵏ`, as an element of the module `Jᵏ`. -/
lemma mem_pow_smul_top_of_mem_pow_add (k n : ℕ) {x : R}
    (hx : x ∈ Ring.jacobson R ^ (n + k)) (hxk : x ∈ Ring.jacobson R ^ k) :
    (⟨x, hxk⟩ : ↥(Ring.jacobson R ^ k)) ∈
      Ring.jacobson R ^ n • (⊤ : Submodule R ↥(Ring.jacobson R ^ k)) := by
  rw [Ideal.IsTwoSided.pow_add, ← map_subtype_smul_top] at hx
  obtain ⟨m', hm', hm'eq⟩ := hx
  have : m' = ⟨x, hxk⟩ := Subtype.ext hm'eq
  rwa [← this]

/-- **Theorem `thm:residual`** (left mirror). Let `k : ℕ` and `{K_i}` a family of submodules of
the left module `Jᵏ` with `⋂ K_i = 0`. If `⋂ₙ Jⁿ (Jᵏ ⧸ K_i) = 0` for every `i`, then
`J_ω = 0`. -/
theorem jOmega_eq_bot_of_residual (k : ℕ) {ι : Type*}
    (K : ι → Submodule R ↥(Ring.jacobson R ^ k)) (hK : ⨅ i, K i = ⊥)
    (h : ∀ i, ⨅ n : ℕ, Ring.jacobson R ^ n •
      (⊤ : Submodule R (↥(Ring.jacobson R ^ k) ⧸ K i)) = ⊥) :
    jOmega R = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_iInf] at hx
  have hxk : x ∈ Ring.jacobson R ^ k := hx k
  have hy : (⟨x, hxk⟩ : ↥(Ring.jacobson R ^ k)) ∈ ⨅ i, K i := by
    rw [Submodule.mem_iInf]
    intro i
    have hmem : (K i).mkQ ⟨x, hxk⟩ ∈ ⨅ n : ℕ, Ring.jacobson R ^ n •
        (⊤ : Submodule R (↥(Ring.jacobson R ^ k) ⧸ K i)) := by
      rw [Submodule.mem_iInf]
      intro n
      rw [← map_mkQ_pow_smul_top]
      exact Submodule.mem_map_of_mem (mem_pow_smul_top_of_mem_pow_add k n (hx (n + k)) hxk)
    rw [h i, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
    exact hmem
  rw [hK, Submodule.mem_bot] at hy
  rw [Submodule.mem_bot]
  exact congrArg Subtype.val hy

variable (R) in
/-- **Condition (JT_k)** (left mirror): every subdirectly irreducible quotient `W` of the left
module `Jᵏ` satisfies `Jⁿ W = 0` for some `n`. -/
def JT (k : ℕ) : Prop :=
  ∀ K : Submodule R ↥(Ring.jacobson R ^ k),
    IsSubdirectlyIrreducible R (↥(Ring.jacobson R ^ k) ⧸ K) →
      ∃ n : ℕ, Ring.jacobson R ^ n • (⊤ : Submodule R (↥(Ring.jacobson R ^ k) ⧸ K)) = ⊥

/-- **Theorem `thm:finanncrit`, first statement** (left mirror, s.i.-quotient form): if `R` is
left noetherian and (JT_k) holds for some `k`, then `J_ω = 0`. -/
theorem jOmega_eq_bot_of_JT_si [IsNoetherianRing R] (k : ℕ) (h : JT R k) : jOmega R = ⊥ := by
  let ι := {K : Submodule R ↥(Ring.jacobson R ^ k) //
    IsSubdirectlyIrreducible R (↥(Ring.jacobson R ^ k) ⧸ K)}
  apply jOmega_eq_bot_of_residual k (fun K : ι => K.1)
  · rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    by_contra hy0
    obtain ⟨K, hyK, hsi, -⟩ := exists_quotient_isSubdirectlyIrreducible (R := R) hy0
    exact hyK ((Submodule.mem_iInf _).1 hy ⟨K, hsi⟩)
  · intro K
    obtain ⟨n, hn⟩ := h K.1 K.2
    rw [eq_bot_iff, ← hn]
    exact iInf_le _ n

/-- **Proposition `prop:layers`**, first statement: for `N ≤ M`, if `⋂ₙ Iⁿ (M/N) = 0`,
`⋂ₙ Iⁿ N = 0` and the filtrations `N ∩ Iⁿ M` and `Iᵐ N` are cofinal, then `⋂ₙ Iⁿ M = 0`. -/
theorem iInf_pow_smul_eq_bot_of_layers {M : Type*} [AddCommGroup M] [Module R M]
    (I : Ideal R) (N : Submodule R M)
    (h1 : ⨅ n : ℕ, I ^ n • (⊤ : Submodule R (M ⧸ N)) = ⊥) (h2 : ⨅ n : ℕ, I ^ n • N = ⊥)
    (h3 : ∀ m : ℕ, ∃ n : ℕ, N ⊓ I ^ n • (⊤ : Submodule R M) ≤ I ^ m • N) :
    ⨅ n : ℕ, I ^ n • (⊤ : Submodule R M) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_iInf] at hx
  have hxN : x ∈ N := by
    have : N.mkQ x ∈ ⨅ n : ℕ, I ^ n • (⊤ : Submodule R (M ⧸ N)) := by
      rw [Submodule.mem_iInf]
      intro n
      rw [← map_mkQ_pow_smul_top]
      exact Submodule.mem_map_of_mem (hx n)
    rw [h1, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    exact this
  rw [← h2, Submodule.mem_iInf]
  intro m
  obtain ⟨n, hn⟩ := h3 m
  exact hn ⟨hxN, hx n⟩

end Residual

section Embed

variable {R : Type u} [Ring R]

/-- **Lemma `lem:embedsi`** (left mirror). Let `R` be left noetherian and suppose `Jᵏ` contains
an element `c` with `l.ann(c) = 0`. Then every subdirectly irreducible cyclic module `C`
(generated by `y`) embeds in a subdirectly irreducible quotient `Jᵏ ⧸ K` of the left module
`Jᵏ`. -/
theorem exists_embedding_isSubdirectlyIrreducible_quotient [IsNoetherianRing R] (k : ℕ) {c : R}
    (hc : c ∈ Ring.jacobson R ^ k) (hreg : ∀ z : R, z * c = 0 → z = 0)
    (C : Type*) [AddCommGroup C] [Module R C] (y : C) (hy : ∀ z : C, ∃ r : R, r • y = z)
    (hC : IsSubdirectlyIrreducible R C) :
    ∃ K : Submodule R ↥(Ring.jacobson R ^ k),
      IsSubdirectlyIrreducible R (↥(Ring.jacobson R ^ k) ⧸ K) ∧
      ∃ f : C →ₗ[R] ↥(Ring.jacobson R ^ k) ⧸ K, Function.Injective f := by
  let φ : R →ₗ[R] ↥(Ring.jacobson R ^ k) := LinearMap.toSpanSingleton R _ ⟨c, hc⟩
  have hφinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    apply hreg
    have := congrArg Subtype.val hr
    simpa [φ] using this
  let ψ : R →ₗ[R] C := LinearMap.toSpanSingleton R C y
  have hψ : Function.Surjective ψ := fun z => hy z
  let L : Submodule R R := LinearMap.ker ψ
  obtain ⟨K, hK, hmax⟩ :=
    (set_has_maximal_iff_noetherian (R := R) (M := ↥(Ring.jacobson R ^ k))).2 inferInstance
      {K | K ⊓ LinearMap.range φ = Submodule.map φ L}
      ⟨Submodule.map φ L, inf_eq_left.2 LinearMap.map_le_range⟩
  have hK' : K ⊓ LinearMap.range φ = Submodule.map φ L := hK
  have hLK : Submodule.map φ L ≤ K := hK' ▸ inf_le_left
  let g : (R ⧸ L) →ₗ[R] (↥(Ring.jacobson R ^ k) ⧸ K) :=
    L.liftQ (K.mkQ ∘ₗ φ) (by
      intro r hr
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hLK (Submodule.mem_map_of_mem hr))
  let e : (R ⧸ L) ≃ₗ[R] C := ψ.quotKerEquivOfSurjective hψ
  let f : C →ₗ[R] ↥(Ring.jacobson R ^ k) ⧸ K := g ∘ₗ (e.symm : C →ₗ[R] R ⧸ L)
  have hfe : ∀ r : R, f (ψ r) = K.mkQ (φ r) := by
    intro r
    have he : e.symm (ψ r) = L.mkQ r := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    show g (e.symm (ψ r)) = K.mkQ (φ r)
    rw [he]
    rfl
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨r, rfl⟩ := hψ z
    rw [hfe, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
    have hmem : φ r ∈ K ⊓ LinearMap.range φ := ⟨hz, r, rfl⟩
    rw [hK'] at hmem
    obtain ⟨l, hl, hlr⟩ := hmem
    rw [← hφinj hlr]
    exact LinearMap.mem_ker.1 hl
  have hess : ∀ X : Submodule R (↥(Ring.jacobson R ^ k) ⧸ K), X ≠ ⊥ → X.comap f ≠ ⊥ := by
    intro X hX hcomap
    apply hX
    let X' := X.comap K.mkQ
    have hKX' : K ≤ X' := fun w hw => by
      show K.mkQ w ∈ X
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).2 hw]
      exact zero_mem _
    have hX'S : X' ⊓ LinearMap.range φ = Submodule.map φ L := by
      apply le_antisymm
      · rintro w ⟨hwX, r, rfl⟩
        have h1 : ψ r ∈ X.comap f := by
          show f (ψ r) ∈ X
          rw [hfe]
          exact hwX
        rw [hcomap, Submodule.mem_bot] at h1
        exact ⟨r, LinearMap.mem_ker.2 h1, rfl⟩
      · rw [← hK']
        exact inf_le_inf_right _ hKX'
    have hX'eq : X' = K := by
      by_contra hne
      exact hmax X' hX'S (lt_of_le_of_ne hKX' (Ne.symm hne))
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective K z
    have hw : w ∈ X' := hz
    rw [hX'eq] at hw
    rw [Submodule.mem_bot]
    exact (Submodule.Quotient.mk_eq_zero K).2 hw
  obtain ⟨T0, hT0, hT0min⟩ := isSubdirectlyIrreducible_iff_exists_le.1 hC
  refine ⟨K, ?_, f, hfinj⟩
  rw [isSubdirectlyIrreducible_iff_exists_le]
  refine ⟨T0.map f, ?_, fun X hX => ?_⟩
  · intro h
    apply hT0
    rw [eq_bot_iff]
    intro z hz
    have hfz : f z ∈ T0.map f := Submodule.mem_map_of_mem hz
    rw [h, Submodule.mem_bot, ← map_zero f] at hfz
    rw [Submodule.mem_bot]
    exact hfinj hfz
  · rw [Submodule.map_le_iff_le_comap]
    exact hT0min _ (hess X hX)

/-- A nonzero submodule of a subdirectly irreducible module is subdirectly irreducible. -/
theorem IsSubdirectlyIrreducible.submodule {M : Type*} [AddCommGroup M] [Module R M]
    (hM : IsSubdirectlyIrreducible R M) (Y : Submodule R M) (hY : Y ≠ ⊥) :
    IsSubdirectlyIrreducible R Y := by
  obtain ⟨S, hS0, hSmin⟩ := isSubdirectlyIrreducible_iff_exists_le.1 hM
  have hSY : S ≤ Y := hSmin Y hY
  rw [isSubdirectlyIrreducible_iff_exists_le]
  refine ⟨S.comap Y.subtype, ?_, fun T hT => ?_⟩
  · intro h
    apply hS0
    rw [eq_bot_iff]
    intro z hz
    have hz' : (⟨z, hSY hz⟩ : Y) ∈ S.comap Y.subtype := hz
    rw [h, Submodule.mem_bot] at hz'
    rw [Submodule.mem_bot]
    exact congrArg Subtype.val hz'
  · have hT' : T.map Y.subtype ≠ ⊥ := by
      intro h
      apply hT
      rw [eq_bot_iff]
      intro z hz
      have := Submodule.mem_map_of_mem (f := Y.subtype) hz
      rw [h, Submodule.mem_bot] at this
      rw [Submodule.mem_bot]
      exact Subtype.ext this
    intro z hz
    obtain ⟨w, hw, hwz⟩ := hSmin _ hT' hz
    have : w = z := Subtype.ext hwz
    rwa [← this]

/-- **Theorem `thm:primeJT`(a)** (left mirror). Let `R` be left noetherian and suppose `Jᵏ`
contains an element `c` with `l.ann(c) = 0`. Then (JT_k) holds iff `R` satisfies left
module JC. -/
theorem JT_iff_leftModuleJC [IsNoetherianRing R] (k : ℕ) {c : R}
    (hc : c ∈ Ring.jacobson R ^ k) (hreg : ∀ z : R, z * c = 0 → z = 0) :
    JT R k ↔ LeftModuleJC R := by
  constructor
  · intro hJT
    by_contra hJC
    obtain ⟨W, _, _, hW⟩ := not_leftModuleJC_iff_exists_witness.1 hJC
    have hfin := hW.1
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := W)
    have hkill : ∀ y : W, ∃ n : ℕ, ∀ j ∈ Ring.jacobson R ^ n, j • y = 0 := by
      intro y
      by_cases hy0 : y = 0
      · exact ⟨0, fun j _ => by rw [hy0, smul_zero]⟩
      let Y := Submodule.span R {y}
      have hYsi : IsSubdirectlyIrreducible R Y :=
        hW.2.1.submodule Y (by rwa [Ne, Submodule.span_singleton_eq_bot])
      obtain ⟨K, hKsi, f, hf⟩ := exists_embedding_isSubdirectlyIrreducible_quotient k hc hreg Y
        ⟨y, Submodule.mem_span_singleton_self y⟩ (by
          rintro ⟨z, hz⟩
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
          exact ⟨r, rfl⟩) hYsi
      obtain ⟨n, hn⟩ := hJT K hKsi
      refine ⟨n, fun j hj => ?_⟩
      have h1 : f (j • ⟨y, Submodule.mem_span_singleton_self y⟩) ∈
          Ring.jacobson R ^ n • (⊤ : Submodule R (↥(Ring.jacobson R ^ k) ⧸ K)) := by
        rw [LinearMap.map_smul]
        exact Submodule.smul_mem_smul hj trivial
      rw [hn, Submodule.mem_bot, ← map_zero f] at h1
      have := congrArg Subtype.val (hf h1)
      simpa using this
    choose n hn using hkill
    let N := s.sup n
    have key : ∀ w ∈ Submodule.span R (s : Set W), ∀ j ∈ Ring.jacobson R ^ N, j • w = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem y hy => exact fun j hj => hn y j (Ideal.pow_le_pow_right (Finset.le_sup hy) hj)
      | zero => exact fun j _ => smul_zero j
      | add a b _ _ ha hb => exact fun j hj => by rw [smul_add, ha j hj, hb j hj, add_zero]
      | smul r a _ ha =>
        exact fun j hj => by
          rw [smul_smul]
          exact ha _ ((Ring.jacobson R ^ N).mul_mem_right r hj)
    apply hW.2.2 N
    rw [eq_bot_iff, Submodule.smul_le]
    intro j hj w _
    rw [Submodule.mem_bot]
    exact key w (hs ▸ Submodule.mem_top) j hj
  · intro hJC K hKsi
    by_contra hne
    push Not at hne
    have : Module.Finite R ↥(Ring.jacobson R ^ k) := Module.IsNoetherian.finite R _
    exact IsLeftWitness.iInf_ne_bot ⟨inferInstance, hKsi, hne⟩ (hJC _ inferInstance)

end Embed

end JacobsonConjecture
