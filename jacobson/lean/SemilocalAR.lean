/-
Copyright: see repository README.

# Artin–Rees, module JC and `(◇)` over semilocal rings (left-module mirror)

Paper: Lemma `lem:witness`, Lemma `lem:ARmod`, Theorem `thm:semilocalAR` (a)⇔(b)⇔(c)⇔(d),
Proposition `prop:C` (⇒, core), Corollary `cor:semilocalS`(b) (AR ⇒ JC).

The paper works with right modules; Mathlib's `Ideal R` is a left ideal, so everything here is
the left-module mirror (apply it to `Rᵐᵒᵖ` for the right-handed statements):
* `LeftAR R I` (from `Sandwich.lean`): `∀ K, ∃ n, K ∩ Iⁿ ⊆ I K` (left Artin–Rees).
* `ModuleAR I M`: the same property for all submodules of `M`.
* `LeftModuleJC R`: `⋂ₙ Jⁿ M = 0` for every finitely generated left module `M`.
* `IsLeftWitness R W`: `W` finitely generated, subdirectly irreducible, `Jⁿ W ≠ 0` for all `n`.
* `LeftDiamond R`: every finitely generated essential extension of a simple module is artinian.

Main results.
* `ModuleAR.exists_pow` (`lem:ARmod`(1)), `ModuleAR.of_finite` (`lem:ARmod`(2), for every
  finitely generated module), `iInf_pow_smul_eq_bot_of_leftAR` (last part of `lem:ARmod`),
  `leftModuleJC_of_leftAR`, `jOmega_eq_bot_of_leftAR`.
* `exists_quotient_isSubdirectlyIrreducible`, `IsLeftWitness.soc_le_iInf`,
  `not_leftModuleJC_iff_exists_witness` (`lem:witness`).
* `IsSemilocalRing.exists_inf_le_mul_of_iInf_eq_bot`: for a single left ideal `K`,
  `⋂ₙ Jⁿ (R/JK) = 0 ⇒ K ∩ Jⁿ ⊆ JK` for some `n` (the step (b)⇒(a), which uses that `K/JK` has
  finite length).
* `IsSemilocalRing.leftAR_tfae`: (a) AR ⇔ (b) `⋂ₙ Jⁿ(R/JK) = 0` for all `K` ⇔ (c) module JC ⇔
  (d) `(◇)`, for a semilocal left noetherian ring.
* `IsSemilocalRing.exists_inf_le_mul_of_jOmega_quotient_eq_bot` (`prop:C`, ⇒ core): if
  `R ⧸ J𝔞` satisfies JC then `𝔞 ∩ Jⁿ ⊆ J𝔞` for some `n`.
-/
import Sandwich
import Semilocal
import Essential

universe u

namespace JacobsonConjecture

open Ideal Submodule

section ModuleAR

variable {R : Type*} [Ring R]

/-- The Artin–Rees property of `I` for the submodules of `M`: every `N ≤ M` has some `n` with
`N ∩ Iⁿ M ⊆ I N`. For `M = R` this is `LeftAR R I`. -/
def ModuleAR (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  ∀ N : Submodule R M, ∃ n : ℕ, N ⊓ I ^ n • (⊤ : Submodule R M) ≤ I • N

variable {I : Ideal R} {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M']

lemma pow_smul_top_self (I : Ideal R) [I.IsTwoSided] (n : ℕ) : I ^ n • (⊤ : Submodule R R) = I ^ n :=
  Ideal.mul_top _

theorem moduleAR_self_iff [I.IsTwoSided] : ModuleAR I R ↔ LeftAR R I := by
  unfold ModuleAR LeftAR
  simp only [pow_smul_top_self]
  rfl

/-- **Lemma `lem:ARmod`(1)** (module form): for every `t` there is `n` with
`N ∩ Iⁿ M ⊆ Iᵗ N`. -/
theorem ModuleAR.exists_pow [I.IsTwoSided] (h : ModuleAR I M) (N : Submodule R M) (t : ℕ) :
    ∃ n : ℕ, N ⊓ I ^ n • (⊤ : Submodule R M) ≤ I ^ t • N := by
  induction t with
  | zero =>
    refine ⟨0, fun x hx => ?_⟩
    rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact hx.1
  | succ t ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨n', hn'⟩ := h (I ^ t • N)
    refine ⟨max n n', ?_⟩
    have h1 : I ^ max n n' • (⊤ : Submodule R M) ≤ I ^ n • ⊤ :=
      smul_mono_left (Ideal.pow_le_pow_right (le_max_left _ _))
    have h2 : I ^ max n n' • (⊤ : Submodule R M) ≤ I ^ n' • ⊤ :=
      smul_mono_left (Ideal.pow_le_pow_right (le_max_right _ _))
    rw [Ideal.IsTwoSided.pow_succ, Submodule.mul_smul]
    calc N ⊓ I ^ max n n' • ⊤ ≤ I ^ t • N ⊓ I ^ n' • ⊤ :=
          le_inf ((inf_le_inf_left _ h1).trans hn) (inf_le_right.trans h2)
      _ ≤ I • I ^ t • N := hn'

/-- **Lemma `lem:ARmod`(1)**: right AR gives `K ∩ Iⁿ ⊆ Iᵗ K` for every `t` (left mirror). -/
theorem LeftAR.exists_pow [I.IsTwoSided] (h : LeftAR R I) (K : Ideal R) (t : ℕ) :
    ∃ n : ℕ, K ⊓ I ^ n ≤ I ^ t * K := by
  obtain ⟨n, hn⟩ := (moduleAR_self_iff.2 h).exists_pow K t
  refine ⟨n, ?_⟩
  rw [pow_smul_top_self] at hn
  exact hn

/-- The AR property passes to quotients (images under surjections). -/
theorem ModuleAR.of_surjective (h : ModuleAR I M) (f : M →ₗ[R] M') (hf : Function.Surjective f) :
    ModuleAR I M' := by
  intro N
  obtain ⟨n, hn⟩ := h (N.comap f)
  refine ⟨n, ?_⟩
  have htop : I ^ n • (⊤ : Submodule R M') = (I ^ n • (⊤ : Submodule R M)).map f := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hf]
  rintro x ⟨hxN, hxI⟩
  rw [htop] at hxI
  obtain ⟨y, hy, rfl⟩ := hxI
  have h1 : y ∈ I • N.comap f := hn ⟨hxN, hy⟩
  have h2 : f y ∈ (I • N.comap f).map f := Submodule.mem_map_of_mem h1
  rw [Submodule.map_smul''] at h2
  exact Submodule.smul_mono le_rfl (Submodule.map_comap_le f N) h2

/-- The AR property for `M × R` from the AR property for `M` and for `R` (the induction step of
`lem:ARmod`(2)). -/
theorem ModuleAR.prod [I.IsTwoSided] (hM : ModuleAR I M) (hR : ModuleAR I R) :
    ModuleAR I (M × R) := by
  intro Z
  let Z0 : Submodule R M := Z.comap (LinearMap.inl R M R)
  let Kπ : Submodule R R := Z.map (LinearMap.snd R M R)
  obtain ⟨t0, ht0⟩ := hM Z0
  obtain ⟨n, hn⟩ := hR.exists_pow Kπ (t0 + 1)
  refine ⟨max n (t0 + 1), ?_⟩
  rintro z ⟨hzZ, hzI⟩
  have hz2 : z.2 ∈ Kπ ⊓ I ^ n • (⊤ : Submodule R R) := by
    refine ⟨⟨z, hzZ, rfl⟩, ?_⟩
    have : (LinearMap.snd R M R) z ∈
        (I ^ max n (t0 + 1) • (⊤ : Submodule R (M × R))).map (LinearMap.snd R M R) :=
      Submodule.mem_map_of_mem hzI
    rw [Submodule.map_smul''] at this
    exact Submodule.smul_mono (Ideal.pow_le_pow_right (le_max_left _ _)) le_top this
  have hw : z.2 ∈ I ^ (t0 + 1) • Kπ := hn hz2
  rw [show Kπ = Z.map (LinearMap.snd R M R) from rfl, ← Submodule.map_smul''] at hw
  obtain ⟨w, hwZ, hw2⟩ := hw
  have hw2' : w.2 = z.2 := hw2
  have hzw : z - w = LinearMap.inl R M R (z - w).1 := by
    ext
    · simp
    · simp [hw2']
  have hwZ' : w ∈ Z := Submodule.smul_le_right hwZ
  have hfZ0 : (z - w).1 ∈ Z0 := by
    show LinearMap.inl R M R (z - w).1 ∈ Z
    rw [← hzw]
    exact Z.sub_mem hzZ hwZ'
  have hfI : (z - w).1 ∈ I ^ t0 • (⊤ : Submodule R M) := by
    have h1 : z - w ∈ I ^ (t0 + 1) • (⊤ : Submodule R (M × R)) :=
      sub_mem (smul_mono_left (Ideal.pow_le_pow_right (le_max_right _ _)) hzI)
        (Submodule.smul_mono le_rfl le_top hwZ)
    have h2 := Submodule.mem_map_of_mem (f := LinearMap.fst R M R) h1
    rw [Submodule.map_smul''] at h2
    exact Submodule.smul_mono (Ideal.pow_le_pow_right (Nat.le_succ t0)) le_top h2
  have h3 : (z - w).1 ∈ I • Z0 := ht0 ⟨hfZ0, hfI⟩
  have h4 : LinearMap.inl R M R (z - w).1 ∈ I • Z := by
    have := Submodule.mem_map_of_mem (f := LinearMap.inl R M R) h3
    rw [Submodule.map_smul''] at this
    exact Submodule.smul_mono le_rfl (Submodule.map_comap_le _ _) this
  have h5 : w ∈ I • Z := by
    rw [Ideal.IsTwoSided.pow_succ, Submodule.mul_smul] at hwZ
    exact Submodule.smul_mono le_rfl Submodule.smul_le_right hwZ
  have : z = (z - w) + w := by abel
  rw [this, hzw]
  exact add_mem h4 h5

/-- The AR property for the free modules `Rᵍ`. -/
theorem ModuleAR.pi [I.IsTwoSided] (hR : ModuleAR I R) : ∀ g : ℕ, ModuleAR I (Fin g → R)
  | 0 => fun N => ⟨0, fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem _⟩
  | g + 1 => by
    have hprod := (ModuleAR.pi hR g).prod hR
    let f : ((Fin g → R) × R) →ₗ[R] (Fin (g + 1) → R) :=
      { toFun := fun p => Fin.cons p.2 p.1
        map_add' := by
          intro p q
          ext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        map_smul' := by
          intro r p
          ext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    exact hprod.of_surjective f (fun v => ⟨(Fin.tail v, v 0), Fin.cons_self_tail v⟩)

/-- **Lemma `lem:ARmod`(2)** (left mirror): if `I` has the AR property, then every finitely
generated module `M` has it: every submodule `Z` has `n` with `Z ∩ Iⁿ M ⊆ I Z`. -/
theorem ModuleAR.of_finite [I.IsTwoSided] (hAR : LeftAR R I) [Module.Finite R M] :
    ModuleAR I M := by
  obtain ⟨g, f, hf⟩ := Module.Finite.exists_fin' R M
  exact (ModuleAR.pi (moduleAR_self_iff.2 hAR) g).of_surjective f hf

/-- **Lemma `lem:ARmod`, last statement** (left mirror): if `R` is left noetherian and
`I ⊆ J` has the AR property, then `⋂ₙ Iⁿ M = 0` for every finitely generated `M`. -/
theorem iInf_pow_smul_eq_bot_of_leftAR [IsNoetherianRing R] [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) (hAR : LeftAR R I) (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] : ⨅ n : ℕ, I ^ n • (⊤ : Submodule R M) = ⊥ := by
  have hM : ModuleAR I M := ModuleAR.of_finite hAR
  set N := ⨅ n : ℕ, I ^ n • (⊤ : Submodule R M)
  obtain ⟨n, hn⟩ := hM N
  have hNI : N ≤ I • N :=
    calc N = N ⊓ I ^ n • ⊤ := (inf_eq_left.2 (iInf_le _ n)).symm
      _ ≤ I • N := hn
  by_contra hne
  have hlt := Submodule.FG.jacobson_smul_lt hne (IsNoetherian.noetherian N)
  exact absurd (hNI.trans (smul_mono_left hI)) (not_le_of_gt hlt)

end ModuleAR

section ModuleJC

variable {R : Type u} [Ring R]

/-- **Left module JC**: `⋂ₙ Jⁿ M = 0` for every finitely generated left module `M`
(mirror of the paper's right module JC). -/
def LeftModuleJC (R : Type u) [Ring R] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Finite R M →
    ⨅ n : ℕ, Ring.jacobson R ^ n • (⊤ : Submodule R M) = ⊥

/-- **AR ⇒ module JC** (`lem:ARmod`, `thm:semilocalAR` (a)⇒(c)). -/
theorem leftModuleJC_of_leftAR [IsNoetherianRing R] (h : LeftAR R (Ring.jacobson R)) :
    LeftModuleJC R :=
  fun M _ _ _ => iInf_pow_smul_eq_bot_of_leftAR le_rfl h M

/-- Module JC implies JC (take `M = R`). -/
theorem jOmega_eq_bot_of_leftModuleJC (h : LeftModuleJC R) : jOmega R = ⊥ := by
  have := h R inferInstance
  simpa only [pow_smul_top_self] using this

/-- **AR ⇒ JC** (used in `cor:semilocalS`(b), and the classical "AR ⇒ JC"), left
noetherian. -/
theorem jOmega_eq_bot_of_leftAR [IsNoetherianRing R] (h : LeftAR R (Ring.jacobson R)) :
    jOmega R = ⊥ :=
  jOmega_eq_bot_of_leftModuleJC (leftModuleJC_of_leftAR h)

end ModuleJC

section Witness

variable {R : Type u} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- For `x ≠ 0` in a noetherian module, a submodule `K` maximal with `x ∉ K` gives a
subdirectly irreducible quotient `M ⧸ K` in which every nonzero submodule contains `x̄`. -/
theorem exists_quotient_isSubdirectlyIrreducible [IsNoetherian R M] {x : M} (hx : x ≠ 0) :
    ∃ K : Submodule R M, x ∉ K ∧ IsSubdirectlyIrreducible R (M ⧸ K) ∧
      ∀ L : Submodule R (M ⧸ K), L ≠ ⊥ → K.mkQ x ∈ L := by
  obtain ⟨K, hxK, hmax⟩ := (set_has_maximal_iff_noetherian (R := R) (M := M)).2 inferInstance
    {K : Submodule R M | x ∉ K} ⟨⊥, by simpa [Submodule.mem_bot] using hx⟩
  have key : ∀ L : Submodule R (M ⧸ K), L ≠ ⊥ → K.mkQ x ∈ L := by
    intro L hL
    by_contra hxL
    have hle : K ≤ L.comap K.mkQ := by
      intro y hy
      show K.mkQ y ∈ L
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).2 hy]
      exact zero_mem _
    have heq : L.comap K.mkQ = K := by
      by_contra hne
      exact hmax _ hxL (lt_of_le_of_ne hle (Ne.symm hne))
    apply hL
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective K z
    have hy : y ∈ L.comap K.mkQ := hz
    rw [heq] at hy
    rw [Submodule.mem_bot]
    exact (Submodule.Quotient.mk_eq_zero K).2 hy
  refine ⟨K, hxK, ?_, key⟩
  rw [isSubdirectlyIrreducible_iff_exists_le]
  refine ⟨Submodule.span R {K.mkQ x}, ?_, fun L hL =>
    (Submodule.span_singleton_le_iff_mem _ _).2 (key L hL)⟩
  rw [Ne, Submodule.span_singleton_eq_bot, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact hxK

variable (R) in
/-- A **witness** (to the failure of left module JC): a finitely generated subdirectly
irreducible module `W` with `Jⁿ W ≠ 0` for all `n`. -/
def IsLeftWitness (W : Type*) [AddCommGroup W] [Module R W] : Prop :=
  Module.Finite R W ∧ IsSubdirectlyIrreducible R W ∧
    ∀ n : ℕ, Ring.jacobson R ^ n • (⊤ : Submodule R W) ≠ ⊥

/-- **Lemma `lem:witness`, second part**: the socle of a witness lies in `⋂ₙ Jⁿ W`. -/
theorem IsLeftWitness.soc_le_iInf {W : Type*} [AddCommGroup W] [Module R W]
    (h : IsLeftWitness R W) :
    soc R W ≤ ⨅ n : ℕ, Ring.jacobson R ^ n • (⊤ : Submodule R W) := by
  have := h.2.1.isSimpleModule_soc
  exact le_iInf fun n => h.2.1.isEssential_soc.le_of_isSimpleModule (h.2.2 n)

/-- A witness violates module JC. -/
theorem IsLeftWitness.iInf_ne_bot {W : Type*} [AddCommGroup W] [Module R W]
    (h : IsLeftWitness R W) : ⨅ n : ℕ, Ring.jacobson R ^ n • (⊤ : Submodule R W) ≠ ⊥ := by
  intro h0
  have := h.2.1.isSimpleModule_soc
  have hne : soc R W ≠ ⊥ := (isSimpleModule_iff_isAtom.mp inferInstance).1
  exact hne (eq_bot_iff.2 (h0 ▸ h.soc_le_iInf))

/-- `Jⁿ (M ⧸ K)` is the image of `Jⁿ M`. -/
lemma map_mkQ_pow_smul_top (K : Submodule R M) (I : Ideal R) :
    (I • (⊤ : Submodule R M)).map K.mkQ = I • (⊤ : Submodule R (M ⧸ K)) := by
  rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]

/-- **Lemma `lem:witness`** (left mirror): a left noetherian ring fails left module JC iff a
witness exists. -/
theorem not_leftModuleJC_iff_exists_witness [IsNoetherianRing R] :
    ¬ LeftModuleJC R ↔
      ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module R W), IsLeftWitness R W := by
  constructor
  · intro h
    simp only [LeftModuleJC, not_forall] at h
    obtain ⟨M, _, _, hfin, hM⟩ := h
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
    obtain ⟨K, hxK, hsi, -⟩ := exists_quotient_isSubdirectlyIrreducible (R := R) hx0
    refine ⟨M ⧸ K, inferInstance, inferInstance, inferInstance, hsi, fun n hn => ?_⟩
    have h1 : K.mkQ x ∈ Ring.jacobson R ^ n • (⊤ : Submodule R (M ⧸ K)) := by
      rw [← map_mkQ_pow_smul_top]
      exact Submodule.mem_map_of_mem ((Submodule.mem_iInf _).1 hx n)
    rw [hn, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
    exact hxK h1
  · rintro ⟨W, _, _, hW⟩ hJC
    exact hW.iInf_ne_bot (hJC W hW.1)

/-- **Left `(◇)`**: every finitely generated essential extension of a simple left module (i.e.
f.g. subdirectly irreducible module) is artinian. -/
def LeftDiamond (R : Type u) [Ring R] : Prop :=
  ∀ (W : Type u) [AddCommGroup W] [Module R W], Module.Finite R W →
    IsSubdirectlyIrreducible R W → IsArtinian R W

/-- `thm:semilocalAR` (c)⇒(d). -/
theorem IsSemilocalRing.leftDiamond_of_leftModuleJC [IsSemilocalRing R] [IsNoetherianRing R]
    (h : LeftModuleJC R) : LeftDiamond R := by
  intro W _ _ hfin hsi
  by_cases hn : ∃ n : ℕ, Ring.jacobson R ^ n • (⊤ : Submodule R W) = ⊥
  · obtain ⟨n, hn⟩ := hn
    exact IsSemilocalRing.isArtinian_of_jacobson_pow_le n W (jacobson_pow_le_annihilator_iff.2 hn)
  · push Not at hn
    exact absurd (h W hfin) (IsLeftWitness.iInf_ne_bot ⟨hfin, hsi, hn⟩)

/-- `thm:semilocalAR` (d)⇒(c) (any left noetherian ring). -/
theorem leftModuleJC_of_leftDiamond [IsNoetherianRing R] (h : LeftDiamond R) :
    LeftModuleJC R := by
  by_contra hJC
  obtain ⟨W, _, _, hW⟩ := not_leftModuleJC_iff_exists_witness.1 hJC
  have := hW.1
  have : IsArtinian R W := h W hW.1 hW.2.1
  obtain ⟨n, hn⟩ := exists_jacobson_pow_le_annihilator (R := R) (M := W)
  exact hW.2.2 n (jacobson_pow_le_annihilator_iff.1 hn)

end Witness

section Semilocal

variable {R : Type u} [Ring R]

/-- **`thm:semilocalAR` (b)⇒(a) for one left ideal.** Over a semilocal left noetherian ring, if
`⋂ₙ Jⁿ (R ⧸ JK) = 0` then `K ∩ Jⁿ ⊆ JK` for some `n`: the chain `(K ∩ Jⁿ + JK)/JK` lives in
`K/JK`, which has finite length. (Semilocally one bad left ideal is one bad cyclic module.) -/
theorem IsSemilocalRing.exists_inf_le_mul_of_iInf_eq_bot [IsSemilocalRing R] [IsNoetherianRing R]
    (K : Ideal R)
    (h : ⨅ n : ℕ, Ring.jacobson R ^ n •
      (⊤ : Submodule R (R ⧸ (Ring.jacobson R * K))) = ⊥) :
    ∃ n : ℕ, K ⊓ Ring.jacobson R ^ n ≤ Ring.jacobson R * K := by
  let π := (Ring.jacobson R * K).mkQ
  let N : Submodule R (R ⧸ (Ring.jacobson R * K)) := Submodule.map π K
  have hNann : (Ring.jacobson R) ≤ Module.annihilator R N := by
    intro j hj
    rw [Module.mem_annihilator]
    rintro ⟨y, hy⟩
    obtain ⟨k, hk, rfl⟩ := Submodule.mem_map.1 hy
    apply Subtype.ext
    show j • π k = 0
    rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_mul hj hk
  have : IsArtinian R N := IsSemilocalRing.isArtinian_of_jacobson_le hNann
  let C : ℕ → Submodule R (R ⧸ (Ring.jacobson R * K)) := fun n => Submodule.map π (K ⊓ (Ring.jacobson R) ^ n)
  have hCN : ∀ n, C n ≤ N := fun n => Submodule.map_mono inf_le_left
  have hCmono : ∀ m n, m ≤ n → C n ≤ C m := fun m n hmn =>
    Submodule.map_mono (inf_le_inf_left _ (Ideal.pow_le_pow_right hmn))
  let f : ℕ →o (Submodule R N)ᵒᵈ :=
    ⟨fun n => OrderDual.toDual ((C n).comap N.subtype), fun m n hmn =>
      OrderDual.toDual_le_toDual.mpr (Submodule.comap_mono (hCmono m n hmn))⟩
  obtain ⟨n0, hn0⟩ := monotone_stabilizes_iff_artinian.mpr inferInstance f
  have hmap : ∀ n, ((C n).comap N.subtype).map N.subtype = C n := fun n => by
    rw [Submodule.map_comap_subtype, inf_eq_right.2 (hCN n)]
  have hC0 : C n0 = ⊥ := by
    rw [eq_bot_iff, ← h]
    refine le_iInf fun n => ?_
    have heq : C n0 = C (max n0 n) := by
      have h1 : (C n0).comap N.subtype = (C (max n0 n)).comap N.subtype :=
        congrArg OrderDual.ofDual (hn0 (max n0 n) (le_max_left _ _))
      rw [← hmap n0, h1, hmap]
    rw [heq]
    calc C (max n0 n) ≤ Submodule.map π ((Ring.jacobson R) ^ n) :=
          Submodule.map_mono (inf_le_right.trans (Ideal.pow_le_pow_right (le_max_right _ _)))
      _ = (Ring.jacobson R) ^ n • ⊤ := by
          rw [← map_mkQ_pow_smul_top, pow_smul_top_self]
  refine ⟨n0, fun x hx => ?_⟩
  have : π x ∈ C n0 := Submodule.mem_map_of_mem hx
  rw [hC0, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  exact this

/-- **`thm:semilocalAR` (b)⇒(a).** -/
theorem IsSemilocalRing.leftAR_of_iInf_eq_bot [IsSemilocalRing R] [IsNoetherianRing R]
    (h : ∀ K : Ideal R, ⨅ n : ℕ, Ring.jacobson R ^ n •
      (⊤ : Submodule R (R ⧸ (Ring.jacobson R * K))) = ⊥) :
    LeftAR R (Ring.jacobson R) :=
  fun K => IsSemilocalRing.exists_inf_le_mul_of_iInf_eq_bot K (h K)

/-- **Theorem `thm:semilocalAR`, (a)⇔(b)⇔(c)⇔(d)** (left-module mirror). For a semilocal left
noetherian ring the following are equivalent: (a) `J` has the AR property; (b)
`⋂ₙ Jⁿ (R ⧸ JK) = 0` for every left ideal `K`; (c) left module JC; (d) left `(◇)`. -/
theorem IsSemilocalRing.leftAR_tfae [IsSemilocalRing R] [IsNoetherianRing R] :
    List.TFAE [LeftAR R (Ring.jacobson R),
      ∀ K : Ideal R, ⨅ n : ℕ, Ring.jacobson R ^ n •
        (⊤ : Submodule R (R ⧸ (Ring.jacobson R * K))) = ⊥,
      LeftModuleJC R,
      LeftDiamond R] := by
  tfae_have 1 → 3 := leftModuleJC_of_leftAR
  tfae_have 3 → 2 := fun h K => h _ inferInstance
  tfae_have 2 → 1 := IsSemilocalRing.leftAR_of_iInf_eq_bot
  tfae_have 3 → 4 := IsSemilocalRing.leftDiamond_of_leftModuleJC
  tfae_have 4 → 3 := leftModuleJC_of_leftDiamond
  tfae_finish

/-- **Proposition `prop:C`, (⇒), core** (left mirror). Let `R` be semilocal and left noetherian
and `𝔞` a two-sided ideal. If the factor ring `R ⧸ J𝔞` satisfies JC, then `𝔞 ∩ Jⁿ ⊆ J𝔞` for
some `n`. (Applied to a class closed under factor rings this is the (⇒) direction.) -/
theorem IsSemilocalRing.exists_inf_le_mul_of_jOmega_quotient_eq_bot [IsSemilocalRing R]
    [IsNoetherianRing R] (𝔞 : Ideal R) [𝔞.IsTwoSided]
    (h : jOmega (R ⧸ (Ring.jacobson R * 𝔞)) = ⊥) :
    ∃ n : ℕ, 𝔞 ⊓ Ring.jacobson R ^ n ≤ Ring.jacobson R * 𝔞 := by
  apply IsSemilocalRing.exists_inf_le_mul_of_iInf_eq_bot
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hr : Ideal.Quotient.mk (Ring.jacobson R * 𝔞) r ∈ jOmega (R ⧸ (Ring.jacobson R * 𝔞)) := by
    rw [Submodule.mem_iInf]
    intro n
    have h1 := (Submodule.mem_iInf _).1 hx n
    rw [← map_mkQ_pow_smul_top, pow_smul_top_self] at h1
    obtain ⟨s, hs, hsr⟩ := h1
    have h2 := jacobson_pow_le_comap (Ideal.Quotient.mk (Ring.jacobson R * 𝔞)) n hs
    rw [Ideal.mem_comap] at h2
    have h3 : Ideal.Quotient.mk (Ring.jacobson R * 𝔞) s = Ideal.Quotient.mk _ r := hsr
    rwa [h3] at h2
  rw [h, Submodule.mem_bot] at hr
  exact hr

end Semilocal

end JacobsonConjecture
