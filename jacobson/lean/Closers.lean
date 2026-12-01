/-
Copyright: see repository README.

# Closers: short combinations of existing results

* `IsSemilocalRing.lann_jacobson_eq_zero_of_rann` (**`prop:faithJ`(a)**): semilocal, noetherian on
  both sides, `r.ann(J) = 0` ⇒ `l.ann(J) = 0` (Lenagan, `isArtinian_left_of_right`).
  `IsSemilocalRing.isEssential_opIdeal_of_jacobson_le` (**`prop:faithJ`(b)**, right half) and
  `IsSemilocalRing.faithJ` (both parts).
* `IsSemilocalRing.mul_jacobson_pow_ne_of_rann`, `IsSemilocalRing.thmA` (**`thm:thmA`** with the
  paper's hypotheses: both `Jᵏ𝔪 ≠ Jᵏ` and `𝔪Jᵏ ≠ Jᵏ` from `r.ann(J) = 0` alone).
* `IsPrimeRing.rann_jacobson_eq_zero`, `IsPrimeRing.lann_jacobson_eq_zero`, `IsPrimeRing.thmA`
  (remark after `thm:thmA`: prime, semilocal, noetherian, not artinian ⇒ zero socle on both
  sides, so `thm:thmA` applies). `IsPrimeRing.soc_eq_bot_of_not_isArtinianRing` (Ginn–Moss form).
* `FA_iff_isArtinianRing_quotient_annihilator` (**`thm:primeJT`(b)**),
  `isArtinianRing_quotient_annihilator_of_FA` (**`thm:primeJT`(c)**).
* `IsPrimeRing.exists_mem_jacobson_pow_regular`, `IsPrimeRing.JT_iff_leftModuleJC`,
  `IsPrimeRing.FA_iff_isArtinianRing_quotient_annihilator`,
  `IsPrimeRing.isArtinianRing_quotient_annihilator_of_FA` (**`cor:primeJT`**).
* `semilocalS_b`, `semilocalS_b_of_gabrielH`, `semilocalS_c` (**`cor:semilocalS`(b),(c)**, right
  form as in the paper), `semilocalS_b_left` (left mirror), each conditional on Cauchon's theorem
  (right FBN ⇒ Gabriel's condition (H)), which is taken as a hypothesis.
* `propC_class` (**`prop:C`**, class form, left mirror).
-/
import FBN
import ZeroSocle
import Goldie
import Heart
import KdimTools
import Lenagan

namespace JacobsonConjecture

open Ideal

open scoped nonZeroDivisors

universe u

/-! ### `prop:faithJ` and `thm:thmA` with the paper's hypotheses -/

section FaithJ

variable {R : Type u} [Ring R]

/-- **Proposition `prop:faithJ`(a).** Let `R` be semilocal and noetherian on both sides with
`r.ann(J) = {x | J x = 0} = 0`. Then `l.ann(J) = {x | x J = 0} = 0`. The two-sided ideal
`L = l.ann(J)` has finite length as a right module (it is killed by `J`), hence is artinian as a
left ideal by Lenagan's theorem; a power `Jⁿ` kills it, and `r.ann(Jⁿ) = 0`. -/
theorem IsSemilocalRing.lann_jacobson_eq_zero_of_rann [IsSemilocalRing R] [IsNoetherianRing R]
    [IsNoetherianRing Rᵐᵒᵖ]
    (hrann : ∀ x : R, (∀ j ∈ Ring.jacobson R, j * x = 0) → x = 0) :
    ∀ x : R, (∀ j ∈ Ring.jacobson R, x * j = 0) → x = 0 := by
  have := IsSemilocalRing.op (R := R)
  set L := lann (Ring.jacobson R) with hLdef
  have hJ : Ring.jacobson Rᵐᵒᵖ ≤ Module.annihilator Rᵐᵒᵖ (opIdeal L) := by
    intro y hy
    rw [Module.mem_annihilator]
    rintro ⟨x, hx⟩
    apply Subtype.ext
    show y * x = 0
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_mul, MulOpposite.unop_zero]
    exact (mem_opIdeal.1 hx) _ (unop_mem_jacobson hy)
  have hR : IsArtinian Rᵐᵒᵖ (opIdeal L) := IsSemilocalRing.isArtinian_of_jacobson_le hJ
  have : IsArtinian R L := isArtinian_left_of_right L hR
  obtain ⟨n, hn⟩ := exists_jacobson_pow_le_annihilator (R := R) (M := L)
  intro x hx
  have hxL : x ∈ L := hx
  apply rann_jacobson_pow_eq_zero hrann n
  intro j hj
  have := Module.mem_annihilator.1 (hn hj) ⟨x, hxL⟩
  exact congrArg Subtype.val this

/-- **Proposition `prop:faithJ`(b), right half.** Under the hypotheses of `prop:faithJ`, every
two-sided ideal `I ⊇ J` is essential as a right ideal. -/
theorem IsSemilocalRing.isEssential_opIdeal_of_jacobson_le [IsSemilocalRing R]
    [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hrann : ∀ x : R, (∀ j ∈ Ring.jacobson R, j * x = 0) → x = 0)
    (I : Ideal R) [I.IsTwoSided] (hI : Ring.jacobson R ≤ I) :
    IsEssential (opIdeal I : Submodule Rᵐᵒᵖ Rᵐᵒᵖ) := by
  have hl := IsSemilocalRing.lann_jacobson_eq_zero_of_rann hrann
  intro K hK
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  apply MulOpposite.unop_injective
  apply hl
  intro j hj
  have h1 : MulOpposite.op j * x ∈ opIdeal I := by
    rw [mem_opIdeal, MulOpposite.unop_mul, MulOpposite.unop_op]
    exact I.mul_mem_left x.unop (hI hj)
  have h2 : MulOpposite.op j * x ∈ K := K.smul_mem (MulOpposite.op j) hx
  have h3 := hK.le_bot ⟨h1, h2⟩
  rw [Submodule.mem_bot] at h3
  have := congrArg MulOpposite.unop h3
  rwa [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero] at this

/-- **Proposition `prop:faithJ`**, both parts: `l.ann(J) = 0`, and every two-sided ideal
`I ⊇ J` is essential as a left ideal and as a right ideal. -/
theorem IsSemilocalRing.faithJ [IsSemilocalRing R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hrann : ∀ x : R, (∀ j ∈ Ring.jacobson R, j * x = 0) → x = 0) :
    (∀ x : R, (∀ j ∈ Ring.jacobson R, x * j = 0) → x = 0) ∧
      ∀ (I : Ideal R) [I.IsTwoSided], Ring.jacobson R ≤ I →
        IsEssential (I : Submodule R R) ∧ IsEssential (opIdeal I : Submodule Rᵐᵒᵖ Rᵐᵒᵖ) :=
  ⟨IsSemilocalRing.lann_jacobson_eq_zero_of_rann hrann, fun I _ hI =>
    ⟨isEssential_of_jacobson_le hrann I hI,
      IsSemilocalRing.isEssential_opIdeal_of_jacobson_le hrann I hI⟩⟩

/-- **Theorem `thm:thmA`**, mirror statement with the paper's hypothesis `r.ann(J) = 0` (the
hypothesis `l.ann(J) = 0` of `IsSemilocalRing.mul_jacobson_pow_ne` is supplied by
`prop:faithJ`(a)). -/
theorem IsSemilocalRing.mul_jacobson_pow_ne_of_rann [IsSemilocalRing R] [IsNoetherianRing R]
    [IsNoetherianRing Rᵐᵒᵖ] (hrann : ∀ x : R, (∀ j ∈ Ring.jacobson R, j * x = 0) → x = 0)
    (𝔪 : Ideal R) [𝔪.IsTwoSided] (h𝔪 : 𝔪 ≠ ⊤) (k : ℕ) :
    𝔪 * Ring.jacobson R ^ k ≠ Ring.jacobson R ^ k :=
  IsSemilocalRing.mul_jacobson_pow_ne (IsSemilocalRing.lann_jacobson_eq_zero_of_rann hrann) 𝔪
    h𝔪 k

/-- **Theorem `thm:thmA`** as stated in the paper: `R` semilocal and noetherian on both sides,
`r.ann(J) = 0` ⇒ `Jᵏ𝔪 ≠ Jᵏ` and `𝔪Jᵏ ≠ Jᵏ` for every proper two-sided ideal `𝔪` (in particular
every maximal ideal) and every `k`. -/
theorem IsSemilocalRing.thmA [IsSemilocalRing R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hrann : ∀ x : R, (∀ j ∈ Ring.jacobson R, j * x = 0) → x = 0)
    (𝔪 : Ideal R) [𝔪.IsTwoSided] (h𝔪 : 𝔪 ≠ ⊤) (k : ℕ) :
    Ring.jacobson R ^ k * 𝔪 ≠ Ring.jacobson R ^ k ∧
      𝔪 * Ring.jacobson R ^ k ≠ Ring.jacobson R ^ k :=
  ⟨IsSemilocalRing.jacobson_pow_mul_ne hrann 𝔪 h𝔪 k,
    IsSemilocalRing.mul_jacobson_pow_ne_of_rann hrann 𝔪 h𝔪 k⟩

end FaithJ

/-! ### Remark after `thm:thmA`: prime non-artinian semilocal rings have zero socle -/

section PrimeSocle

variable {R : Type u} [Ring R]

/-- A semilocal ring with `J = 0` is (semisimple, hence) artinian. -/
theorem isArtinianRing_of_jacobson_eq_bot [IsSemilocalRing R] (h : Ring.jacobson R = ⊥) :
    IsArtinianRing R := by
  let ψ : R ⧸ Ring.jacobson R →+* R := Ideal.Quotient.lift _ (RingHom.id R) fun a ha => by
    rw [h, Submodule.mem_bot] at ha
    exact ha
  have hψ : Function.Surjective ψ := fun r => ⟨Ideal.Quotient.mk _ r, rfl⟩
  have : IsSemisimpleRing R := ψ.isSemisimpleRing_of_surjective hψ
  infer_instance

/-- **Remark after `thm:thmA`** (left socle): a prime, semilocal, left noetherian ring that is
not left artinian has `r.ann(J) = 0`. If `r.ann(J) ≠ 0` it contains a regular element `c`
(Goldie), and `J c = 0` forces `J = 0`. -/
theorem IsPrimeRing.rann_jacobson_eq_zero (hP : IsPrimeRing R) [IsSemilocalRing R]
    [IsNoetherianRing R] (hart : ¬ IsArtinianRing R) :
    ∀ x : R, (∀ j ∈ Ring.jacobson R, j * x = 0) → x = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx, hx0⟩ := hcon
  have hne : rann (Ring.jacobson R) ≠ ⊥ := by
    intro h
    have : x ∈ rann (Ring.jacobson R) := mem_rann.2 hx
    rw [h, Submodule.mem_bot] at this
    exact hx0 this
  obtain ⟨c, hcA, hc⟩ := hP.exists_mem_nonZeroDivisors hne
  apply hart
  apply isArtinianRing_of_jacobson_eq_bot
  rw [eq_bot_iff]
  intro j hj
  rw [Submodule.mem_bot]
  exact (mem_nonZeroDivisors_iff.1 hc).2 j (mem_rann.1 hcA j hj)

/-- **Remark after `thm:thmA`** (right socle): a prime, semilocal, left noetherian ring that is
not left artinian has `l.ann(J) = 0`. -/
theorem IsPrimeRing.lann_jacobson_eq_zero (hP : IsPrimeRing R) [IsSemilocalRing R]
    [IsNoetherianRing R] (hart : ¬ IsArtinianRing R) :
    ∀ x : R, (∀ j ∈ Ring.jacobson R, x * j = 0) → x = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx, hx0⟩ := hcon
  have hne : lann (Ring.jacobson R) ≠ ⊥ := by
    intro h
    have : x ∈ lann (Ring.jacobson R) := (mem_lann _).2 hx
    rw [h, Submodule.mem_bot] at this
    exact hx0 this
  obtain ⟨c, hcA, hc⟩ := hP.exists_mem_nonZeroDivisors hne
  apply hart
  apply isArtinianRing_of_jacobson_eq_bot
  rw [eq_bot_iff]
  intro j hj
  rw [Submodule.mem_bot]
  exact (mem_nonZeroDivisors_iff.1 hc).1 j ((mem_lann _).1 hcA j hj)

/-- **`thm:thmA` for prime rings** (remark after it): if `R` is prime, semilocal, noetherian on
both sides and not artinian, then `Jᵏ𝔪 ≠ Jᵏ` and `𝔪Jᵏ ≠ Jᵏ` for every proper two-sided `𝔪`. -/
theorem IsPrimeRing.thmA (hP : IsPrimeRing R) [IsSemilocalRing R] [IsNoetherianRing R]
    [IsNoetherianRing Rᵐᵒᵖ] (hart : ¬ IsArtinianRing R) (𝔪 : Ideal R) [𝔪.IsTwoSided]
    (h𝔪 : 𝔪 ≠ ⊤) (k : ℕ) :
    Ring.jacobson R ^ k * 𝔪 ≠ Ring.jacobson R ^ k ∧
      𝔪 * Ring.jacobson R ^ k ≠ Ring.jacobson R ^ k :=
  ⟨IsSemilocalRing.jacobson_pow_mul_ne (hP.rann_jacobson_eq_zero hart) 𝔪 h𝔪 k,
    IsSemilocalRing.mul_jacobson_pow_ne (hP.lann_jacobson_eq_zero hart) 𝔪 h𝔪 k⟩

/-- A prime noetherian ring with nonzero left socle is artinian (Ginn–Moss): the socle is a
nonzero two-sided ideal, hence essential. So a prime noetherian non-artinian ring has zero
socle (no semilocality needed). -/
theorem IsPrimeRing.soc_eq_bot_of_not_isArtinianRing (hP : IsPrimeRing R) [IsNoetherianRing R]
    [IsNoetherianRing Rᵐᵒᵖ] (hart : ¬ IsArtinianRing R) : soc R R = ⊥ := by
  by_contra h
  exact hart (ginnMoss (hP.isEssential_of_ne_bot h)).1

end PrimeSocle

/-! ### `thm:primeJT`(b), (c) -/

section PrimeJT

variable {R : Type u} [Ring R]

/-- `R ⧸ I` is a left artinian ring iff it is artinian as a left `R`-module. -/
theorem isArtinianRing_quotient_iff (I : Ideal R) [I.IsTwoSided] :
    IsArtinianRing (R ⧸ I) ↔ IsArtinian R (R ⧸ I) :=
  isArtinian_iff_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    (quotient_mk_smul_eq I)

/-- A quotient of `R ⧸ I` by a larger left ideal is artinian when `R ⧸ I` is. -/
theorem isArtinian_quotient_of_le {I I' : Ideal R} (h : I ≤ I') [IsArtinian R (R ⧸ I)] :
    IsArtinian R (R ⧸ I') :=
  isArtinian_of_surjective (R ⧸ I) (Submodule.factor h) (Submodule.factor_surjective h)

/-- An artinian finitely annihilated module `M` has `R ⧸ ann M` artinian (`R ⧸ ann M ↪ Mᵗ`). -/
theorem isArtinian_quotient_annihilator_of_isFinitelyAnnihilated (M : Type*) [AddCommGroup M]
    [Module R M] [IsArtinian R M] (h : IsFinitelyAnnihilated R M) :
    IsArtinian R (R ⧸ Module.annihilator R M) := by
  obtain ⟨t, w, hw⟩ := h
  let φ : R →ₗ[R] (Fin t → M) := LinearMap.pi fun i => LinearMap.toSpanSingleton R M (w i)
  have hφ : ∀ r i, φ r i = r • w i := fun _ _ => rfl
  have hker : LinearMap.ker φ = Module.annihilator R M := by
    ext r
    rw [LinearMap.mem_ker, Module.mem_annihilator]
    constructor
    · intro h0
      exact hw r fun i => by rw [← hφ, h0]; rfl
    · intro h0
      funext i
      rw [hφ]
      exact h0 (w i)
  rw [← hker]
  exact isArtinian_of_injective ((LinearMap.ker φ).liftQ φ le_rfl)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))

/-- If `R ⧸ ann M` is artinian, then `M` is finitely annihilated: the finite intersections of
the annihilators of elements (all containing `ann M`) satisfy DCC (proof of `thm:primeJT`(b),
converse). -/
theorem isFinitelyAnnihilated_of_isArtinian_quotient_annihilator (M : Type*) [AddCommGroup M]
    [Module R M] [IsArtinian R (R ⧸ Module.annihilator R M)] : IsFinitelyAnnihilated R M := by
  classical
  set A := Module.annihilator R M
  let I : Finset M → Ideal R := fun F =>
    ⨅ x ∈ F, LinearMap.ker (LinearMap.toSpanSingleton R M x)
  have hmemI : ∀ F r, r ∈ I F ↔ ∀ x ∈ F, r • x = 0 := by
    intro F r
    simp only [I, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
  have hAI : ∀ F, A ≤ I F := fun F r hr =>
    (hmemI F r).2 fun x _ => Module.mem_annihilator.1 hr x
  let 𝒮 : Set (Submodule R (R ⧸ A)) := {B | ∃ F : Finset M, B = Submodule.map A.mkQ (I F)}
  obtain ⟨B, ⟨F, rfl⟩, hmin⟩ :=
    (wellFounded_lt (α := Submodule R (R ⧸ A))).has_min 𝒮 ⟨_, ∅, rfl⟩
  refine ⟨F.card, fun i => (F.equivFin.symm i : M), fun r hr x => ?_⟩
  have hrF : r ∈ I F := by
    rw [hmemI]
    intro y hy
    simpa using hr (F.equivFin ⟨y, hy⟩)
  have hmono : I (insert x F) ≤ I F := fun r hr =>
    (hmemI _ r).2 fun y hy => (hmemI _ r).1 hr y (Finset.mem_insert_of_mem hy)
  have heq : Submodule.map A.mkQ (I (insert x F)) = Submodule.map A.mkQ (I F) := by
    refine le_antisymm (Submodule.map_mono hmono) ?_
    by_contra hne
    exact hmin _ ⟨insert x F, rfl⟩ (lt_of_le_of_ne (Submodule.map_mono hmono) fun h => hne h.ge)
  have h2 : I (insert x F) = I F := by
    have := congrArg (Submodule.comap A.mkQ) heq
    rwa [Submodule.comap_map_mkQ, Submodule.comap_map_mkQ, sup_eq_right.2 (hAI _),
      sup_eq_right.2 (hAI _)] at this
  rw [← h2, hmemI] at hrF
  exact hrF x (Finset.mem_insert_self x F)

/-- **Theorem `thm:primeJT`(b), forward direction** (left mirror). Let `R` be noetherian and
`c ∈ Jᵏ` with `l.ann(c) = 0`. If (FA_k) holds, then `R ⧸ ann W` is artinian (as a left module)
for every finitely generated subdirectly irreducible module `W`. -/
theorem isArtinian_quotient_annihilator_of_FA [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (k : ℕ) {c : R} (hc : c ∈ Ring.jacobson R ^ k) (hreg : ∀ z : R, z * c = 0 → z = 0)
    (hFA : FA R k) {W : Type*} [AddCommGroup W] [Module R W] [Module.Finite R W]
    (hW : IsSubdirectlyIrreducible R W) : IsArtinian R (R ⧸ Module.annihilator R W) := by
  classical
  -- every element `y` has an ideal `A` with `R ⧸ A` artinian and `A R y = 0`
  have key : ∀ y : W, ∃ A : Ideal R, IsArtinian R (R ⧸ A) ∧
      ∀ a ∈ A, ∀ r : R, (a * r) • y = 0 := by
    intro y
    by_cases hy0 : y = 0
    · refine ⟨⊤, ?_, fun a _ r => by rw [hy0, smul_zero]⟩
      have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Submodule.Quotient.subsingleton_iff.2 rfl
      infer_instance
    let Y := Submodule.span R {y}
    have hYsi : IsSubdirectlyIrreducible R Y :=
      hW.submodule Y (by rwa [Ne, Submodule.span_singleton_eq_bot])
    obtain ⟨K, hKsi, f, hf⟩ := exists_embedding_isSubdirectlyIrreducible_quotient k hc hreg Y
      ⟨y, Submodule.mem_span_singleton_self y⟩ (by
        rintro ⟨z, hz⟩
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
        exact ⟨r, rfl⟩) hYsi
    have hfa := hFA K hKsi
    have : IsArtinian R (↥(Ring.jacobson R ^ k) ⧸ K) := (finann hKsi.isEssential_soc hfa).1
    refine ⟨Module.annihilator R (↥(Ring.jacobson R ^ k) ⧸ K),
      isArtinian_quotient_annihilator_of_isFinitelyAnnihilated _ hfa, fun a ha r => ?_⟩
    have h1 : f ((a * r) • (⟨y, Submodule.mem_span_singleton_self y⟩ : Y)) = f 0 := by
      rw [LinearMap.map_smul, mul_smul, map_zero]
      exact Module.mem_annihilator.1 ha _
    have := congrArg Subtype.val (hf h1)
    simpa using this
  choose A hAart hAkill using key
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := W)
  have : ∀ y : s, IsArtinian R (R ⧸ A y) := fun y => hAart y
  let φ : R →ₗ[R] ((y : s) → R ⧸ A y) := LinearMap.pi fun y => (A y).mkQ
  have hle : LinearMap.ker φ ≤ Module.annihilator R W := by
    intro r hr
    have hr' : ∀ y ∈ s, r ∈ A y := by
      intro y hy
      have := congrFun (LinearMap.mem_ker.1 hr) ⟨y, hy⟩
      simpa [φ, Submodule.Quotient.mk_eq_zero] using this
    rw [Module.mem_annihilator]
    intro w
    have hw : w ∈ Submodule.span R (s : Set W) := hs ▸ Submodule.mem_top
    suffices H : ∀ r' : R, (r * r') • w = 0 by simpa using H 1
    induction hw using Submodule.span_induction with
    | mem y hy => exact fun r' => hAkill y r (hr' y hy) r'
    | zero => exact fun r' => smul_zero _
    | add a b _ _ ha hb => exact fun r' => by rw [smul_add, ha r', hb r', add_zero]
    | smul r'' a _ ha => exact fun r' => by rw [smul_smul, mul_assoc]; exact ha _
  have : IsArtinian R (R ⧸ LinearMap.ker φ) :=
    isArtinian_of_injective ((LinearMap.ker φ).liftQ φ le_rfl)
      (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
  exact isArtinian_quotient_of_le hle

/-- **Theorem `thm:primeJT`(b)** (left mirror). Let `R` be noetherian and suppose `Jᵏ` contains
`c` with `l.ann(c) = 0`. Then (FA_k) holds iff `R ⧸ ann W` is artinian for every finitely
generated essential extension `W` of a simple module (= f.g. subdirectly irreducible module). -/
theorem FA_iff_isArtinianRing_quotient_annihilator [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (k : ℕ) {c : R} (hc : c ∈ Ring.jacobson R ^ k) (hreg : ∀ z : R, z * c = 0 → z = 0) :
    FA R k ↔ ∀ (W : Type u) [AddCommGroup W] [Module R W], Module.Finite R W →
      IsSubdirectlyIrreducible R W → IsArtinianRing (R ⧸ Module.annihilator R W) := by
  constructor
  · intro hFA W _ _ _ hW
    exact (isArtinianRing_quotient_iff _).2 (isArtinian_quotient_annihilator_of_FA k hc hreg hFA hW)
  · intro h K hK
    have := (isArtinianRing_quotient_iff _).1 (h _ inferInstance hK)
    exact isFinitelyAnnihilated_of_isArtinian_quotient_annihilator _

/-- A simple module is finitely generated. -/
theorem module_finite_of_isSimpleModule (V : Type*) [AddCommGroup V] [Module R V]
    [IsSimpleModule R V] : Module.Finite R V := by
  have : Nontrivial V := IsSimpleModule.nontrivial R V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨⟨{v}, ?_⟩⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top (Submodule.span R ({v} : Set V)) with h | h
  · exact absurd (Submodule.span_singleton_eq_bot.mp h) hv
  · simpa using h

/-- A simple module is subdirectly irreducible. -/
theorem isSubdirectlyIrreducible_of_isSimpleModule (V : Type*) [AddCommGroup V] [Module R V]
    [IsSimpleModule R V] : IsSubdirectlyIrreducible R V :=
  ⟨⊤, (isSimpleModule_iff_isAtom).2 isAtom_top, fun _ hL => disjoint_top.1 hL.symm⟩

/-- **Theorem `thm:primeJT`(c)** (left mirror). Under the hypotheses of `thm:primeJT`, if (FA_k)
holds then every primitive factor ring `R ⧸ ann V` (`V` simple) is artinian. -/
theorem isArtinianRing_quotient_annihilator_of_FA [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (k : ℕ) {c : R} (hc : c ∈ Ring.jacobson R ^ k) (hreg : ∀ z : R, z * c = 0 → z = 0)
    (hFA : FA R k) (V : Type*) [AddCommGroup V] [Module R V] [IsSimpleModule R V] :
    IsArtinianRing (R ⧸ Module.annihilator R V) := by
  have := module_finite_of_isSimpleModule (R := R) V
  exact (isArtinianRing_quotient_iff _).2 (isArtinian_quotient_annihilator_of_FA k hc hreg hFA
    (isSubdirectlyIrreducible_of_isSimpleModule V))

end PrimeJT

/-! ### `cor:primeJT` -/

section CorPrimeJT

variable {R : Type u} [Ring R]

/-- In a prime left noetherian ring with `J ≠ 0`, every `Jᵏ` contains a regular element (Goldie:
take `cᵏ` for a regular `c ∈ J`). -/
theorem IsPrimeRing.exists_mem_jacobson_pow_regular (hP : IsPrimeRing R) [IsNoetherianRing R]
    (hJ : Ring.jacobson R ≠ ⊥) (k : ℕ) :
    ∃ c ∈ Ring.jacobson R ^ k, c ∈ R⁰ := by
  obtain ⟨c, hcJ, hc⟩ := hP.exists_mem_nonZeroDivisors hJ
  refine ⟨c ^ k, ?_, pow_mem hc k⟩
  induction k with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ k ih =>
    rw [pow_succ, Submodule.pow_succ]
    exact Ideal.mul_mem_mul ih hcJ

/-- **Corollary `cor:primeJT`**, first statement (left mirror): for a prime noetherian ring with
`J ≠ 0`, (JT_k) is equivalent to left module JC, for every `k`. -/
theorem IsPrimeRing.JT_iff_leftModuleJC (hP : IsPrimeRing R) [IsNoetherianRing R]
    (hJ : Ring.jacobson R ≠ ⊥) (k : ℕ) : JT R k ↔ LeftModuleJC R := by
  obtain ⟨c, hc, hreg⟩ := hP.exists_mem_jacobson_pow_regular hJ k
  exact JacobsonConjecture.JT_iff_leftModuleJC k hc (mem_nonZeroDivisors_iff.1 hreg).2

/-- `thm:primeJT`(b) for prime rings (`cor:primeJT`). -/
theorem IsPrimeRing.FA_iff_isArtinianRing_quotient_annihilator (hP : IsPrimeRing R)
    [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (hJ : Ring.jacobson R ≠ ⊥) (k : ℕ) :
    FA R k ↔ ∀ (W : Type u) [AddCommGroup W] [Module R W], Module.Finite R W →
      IsSubdirectlyIrreducible R W → IsArtinianRing (R ⧸ Module.annihilator R W) := by
  obtain ⟨c, hc, hreg⟩ := hP.exists_mem_jacobson_pow_regular hJ k
  exact JacobsonConjecture.FA_iff_isArtinianRing_quotient_annihilator k hc
    (mem_nonZeroDivisors_iff.1 hreg).2

/-- **Corollary `cor:primeJT`**, second statement (left mirror): for a prime noetherian ring
with `J ≠ 0`, (FA_k) forces every primitive factor ring to be artinian. -/
theorem IsPrimeRing.isArtinianRing_quotient_annihilator_of_FA (hP : IsPrimeRing R)
    [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (hJ : Ring.jacobson R ≠ ⊥) (k : ℕ)
    (hFA : FA R k) (V : Type*) [AddCommGroup V] [Module R V] [IsSimpleModule R V] :
    IsArtinianRing (R ⧸ Module.annihilator R V) := by
  obtain ⟨c, hc, hreg⟩ := hP.exists_mem_jacobson_pow_regular hJ k
  exact JacobsonConjecture.isArtinianRing_quotient_annihilator_of_FA k hc
    (mem_nonZeroDivisors_iff.1 hreg).2 hFA V

end CorPrimeJT

/-! ### `cor:semilocalS`(b), (c), conditional on Cauchon's theorem -/

section SemilocalS

/-- **Corollary `cor:semilocalS`(b)**, left mirror, conditional on Cauchon's theorem. Let `R` be
semilocal and noetherian on both sides and left FBN, and assume (Cauchon) that left FBN implies
Gabriel's condition (H) for f.g. subdirectly irreducible left modules. Then (H) holds for them,
`R` satisfies left module JC and left `(◇)`, `J` has the left AR property, and `J_ω = 0`. -/
theorem semilocalS_b_left {R : Type u} [Ring R] [IsSemilocalRing R] [IsNoetherianRing R]
    [IsNoetherianRing Rᵐᵒᵖ] (hFBN : IsLeftFBN R) (hCauchon : IsLeftFBN R → GabrielHsi R) :
    GabrielHsi R ∧ LeftModuleJC R ∧ LeftDiamond R ∧ LeftAR R (Ring.jacobson R) ∧
      jOmega R = ⊥ := by
  have hH := hCauchon hFBN
  have hJC : LeftModuleJC R := leftModuleJC_of_gabrielHsi hH
  exact ⟨hH, hJC, IsSemilocalRing.leftDiamond_of_leftModuleJC hJC,
    IsSemilocalRing.leftAR_of_iInf_eq_bot fun _ => hJC _ inferInstance,
    jOmega_eq_bot_of_leftModuleJC hJC⟩

/-- **Corollary `cor:semilocalS`(b)** (right form, as in the paper), conditional on Cauchon's
theorem. Let `T` be semilocal, noetherian on both sides and right FBN, and assume (Cauchon) that
right FBN implies Gabriel's condition (H) for f.g. subdirectly irreducible right modules
(`GabrielHsi Tᵐᵒᵖ`). Then `T` satisfies right module JC and right `(◇)`, `J(T)` has the right AR
property, and `T` satisfies JC. -/
theorem semilocalS_b {T : Type u} [Ring T] [IsSemilocalRing T] [IsNoetherianRing T]
    [IsNoetherianRing Tᵐᵒᵖ] (hFBN : IsRightFBN T) (hCauchon : IsRightFBN T → GabrielHsi Tᵐᵒᵖ) :
    GabrielHsi Tᵐᵒᵖ ∧ LeftModuleJC Tᵐᵒᵖ ∧ LeftDiamond Tᵐᵒᵖ ∧
      LeftAR Tᵐᵒᵖ (Ring.jacobson Tᵐᵒᵖ) ∧ jOmega T = ⊥ := by
  have := IsSemilocalRing.op (R := T)
  have hH := hCauchon hFBN
  have hJC : LeftModuleJC Tᵐᵒᵖ := leftModuleJC_of_gabrielHsi hH
  exact ⟨hH, hJC, IsSemilocalRing.leftDiamond_of_leftModuleJC hJC,
    IsSemilocalRing.leftAR_of_iInf_eq_bot fun _ => hJC _ inferInstance,
    jOmega_op_eq_bot_iff.1 (jOmega_eq_bot_of_leftModuleJC hJC)⟩

/-- `cor:semilocalS`(b) with the full condition (H): every finitely generated right module is
finitely annihilated, and the conclusions of `semilocalS_b`. -/
theorem semilocalS_b_of_gabrielH {T : Type u} [Ring T] [IsSemilocalRing T] [IsNoetherianRing T]
    [IsNoetherianRing Tᵐᵒᵖ] (hFBN : IsRightFBN T) (hCauchon : IsRightFBN T → GabrielH Tᵐᵒᵖ) :
    GabrielH Tᵐᵒᵖ ∧ LeftModuleJC Tᵐᵒᵖ ∧ LeftDiamond Tᵐᵒᵖ ∧
      LeftAR Tᵐᵒᵖ (Ring.jacobson Tᵐᵒᵖ) ∧ jOmega T = ⊥ :=
  ⟨hCauchon hFBN, (semilocalS_b hFBN fun h => (hCauchon h).gabrielHsi).2⟩

/-- **Corollary `cor:semilocalS`(c)**, conditional on Cauchon's theorem: if `rK T ≤ 1`, then `T`
is right FBN, `J(T)` has the right AR property, and `T` satisfies right module JC and JC. -/
theorem semilocalS_c {T : Type u} [Ring T] [IsSemilocalRing T] [IsNoetherianRing T]
    [IsNoetherianRing Tᵐᵒᵖ] (hK : rK T ≤ 1) (hCauchon : IsRightFBN T → GabrielHsi Tᵐᵒᵖ) :
    IsRightFBN T ∧ LeftAR Tᵐᵒᵖ (Ring.jacobson Tᵐᵒᵖ) ∧ LeftModuleJC Tᵐᵒᵖ ∧ jOmega T = ⊥ := by
  have hFBN := isRightFBN_of_rK_le_one hK
  obtain ⟨-, hJC, -, hAR, hJ⟩ := semilocalS_b hFBN hCauchon
  exact ⟨hFBN, hAR, hJC, hJ⟩

end SemilocalS

/-! ### `prop:C`, class form -/

section PropC

/-- **Proposition `prop:C`** (class form, left mirror). Let `C` be a class of semilocal left
noetherian rings closed under factor rings. Every ring in `C` satisfies JC iff for every `R ∈ C`
and every two-sided ideal `𝔞` of `R` there is `n` with `𝔞 ∩ Jⁿ ⊆ J𝔞`. -/
theorem propC_class (C : ∀ (R : Type u) [Ring R], Prop)
    (hC : ∀ (R : Type u) [Ring R], C R → IsSemilocalRing R ∧ IsNoetherianRing R)
    (hquot : ∀ (R : Type u) [Ring R] (I : Ideal R) [I.IsTwoSided], C R → C (R ⧸ I)) :
    (∀ (R : Type u) [Ring R], C R → jOmega R = ⊥) ↔
      ∀ (R : Type u) [Ring R], C R → ∀ (𝔞 : Ideal R) [𝔞.IsTwoSided],
        ∃ n : ℕ, 𝔞 ⊓ Ring.jacobson R ^ n ≤ Ring.jacobson R * 𝔞 := by
  constructor
  · intro h R _ hR 𝔞 _
    obtain ⟨h1, h2⟩ := hC R hR
    exact IsSemilocalRing.exists_inf_le_mul_of_jOmega_quotient_eq_bot 𝔞
      (h _ (hquot R (Ring.jacobson R * 𝔞) hR))
  · intro h R _ hR
    have := (hC R hR).2
    exact jOmega_eq_bot_of_twoSided_AR_left fun A _ => h R hR A

end PropC

end JacobsonConjecture
