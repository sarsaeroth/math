/-
Copyright: see repository README.

# Torsion-free modules over semiprime noetherian rings embed in free modules
# (paper Proposition `prop:semiprimeRb` (a), (b))

Let `R` be semiprime and noetherian on both sides. Left modules, left fractions (`R[R⁰⁻¹]`, the
classical left quotient ring, which is semisimple by Goldie's theorem); the right Ore condition is
used to clear denominators.

* `exists_linearMap_ker_eq_torsion` (Theorem A): every finitely generated left module `M` has a
  linear map `φ : M → Rⁿ` whose kernel is exactly the torsion `{m | ∃ c ∈ R⁰, c m = 0}`.
  Proof: `M → M[R⁰⁻¹]` has kernel the torsion; `M[R⁰⁻¹]` is a finitely generated module over the
  semisimple ring `R[R⁰⁻¹]`, hence a direct summand of `R[R⁰⁻¹]ⁿ`; a common right denominator
  `d ∈ R⁰` moves the image of `M` into `Rⁿ`.
* `exists_injective_free_of_torsionFree`: torsion-free finitely generated modules embed in `Rⁿ`.
* `exists_smul_eq_zero_of_mem_iInf_jacobson_pow` (Theorem B): if moreover `R` satisfies JC, every
  element of `⋂ₙ Jⁿ M` is torsion. This is the step "JC for `R̄` gives `⋂ₙ (M/t(M)) J̄ⁿ = 0`" of
  `prop:semiprimeRb`(a).
* `jc_quotient_elementwise`: `J_ω(R ⧸ H) = 0` in elementwise form
  (`x ≡ jₙ mod H` with `jₙ ∈ Jⁿ` for all `n` ⇒ `x ∈ H`).
* **`prop:semiprimeRb`(a)**: `exists_regMod_mul_eq_zero_of_heart` (each `h ∈ H` is killed on the
  left by an element regular modulo `H`) and `exists_regMod_mul_eq_zero_of_heart_right` (on the
  right, via `Rᵐᵒᵖ`). Hypotheses: `H` two-sided, `R ⧸ H` semiprime (`IsSemiprimeTwoSided H`),
  JC for `R ⧸ H` (elementwise), `H ⊆ Jⁿ` for all `n`, and `H J = 0` (resp. `J H = 0`), as in a
  minimal counterexample with `R̄` semiprime.
* **`prop:semiprimeRb`(b)**: `exists_mem_lann_regMod` (`P = l.ann H` contains an element regular
  modulo `H`) and `exists_mem_rann_regMod` (the same for `Q = r.ann H`).
-/
import HeartTorsion
import Symmetry
import KdimTools
import SemiprimeKdim
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

universe u v

namespace JacobsonConjecture

open Submodule Function MulOpposite Ideal nonZeroDivisors OreLocalization

section TheoremA

variable {R : Type u} [Ring R]

/-- One element of the left quotient ring times a suitable regular element lies in `R`. -/
theorem exists_mul_toQuot_eq_toQuot [Fact (IsSemiprimeRing R)] [IsNoetherianRing R]
    [IsNoetherianRing Rᵐᵒᵖ] (q : R[R⁰⁻¹]) : ∃ d ∈ R⁰, ∃ r : R, q * toQuot R d = toQuot R r := by
  obtain ⟨r, s, hs, hrs⟩ := exists_toQuot_mul_eq q
  obtain ⟨r', s', hs', h⟩ := exists_rightOreCondition (Fact.out : IsSemiprimeRing R) r hs
  refine ⟨s', hs', r', (isUnit_toQuot hs).mul_left_cancel ?_⟩
  rw [← mul_assoc, hrs, ← map_mul, h, map_mul]

/-- A common right denominator for finitely many elements of the left quotient ring. -/
theorem exists_common_toQuot_denom [Fact (IsSemiprimeRing R)] [IsNoetherianRing R]
    [IsNoetherianRing Rᵐᵒᵖ] {ι : Type*} (s : Finset ι) (q : ι → R[R⁰⁻¹]) :
    ∃ d ∈ R⁰, ∀ i ∈ s, ∃ r : R, q i * toQuot R d = toQuot R r := by
  classical
  refine Finset.induction_on s ⟨1, one_mem _, by simp⟩ ?_
  intro a s _ ih
  obtain ⟨d, hd, hds⟩ := ih
  obtain ⟨d', hd', r', h'⟩ := exists_mul_toQuot_eq_toQuot (q a * toQuot R d)
  refine ⟨d * d', mul_mem hd hd', fun i hi => ?_⟩
  rcases Finset.mem_insert.1 hi with rfl | hi
  · exact ⟨r', by rw [map_mul, ← mul_assoc, h']⟩
  · obtain ⟨r, hr⟩ := hds i hi
    exact ⟨r * d', by rw [map_mul, ← mul_assoc, hr, map_mul]⟩

/-- **Theorem A**: over a semiprime two-sided noetherian ring, the torsion of a finitely generated
left module is the kernel of a linear map to a free module of finite rank. -/
theorem exists_linearMap_ker_eq_torsion (hR : IsSemiprimeRing R) [IsNoetherianRing R]
    [IsNoetherianRing Rᵐᵒᵖ] {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (n : ℕ) (φ : M →ₗ[R] (Fin n → R)), ∀ m, φ m = 0 ↔ ∃ c ∈ R⁰, c • m = 0 := by
  classical
  have : Fact (IsSemiprimeRing R) := ⟨hR⟩
  let N := OreLocalization R⁰ M
  let ι : M →+ N := AddMonoidHom.mk' (fun m => m /ₒ (1 : R⁰)) (fun a b => add_oreDiv.symm)
  have hι : ∀ m, ι m = m /ₒ (1 : R⁰) := fun _ => rfl
  have hιsmul : ∀ (r : R) (m : M), ι (r • m) = toQuot R r • ι m := fun r m => by
    rw [hι, hι, toQuot_apply, smul_div_one]
  have hιker : ∀ m, ι m = 0 ↔ ∃ c ∈ R⁰, c • m = 0 := by
    intro m
    rw [hι, OreLocalization.zero_def, oreDiv_eq_iff]
    constructor
    · rintro ⟨u, v, h1, h2⟩
      simp only [smul_zero, OneMemClass.coe_one, mul_one] at h1 h2
      exact ⟨u, u.2, by rw [h2]; exact h1.symm⟩
    · rintro ⟨c, hc, hcm⟩
      exact ⟨⟨c, hc⟩, c, by simp [hcm], by simp⟩
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
  let g : Fin k → M := fun i => f fun j => if i = j then 1 else 0
  have hfg : ∀ c : Fin k → R, f c = ∑ i, c i • g i := fun c => LinearMap.pi_apply_eq_sum_univ f c
  let π : (Fin k → R[R⁰⁻¹]) →ₗ[R[R⁰⁻¹]] N :=
    ∑ i, (LinearMap.proj i : (Fin k → R[R⁰⁻¹]) →ₗ[R[R⁰⁻¹]] R[R⁰⁻¹]).smulRight (ι (g i))
  have hπ : ∀ q, π q = ∑ i, q i • ι (g i) := fun q => by simp [π]
  have hπs : Surjective π := by
    intro x
    induction x using OreLocalization.ind with
    | c m s =>
      obtain ⟨c, rfl⟩ := hf m
      refine ⟨fun i => ((1 : R) /ₒ s) * toQuot R (c i), ?_⟩
      rw [hπ]
      have : (f c /ₒ s : N) = ((1 : R) /ₒ s) • ι (f c) := by
        rw [hι, OreLocalization.one_div_smul, one_mul]
      rw [this, hfg, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hιsmul, mul_smul]
  have : Module.Projective R[R⁰⁻¹] N := Module.projective_of_isSemisimpleRing R[R⁰⁻¹] N
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπs
  have hσinj : Injective σ := fun a b h => by
    have ha := LinearMap.congr_fun hσ a
    have hb := LinearMap.congr_fun hσ b
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at ha hb
    rw [← ha, ← hb, h]
  obtain ⟨d, hd, hdr⟩ := exists_common_toQuot_denom (Finset.univ : Finset (Fin k × Fin k))
    (fun p => σ (ι (g p.1)) p.2)
  have hex : ∀ m j, ∃ r : R, σ (ι m) j * toQuot R d = toQuot R r := by
    intro m j
    obtain ⟨c, rfl⟩ := hf m
    choose r hr using fun i => hdr (i, j) (Finset.mem_univ _)
    refine ⟨∑ i, c i * r i, ?_⟩
    rw [hfg, map_sum, map_sum, map_sum, Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hιsmul, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, hr i, map_mul]
  choose φf hφf using hex
  let φ : M →ₗ[R] (Fin k → R) :=
    { toFun := fun m j => φf m j
      map_add' := fun a b => by
        funext j
        apply toQuot_injective
        simp only [Pi.add_apply, map_add, ← hφf, add_mul]
      map_smul' := fun r m => by
        funext j
        apply toQuot_injective
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, ← hφf, RingHom.id_apply, hιsmul,
          map_smul, mul_assoc] }
  refine ⟨k, φ, fun m => ?_⟩
  rw [← hιker]
  constructor
  · intro h
    apply hσinj
    rw [map_zero]
    funext j
    have h1 := hφf m j
    have h2 : φf m j = 0 := congrFun h j
    rw [h2, map_zero] at h1
    exact (isUnit_toQuot hd).mul_left_eq_zero.mp h1
  · intro h
    funext j
    apply toQuot_injective
    show toQuot R (φf m j) = toQuot R 0
    rw [← hφf, h, map_zero, Pi.zero_apply, zero_mul, map_zero]

/-- Torsion-free finitely generated modules over a semiprime two-sided noetherian ring embed in
free modules of finite rank. -/
theorem exists_injective_free_of_torsionFree (hR : IsSemiprimeRing R) [IsNoetherianRing R]
    [IsNoetherianRing Rᵐᵒᵖ] {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (htf : ∀ c ∈ R⁰, ∀ m : M, c • m = 0 → m = 0) :
    ∃ (n : ℕ) (φ : M →ₗ[R] (Fin n → R)), Function.Injective φ := by
  obtain ⟨n, φ, hφ⟩ := exists_linearMap_ker_eq_torsion hR (M := M)
  refine ⟨n, φ, (injective_iff_map_eq_zero φ).2 fun m hm => ?_⟩
  obtain ⟨c, hc, hcm⟩ := (hφ m).1 hm
  exact htf c hc m hcm

/-- **Theorem B**: if `R` is semiprime, two-sided noetherian and satisfies JC, every element of
`⋂ₙ Jⁿ M` (`M` finitely generated) is torsion. -/
theorem exists_smul_eq_zero_of_mem_iInf_jacobson_pow (hR : IsSemiprimeRing R) [IsNoetherianRing R]
    [IsNoetherianRing Rᵐᵒᵖ] (hJC : jOmega R = ⊥) {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] {x : M} (hx : ∀ n : ℕ, x ∈ (Ring.jacobson R ^ n) • (⊤ : Submodule R M)) :
    ∃ c ∈ R⁰, c • x = 0 := by
  obtain ⟨k, φ, hφ⟩ := exists_linearMap_ker_eq_torsion hR (M := M)
  refine (hφ x).1 ?_
  funext j
  have hmem : ∀ n, φ x j ∈ Ring.jacobson R ^ n := by
    intro n
    have key : ∀ y ∈ (Ring.jacobson R ^ n) • (⊤ : Submodule R M),
        φ y j ∈ Ring.jacobson R ^ n := by
      intro y hy
      refine Submodule.smul_induction_on hy (fun r hr z _ => ?_) (fun a b ha hb => ?_)
      · rw [map_smul, Pi.smul_apply, smul_eq_mul]
        exact IsTwoSided.mul_mem_of_left _ hr
      · rw [map_add, Pi.add_apply]
        exact add_mem ha hb
    exact key x (hx n)
  have : φ x j ∈ jOmega R := (Submodule.mem_iInf _).2 hmem
  rw [hJC, Submodule.mem_bot] at this
  exact this

end TheoremA

section Heart

variable {R : Type u} [Ring R]

/-- JC for `R ⧸ H`, in elementwise form. -/
theorem jc_quotient_elementwise (H : Ideal R) [H.IsTwoSided] (hJC : jOmega (R ⧸ H) = ⊥) :
    ∀ x : R, (∀ n : ℕ, ∃ j ∈ Ring.jacobson R ^ n, x - j ∈ H) → x ∈ H := by
  intro x hx
  have : RingHomSurjective (Ideal.Quotient.mk H) := ⟨Ideal.Quotient.mk_surjective⟩
  have : Ideal.Quotient.mk H x ∈ jOmega (R ⧸ H) := by
    refine (Submodule.mem_iInf _).2 fun n => ?_
    obtain ⟨j, hj, hxj⟩ := hx n
    have h1 : Ideal.Quotient.mk H x = Ideal.Quotient.mk H j := Ideal.Quotient.eq.2 hxj
    rw [h1]
    exact jacobson_pow_le_comap _ n hj
  rwa [hJC, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this

/-- **Proposition `prop:semiprimeRb`(a)**, left: every `h ∈ H` is killed on the left by an
element regular modulo `H`. -/
theorem exists_regMod_mul_eq_zero_of_heart [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (H : Ideal R) [H.IsTwoSided] (hsp : IsSemiprimeTwoSided H)
    (hJC : ∀ x : R, (∀ n : ℕ, ∃ j ∈ Ring.jacobson R ^ n, x - j ∈ H) → x ∈ H)
    (hHn : ∀ n : ℕ, H ≤ Ring.jacobson R ^ n)
    (hHJ : ∀ h ∈ H, ∀ j ∈ Ring.jacobson R, h * j = 0) {h : R} (hh : h ∈ H) :
    ∃ c, RegMod H c ∧ c * h = 0 := by
  classical
  haveI : IsNoetherianRing (R ⧸ H) := isNoetherianRing_quotient_of H
  haveI : IsNoetherianRing (R ⧸ H)ᵐᵒᵖ := isNoetherianRing_quotient_op_of H
  have hB : IsSemiprimeRing (R ⧸ H) := isSemiprimeRing_quotient hsp
  have htor : Module.IsTorsionBySet R (Ring.jacobson R) (H : Set R) := by
    intro x a
    apply Subtype.ext
    simp only [Submodule.coe_smul, smul_eq_mul, ZeroMemClass.coe_zero]
    exact hHJ a a.2 x x.2
  letI : Module (R ⧸ H) (Ring.jacobson R) := htor.module
  have hsmul : ∀ (r : R) (x : Ring.jacobson R), (Ideal.Quotient.mk H r • x) = r • x :=
    fun r x => rfl
  haveI : Module.Finite (R ⧸ H) (Ring.jacobson R) := by
    obtain ⟨S, hS⟩ := (Module.finite_def.1 inferInstance :
      (⊤ : Submodule R (Ring.jacobson R)).FG)
    refine Module.finite_def.2 ⟨S, eq_top_iff.2 fun x hxt => ?_⟩
    clear hxt
    have hx : x ∈ span R (S : Set (Ring.jacobson R)) := hS ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact subset_span hy
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r y _ hy => rw [← hsmul]; exact Submodule.smul_mem _ _ hy
  obtain ⟨k, φ, hφ⟩ := exists_linearMap_ker_eq_torsion hB (M := Ring.jacobson R)
  have claim : ∀ n, ∀ y ∈ Ring.jacobson R ^ n * Ring.jacobson R, ∃ hy : y ∈ Ring.jacobson R,
      ∀ j, ∃ t ∈ Ring.jacobson R ^ n, φ ⟨y, hy⟩ j = Ideal.Quotient.mk H t := by
    intro n y hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro a ha b hb
      have hab : a * b ∈ Ring.jacobson R := Ideal.mul_mem_left _ a hb
      refine ⟨hab, fun j => ?_⟩
      obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (φ ⟨b, hb⟩ j)
      refine ⟨a * t, IsTwoSided.mul_mem_of_left t ha, ?_⟩
      have : (⟨a * b, hab⟩ : Ring.jacobson R) = Ideal.Quotient.mk H a • (⟨b, hb⟩ : _) :=
        Subtype.ext (by rw [hsmul]; rfl)
      rw [this, map_smul, Pi.smul_apply, smul_eq_mul, ← ht, map_mul]
    · rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      refine ⟨add_mem hx hy, fun j => ?_⟩
      obtain ⟨t1, ht1, e1⟩ := hx' j
      obtain ⟨t2, ht2, e2⟩ := hy' j
      refine ⟨t1 + t2, add_mem ht1 ht2, ?_⟩
      have : (⟨x + y, add_mem hx hy⟩ : Ring.jacobson R) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add, Pi.add_apply, e1, e2, map_add]
  have hhJ : h ∈ Ring.jacobson R := by
    have := hHn 1 hh
    rwa [Submodule.pow_one] at this
  have hzero : φ ⟨h, hhJ⟩ = 0 := by
    funext j
    have hy : ∀ n, ∃ t ∈ Ring.jacobson R ^ n, φ ⟨h, hhJ⟩ j = Ideal.Quotient.mk H t := by
      intro n
      have hmem : h ∈ Ring.jacobson R ^ n * Ring.jacobson R := by
        rw [← Submodule.pow_succ]
        exact hHn (n + 1) hh
      obtain ⟨_, hh'⟩ := claim n h hmem
      exact hh' j
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (φ ⟨h, hhJ⟩ j)
    rw [← hz, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    refine hJC z fun n => ?_
    obtain ⟨t, ht, e⟩ := hy n
    exact ⟨t, ht, Ideal.Quotient.eq.1 (hz.trans e)⟩
  obtain ⟨c', hc', hcx⟩ := (hφ _).1 hzero
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
  rw [hsmul] at hcx
  refine ⟨c, regMod_iff.2 hc', ?_⟩
  simpa using congrArg Subtype.val hcx

/-- Semiprimeness of `H` passes to `opIdeal H`. -/
theorem isSemiprimeTwoSided_opIdeal {H : Ideal R} [H.IsTwoSided] (hsp : IsSemiprimeTwoSided H) :
    IsSemiprimeTwoSided (opIdeal H) := by
  have hQs := isSemiprimeTwoSided_iff.1 hsp
  rw [isSemiprimeTwoSided_iff]
  intro a ha
  rw [mem_opIdeal]
  refine hQs a.unop fun r => ?_
  have := mem_opIdeal.1 (ha (op r))
  simpa [mul_assoc] using this

/-- Regularity modulo `opIdeal H` gives regularity modulo `H`. -/
theorem regMod_unop {H : Ideal R} [H.IsTwoSided] {c : Rᵐᵒᵖ} (hc : RegMod (opIdeal H) c) :
    RegMod H c.unop := fun x =>
  ⟨fun hx => by
      have := (hc (op x)).2 (mem_opIdeal.2 (by simpa using hx))
      simpa using mem_opIdeal.1 this,
    fun hx => by
      have := (hc (op x)).1 (mem_opIdeal.2 (by simpa using hx))
      simpa using mem_opIdeal.1 this⟩

/-- The hypotheses of `prop:semiprimeRb`(a), (b) pass to `Rᵐᵒᵖ` (with the sides of `J H = 0`
swapped). -/
theorem heart_hyps_op (H : Ideal R) [H.IsTwoSided] (hsp : IsSemiprimeTwoSided H)
    (hJC : ∀ x : R, (∀ n : ℕ, ∃ j ∈ Ring.jacobson R ^ n, x - j ∈ H) → x ∈ H)
    (hHn : ∀ n : ℕ, H ≤ Ring.jacobson R ^ n)
    (hJH : ∀ j ∈ Ring.jacobson R, ∀ h ∈ H, j * h = 0) :
    IsSemiprimeTwoSided (opIdeal H) ∧
    (∀ x : Rᵐᵒᵖ, (∀ n : ℕ, ∃ j ∈ Ring.jacobson Rᵐᵒᵖ ^ n, x - j ∈ opIdeal H) →
      x ∈ opIdeal H) ∧
    (∀ n : ℕ, opIdeal H ≤ Ring.jacobson Rᵐᵒᵖ ^ n) ∧
    (∀ h ∈ opIdeal H, ∀ j ∈ Ring.jacobson Rᵐᵒᵖ, h * j = 0) := by
  refine ⟨isSemiprimeTwoSided_opIdeal hsp, fun x hx => ?_, fun n x hx => ?_,
    fun h hh j hj => ?_⟩
  · rw [mem_opIdeal]
    refine hJC x.unop fun n => ?_
    obtain ⟨j, hj, hxj⟩ := hx n
    exact ⟨j.unop, (op_mem_jacobson_pow_iff n).1 hj, by simpa using mem_opIdeal.1 hxj⟩
  · exact (op_mem_jacobson_pow_iff n).2 (hHn n (mem_opIdeal.1 hx))
  · apply unop_injective
    rw [unop_mul, unop_zero]
    exact hJH _ (unop_mem_jacobson hj) _ (mem_opIdeal.1 hh)

/-- **Proposition `prop:semiprimeRb`(a)**, right: every `h ∈ H` is killed on the right by an
element regular modulo `H`. -/
theorem exists_regMod_mul_eq_zero_of_heart_right [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (H : Ideal R) [H.IsTwoSided] (hsp : IsSemiprimeTwoSided H)
    (hJC : ∀ x : R, (∀ n : ℕ, ∃ j ∈ Ring.jacobson R ^ n, x - j ∈ H) → x ∈ H)
    (hHn : ∀ n : ℕ, H ≤ Ring.jacobson R ^ n)
    (hJH : ∀ j ∈ Ring.jacobson R, ∀ h ∈ H, j * h = 0) {h : R} (hh : h ∈ H) :
    ∃ c, RegMod H c ∧ h * c = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := heart_hyps_op H hsp hJC hHn hJH
  obtain ⟨c, hc, hch⟩ := exists_regMod_mul_eq_zero_of_heart (R := Rᵐᵒᵖ) (opIdeal H) h1 h2 h3 h4
    (h := op h) (mem_opIdeal.2 hh)
  exact ⟨c.unop, regMod_unop hc, by simpa using congrArg unop hch⟩

/-- **Proposition `prop:semiprimeRb`(b)** for `P = l.ann H`: `P` contains an element regular
modulo `H`. -/
theorem exists_mem_lann_regMod [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (H : Ideal R) [H.IsTwoSided] (hsp : IsSemiprimeTwoSided H)
    (hJC : ∀ x : R, (∀ n : ℕ, ∃ j ∈ Ring.jacobson R ^ n, x - j ∈ H) → x ∈ H)
    (hHn : ∀ n : ℕ, H ≤ Ring.jacobson R ^ n)
    (hHJ : ∀ h ∈ H, ∀ j ∈ Ring.jacobson R, h * j = 0) :
    ∃ d ∈ lann H, RegMod H d := by
  classical
  haveI : IsNoetherianRing (R ⧸ H) := isNoetherianRing_quotient_of H
  have hB : IsSemiprimeRing (R ⧸ H) := isSemiprimeRing_quotient hsp
  have hHH : ∀ a ∈ H, ∀ b ∈ H, a * b = 0 := fun a ha b hb =>
    hHJ a ha b (by have := hHn 1 hb; rwa [Submodule.pow_one] at this)
  obtain ⟨F, hFH, hspan⟩ := exists_finset_op_span (H : Set R)
  let L : R → Ideal (R ⧸ H) := fun f => Ideal.map (Ideal.Quotient.mk H) (leftAnn ({f} : Set R))
  have hL : ∀ f ∈ F, ∀ x : R, Ideal.Quotient.mk H x ∈ L f → x * f = 0 := by
    intro f hf x hx
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hx
    have hyf : y * f = 0 := mem_leftAnn_singleton.1 hy
    have hxy : y - x ∈ H := Ideal.Quotient.eq.1 hyx
    have := hHH _ hxy f (hFH hf)
    rw [sub_mul, hyf, zero_sub, neg_eq_zero] at this
    exact this
  have hess : ∀ f ∈ F, IsEssential (L f) := by
    intro f hf
    obtain ⟨c, hc, hcf⟩ := exists_regMod_mul_eq_zero_of_heart H hsp hJC hHn hHJ (hFH hf)
    exact isEssential_of_mem_nonZeroDivisors
      (Ideal.mem_map_of_mem _ (mem_leftAnn_singleton.2 hcf)) (regMod_iff.1 hc)
  obtain ⟨d', hd'L, hd'⟩ :=
    exists_mem_nonZeroDivisors_of_isEssential hB (IsEssential.finset_inf hess)
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d'
  refine ⟨d, ?_, regMod_iff.2 hd'⟩
  rw [mem_lann]
  intro u hu
  exact mul_eq_zero_of_mem_span_op d
    (fun f hf => hL f hf d ((Submodule.mem_finsetInf.1 hd'L) f hf)) (hspan u hu)

/-- **Proposition `prop:semiprimeRb`(b)** for `Q = r.ann H`: `Q` contains an element regular
modulo `H`. -/
theorem exists_mem_rann_regMod [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (H : Ideal R) [H.IsTwoSided] (hsp : IsSemiprimeTwoSided H)
    (hJC : ∀ x : R, (∀ n : ℕ, ∃ j ∈ Ring.jacobson R ^ n, x - j ∈ H) → x ∈ H)
    (hHn : ∀ n : ℕ, H ≤ Ring.jacobson R ^ n)
    (hJH : ∀ j ∈ Ring.jacobson R, ∀ h ∈ H, j * h = 0) :
    ∃ c ∈ rann H, RegMod H c := by
  obtain ⟨h1, h2, h3, h4⟩ := heart_hyps_op H hsp hJC hHn hJH
  obtain ⟨d, hd, hdr⟩ := exists_mem_lann_regMod (R := Rᵐᵒᵖ) (opIdeal H) h1 h2 h3 h4
  refine ⟨d.unop, mem_rann.2 fun s hs => ?_, regMod_unop hdr⟩
  have := (mem_lann (opIdeal H)).1 hd (op s) (mem_opIdeal.2 hs)
  simpa using congrArg unop this

end Heart

end JacobsonConjecture
