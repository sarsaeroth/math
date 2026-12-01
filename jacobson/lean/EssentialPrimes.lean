/-
Copyright: see repository README.

# Ideals in no minimal prime, and the reduction to an essential radical (paper §`sec:kdim2`)

* `IsSemiprimeRing.rann_eq_bot_of_not_le`, `IsSemiprimeRing.leftAnn_eq_bot_of_not_le`,
  `IsSemiprimeRing.essential_of_not_le_isMinimalPrime` (**Lemma `lem:essential`**): in a
  semiprime (left and right) noetherian ring `B`, a two-sided ideal `I` contained in no minimal
  prime has `l.ann(I) = r.ann(I) = 0`, is essential as a left and as a right ideal, and contains
  a regular element. (The annihilator part needs no chain condition.)
* `IsSemiprimeRing.not_mem_nonZeroDivisors_of_mem`: in a semiprime left noetherian ring the
  elements of a minimal prime are zero divisors.
* **Theorem `thm:essential`** for `T = R ⧸ H` semiprime (the hypotheses are those of a minimal
  counterexample with heart `H`: `H ≠ 0`, `H ⊆ Jⁿ` for all `n`, `JH = HJ = 0`):
  `sigmaPrimes H` is `Σ = {𝔭 minimal prime of T | J̄ ⊄ 𝔭}` (with `J̄` the image `jbarIdeal H` of
  `J`), `essIdeal H` is the preimage `A` of `𝔭'' = ⋂ Σ`, and
  - (a) `thmEssential_a`: `Σ ≠ ∅`, `H ⊆ A`, `JA + AJ ⊆ H`, `J²A = 0 = AJ²`;
  - (b) `thmEssential_b`: `A` is semiprime, `B = R ⧸ A` is a semiprime ring, `A ≠ 0`, and
    `rK B ≤ rK R`, `lK B ≤ lK R` (JC for `B` is then the minimal-counterexample hypothesis that
    proper factor rings satisfy JC: `thmEssential_b_jc`);
  - (c) `thmEssential_c`: `J(B)` contains an element of the image of `J` that is regular in
    `B`, and the image of `J` lies in no minimal prime of `B`;
  - (d) `thmEssential_d`: `B` fails left module JC, witnessed by `M = J²` (the right-module
    statement is the mirror and is not restated);
  - (f) `thmEssential_f`: `A = H` (i.e. `B = R̄`) iff `J̄` is essential in `T`.
  Part (e) (Krull dimension of `B` under (L), via the triangular ring) is not formalized.
-/
import MinimalPrimes
import Goldie
import SemilocalAR
import KdimTools
import SemiprimeKdim
import Bounded

universe u

namespace JacobsonConjecture

open Ideal Submodule MulOpposite nonZeroDivisors

/-! ### Lemma `lem:essential` -/

section Essential

variable {B : Type*} [Ring B]

/-- **Lemma `lem:essential`**, right annihilator: in a semiprime ring an ideal contained in no
minimal prime has zero right annihilator. -/
theorem IsSemiprimeRing.rann_eq_bot_of_not_le (hB : IsSemiprimeRing B) {I : Ideal B}
    [I.IsTwoSided] (hI : ∀ P : Ideal B, IsMinimalPrime P → ¬ I ≤ P) : rann I = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  refine hB.eq_zero_of_forall_isMinimalPrime fun P hP => ?_
  have := hP.1.isTwoSided
  have hIK : I * rann I ≤ P := Submodule.mul_le.mpr fun x hx z hz => by
    rw [mem_rann.mp hz x hx]
    exact P.zero_mem
  exact ((hP.1.mul_le I (rann I) inferInstance inferInstance hIK).resolve_left (hI P hP)) hy

/-- **Lemma `lem:essential`**, left annihilator. -/
theorem IsSemiprimeRing.leftAnn_eq_bot_of_not_le (hB : IsSemiprimeRing B) {I : Ideal B}
    [I.IsTwoSided] (hI : ∀ P : Ideal B, IsMinimalPrime P → ¬ I ≤ P) :
    leftAnn (I : Set B) = ⊥ := by
  rw [hB.leftAnn_eq_rann I]
  exact hB.rann_eq_bot_of_not_le hI

/-- **Lemma `lem:essential`.** Let `B` be semiprime and noetherian on both sides, and `I` a
two-sided ideal contained in no minimal prime. Then `l.ann(I) = r.ann(I) = 0`, `I` is essential
as a left ideal and as a right ideal, and `I` contains a regular element. -/
theorem IsSemiprimeRing.essential_of_not_le_isMinimalPrime [IsNoetherianRing B]
    (hB : IsSemiprimeRing B) {I : Ideal B} [I.IsTwoSided]
    (hI : ∀ P : Ideal B, IsMinimalPrime P → ¬ I ≤ P) :
    rann I = ⊥ ∧ leftAnn (I : Set B) = ⊥ ∧ IsEssential I ∧ IsEssential (opIdeal I) ∧
      ∃ c ∈ I, c ∈ B⁰ := by
  have hr := hB.rann_eq_bot_of_not_le hI
  have hl := hB.leftAnn_eq_bot_of_not_le hI
  refine ⟨hr, hl, ?_, ?_, hB.exists_mem_nonZeroDivisors_of_rann_eq_bot hr⟩
  · refine isEssential_of_rann_eq_bot fun x hx => ?_
    have : x ∈ rann I := mem_rann.mpr hx
    rwa [hr, Submodule.mem_bot] at this
  · refine isEssential_of_rann_eq_bot fun x hx => ?_
    have : x.unop ∈ leftAnn (I : Set B) := mem_leftAnn.mpr fun s hs => by
      have := hx (op s) (mem_opIdeal.mpr hs)
      simpa using congrArg unop this
    rw [hl, Submodule.mem_bot] at this
    exact unop_injective this

/-- In a semiprime left noetherian ring the elements of a minimal prime are zero divisors. -/
theorem IsSemiprimeRing.not_mem_nonZeroDivisors_of_mem [IsNoetherianRing B]
    (hB : IsSemiprimeRing B) {P : Ideal B} (hP : IsMinimalPrime P) {c : B} (hc : c ∈ P) :
    c ∉ B⁰ := by
  intro hreg
  have hK := hP.sInf_ne_le
  obtain ⟨k, hkK, hkP⟩ := IsConcreteLE.not_le_iff_exists.mp hK
  have hk0 : k ≠ 0 := fun h => hkP (h ▸ P.zero_mem)
  have hck : c * k = 0 := hB.eq_zero_of_forall_isMinimalPrime fun Q hQ => by
    by_cases hQP : Q = P
    · subst hQP
      have := hQ.1.isTwoSided
      exact Ideal.mul_mem_right k Q hc
    · exact Ideal.mul_mem_left Q c (Submodule.mem_sInf.mp hkK Q ⟨hQ, hQP⟩)
  exact hk0 ((mem_nonZeroDivisors_iff.mp hreg).1 k hck)

/-- In a semiprime left noetherian ring, an ideal containing a regular element lies in no
minimal prime. -/
theorem IsSemiprimeRing.not_le_isMinimalPrime_of_mem [IsNoetherianRing B]
    (hB : IsSemiprimeRing B) {I : Ideal B} {c : B} (hcI : c ∈ I) (hc : c ∈ B⁰)
    {P : Ideal B} (hP : IsMinimalPrime P) : ¬ I ≤ P :=
  fun h => hB.not_mem_nonZeroDivisors_of_mem hP (h hcI) hc

end Essential

/-! ### Theorem `thm:essential` -/

section ThmEssential

variable {R : Type u} [Ring R] (H : Ideal R) [H.IsTwoSided]

instance ringHomSurjective_quotient_mk_essPrimes : RingHomSurjective (Ideal.Quotient.mk H) :=
  ⟨Ideal.Quotient.mk_surjective⟩

/-- The image `J̄` of `J` in `T = R ⧸ H`. -/
def jbarIdeal : Ideal (R ⧸ H) := Ideal.map (Ideal.Quotient.mk H) (Ring.jacobson R)

instance : (jbarIdeal H).IsTwoSided := by
  unfold jbarIdeal
  infer_instance

/-- `Σ`: the minimal primes of `T = R ⧸ H` not containing `J̄`. -/
def sigmaPrimes : Set (Ideal (R ⧸ H)) := {p | IsMinimalPrime p ∧ ¬ jbarIdeal H ≤ p}

instance : (InfSet.sInf (sigmaPrimes H)).IsTwoSided :=
  isTwoSided_sInf fun p hp => hp.1.1.isTwoSided

/-- `A`: the preimage in `R` of `𝔭'' = ⋂ Σ`. -/
def essIdeal : Ideal R := Ideal.comap (Ideal.Quotient.mk H) (InfSet.sInf (sigmaPrimes H))

instance : (essIdeal H).IsTwoSided := by
  unfold essIdeal
  infer_instance

theorem mem_essIdeal {x : R} :
    x ∈ essIdeal H ↔ Ideal.Quotient.mk H x ∈ InfSet.sInf (sigmaPrimes H) := Iff.rfl

theorem mk_mem_jbarIdeal {j : R} (hj : j ∈ Ring.jacobson R) :
    Ideal.Quotient.mk H j ∈ jbarIdeal H :=
  Ideal.mem_map_of_mem _ hj

/-- `J̄ ∩ 𝔭'' = 0` in the semiprime ring `T`. -/
theorem jbarIdeal_inf_sInf_sigmaPrimes (hsp : IsSemiprimeRing (R ⧸ H)) :
    jbarIdeal H ⊓ InfSet.sInf (sigmaPrimes H) = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hxJ, hxS⟩
  rw [Submodule.mem_bot]
  refine hsp.eq_zero_of_forall_isMinimalPrime fun q hq => ?_
  by_cases hJq : jbarIdeal H ≤ q
  · exact hJq hxJ
  · exact Submodule.mem_sInf.mp hxS q ⟨hq, hJq⟩

variable {H}

/-- **Theorem `thm:essential`(a).** -/
theorem thmEssential_a (hH : H ≠ ⊥) (hHn : ∀ n : ℕ, H ≤ Ring.jacobson R ^ n)
    (hJH : ∀ j ∈ Ring.jacobson R, ∀ h ∈ H, j * h = 0)
    (hHJ : ∀ h ∈ H, ∀ j ∈ Ring.jacobson R, h * j = 0) (hsp : IsSemiprimeRing (R ⧸ H)) :
    (sigmaPrimes H).Nonempty ∧ H ≤ essIdeal H ∧
      (∀ j ∈ Ring.jacobson R, ∀ a ∈ essIdeal H, j * a ∈ H ∧ a * j ∈ H) ∧
      (∀ j₁ ∈ Ring.jacobson R, ∀ j₂ ∈ Ring.jacobson R, ∀ a ∈ essIdeal H,
        j₁ * j₂ * a = 0 ∧ a * j₁ * j₂ = 0) := by
  have hkey := jbarIdeal_inf_sInf_sigmaPrimes H hsp
  have hprod : ∀ j ∈ Ring.jacobson R, ∀ a ∈ essIdeal H, j * a ∈ H ∧ a * j ∈ H := by
    intro j hj a ha
    have hjJ := mk_mem_jbarIdeal H hj
    have haS : Ideal.Quotient.mk H a ∈ InfSet.sInf (sigmaPrimes H) := ha
    constructor
    · have : Ideal.Quotient.mk H (j * a) ∈ jbarIdeal H ⊓ InfSet.sInf (sigmaPrimes H) := by
        rw [map_mul]
        exact ⟨Ideal.mul_mem_right _ _ hjJ, Ideal.mul_mem_left _ _ haS⟩
      rw [hkey, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
      exact this
    · have : Ideal.Quotient.mk H (a * j) ∈ jbarIdeal H ⊓ InfSet.sInf (sigmaPrimes H) := by
        rw [map_mul]
        exact ⟨Ideal.mul_mem_left _ _ hjJ, Ideal.mul_mem_right _ _ haS⟩
      rw [hkey, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
      exact this
  refine ⟨?_, fun x hx => ?_, hprod, fun j₁ hj₁ j₂ hj₂ a ha => ⟨?_, ?_⟩⟩
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    -- then `J̄` lies in every minimal prime, so `J̄ = 0` and `J ⊆ H`
    have hJ0 : jbarIdeal H ≤ ⊥ := by
      rw [← hsp.sInf_isMinimalPrime_eq_bot]
      refine le_sInf fun q hq => ?_
      by_contra hJq
      have : q ∈ sigmaPrimes H := ⟨hq, hJq⟩
      rw [hne] at this
      exact this
    have hJH' : ∀ j ∈ Ring.jacobson R, j ∈ H := fun j hj => by
      have := hJ0 (mk_mem_jbarIdeal H hj)
      rwa [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    apply hH
    rw [eq_bot_iff]
    refine (hHn 2).trans ?_
    rw [Submodule.pow_succ, Submodule.pow_one]
    exact Submodule.mul_le.mpr fun x hx y hy => by
      rw [hJH x hx y (hJH' y hy)]
      exact Submodule.zero_mem _
  · rw [mem_essIdeal, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Submodule.zero_mem _
  · rw [mul_assoc]
    exact hJH j₁ hj₁ _ (hprod j₂ hj₂ a ha).1
  · exact hHJ _ (hprod j₁ hj₁ a ha).2 j₂ hj₂

/-- `𝔭'' = ⋂ Σ` is semiprime. -/
theorem isSemiprimeTwoSided_sInf_sigmaPrimes :
    IsSemiprimeTwoSided (InfSet.sInf (sigmaPrimes H)) :=
  IsSemiprimeTwoSided.sInf fun p hp => hp.1.1.isSemiprimeTwoSided

/-- **Theorem `thm:essential`(b).** `A` is semiprime, `B = R ⧸ A` is a semiprime ring, `A ≠ 0`,
and Krull dimensions do not increase. -/
theorem thmEssential_b (hH : H ≠ ⊥) :
    IsSemiprimeTwoSided (essIdeal H) ∧ IsSemiprimeRing (R ⧸ essIdeal H) ∧ essIdeal H ≠ ⊥ ∧
      rK (R ⧸ essIdeal H) ≤ rK R ∧ lK (R ⧸ essIdeal H) ≤ lK R := by
  have hA : IsSemiprimeTwoSided (essIdeal H) := by
    rw [isSemiprimeTwoSided_iff]
    intro a ha
    have hS := isSemiprimeTwoSided_iff.mp (isSemiprimeTwoSided_sInf_sigmaPrimes (H := H))
    refine hS _ fun r' => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
    have := ha r
    rw [mem_essIdeal, map_mul, map_mul] at this
    exact this
  refine ⟨hA, isSemiprimeRing_quotient hA, fun h => hH ?_, rK_quotient_ring_le _,
    lK_quotient_ring_le _⟩
  rw [eq_bot_iff]
  intro x hx
  have : x ∈ essIdeal H := by
    rw [mem_essIdeal, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Submodule.zero_mem _
  rwa [h] at this

/-- **Theorem `thm:essential`(b)**, JC: if every proper factor ring of `R` satisfies JC (the
minimal-counterexample property, `prop:min`(d)), so does `B = R ⧸ A`. -/
theorem thmEssential_b_jc (hH : H ≠ ⊥)
    (hfac : ∀ A : Ideal R, ∀ _ : A.IsTwoSided, A ≠ ⊥ → jOmega (R ⧸ A) = ⊥) :
    jOmega (R ⧸ essIdeal H) = ⊥ :=
  hfac _ inferInstance (thmEssential_b hH).2.2.1

/-- **Theorem `thm:essential`(c).** The image of `J` in `B = R ⧸ A` has zero right annihilator,
so `J(B)` contains an element of the image of `J` that is regular in `B`; and the image of `J`
lies in no minimal prime of `B`. -/
theorem thmEssential_c [IsNoetherianRing R] (hH : H ≠ ⊥) :
    (∃ c ∈ Ring.jacobson R, Ideal.Quotient.mk (essIdeal H) c ∈ (R ⧸ essIdeal H)⁰ ∧
      Ideal.Quotient.mk (essIdeal H) c ∈ Ring.jacobson (R ⧸ essIdeal H)) ∧
    ∀ q : Ideal (R ⧸ essIdeal H), IsMinimalPrime q →
      ¬ Ideal.map (Ideal.Quotient.mk (essIdeal H)) (Ring.jacobson R) ≤ q := by
  let A := essIdeal H
  let f : R →+* R ⧸ A := Ideal.Quotient.mk A
  have : RingHomSurjective f := ⟨Ideal.Quotient.mk_surjective⟩
  have : IsNoetherianRing (R ⧸ A) := isNoetherianRing_quotient_of A
  have hspB : IsSemiprimeRing (R ⧸ A) := (thmEssential_b hH).2.1
  let JB : Ideal (R ⧸ A) := Ideal.map f (Ring.jacobson R)
  have hrann : rann JB = ⊥ := by
    rw [eq_bot_iff]
    intro y' hy'
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
    rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    -- `J y ⊆ A`
    have hJy : ∀ j ∈ Ring.jacobson R, j * y ∈ A := fun j hj => by
      have := mem_rann.mp hy' (f j) (Ideal.mem_map_of_mem _ hj)
      rwa [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at this
    refine Submodule.mem_sInf.mpr fun p hp => ?_
    have := hp.1.1.isTwoSided
    obtain ⟨j, hj, hjp⟩ : ∃ j ∈ Ring.jacobson R, Ideal.Quotient.mk H j ∉ p := by
      by_contra hcon
      push Not at hcon
      exact hp.2 (Ideal.map_le_iff_le_comap.mpr fun j hj => hcon j hj)
    refine ((isPrimeTwoSided_iff.mp hp.1.1).2 _ _ fun r' => ?_).resolve_left hjp
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
    have := hJy (j * r) (Ideal.mul_mem_right r _ hj)
    rw [mem_essIdeal] at this
    rw [← map_mul, ← map_mul]
    exact Submodule.mem_sInf.mp this p hp
  obtain ⟨c', hc'J, hc'⟩ := hspB.exists_mem_nonZeroDivisors_of_rann_eq_bot hrann
  obtain ⟨c, hc, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hc'J
  refine ⟨⟨c, hc, hc', ?_⟩, fun q hq hJq => ?_⟩
  · have := jacobson_pow_le_comap f 1 (by rw [Submodule.pow_one]; exact hc)
    rw [Ideal.mem_comap, Submodule.pow_one] at this
    exact this
  · exact hspB.not_mem_nonZeroDivisors_of_mem hq (hJq hc'J) hc'

/-- **Theorem `thm:essential`(d)**, left modules: `B = R ⧸ A` fails left module JC, witnessed
by the left `B`-module `M = J²` (`A J² = 0`), which contains `H ⊆ ⋂ₙ J(B)ⁿ M`. -/
theorem thmEssential_d [IsNoetherianRing R] (hH : H ≠ ⊥)
    (hHn : ∀ n : ℕ, H ≤ Ring.jacobson R ^ n)
    (hJH : ∀ j ∈ Ring.jacobson R, ∀ h ∈ H, j * h = 0)
    (hHJ : ∀ h ∈ H, ∀ j ∈ Ring.jacobson R, h * j = 0) (hsp : IsSemiprimeRing (R ⧸ H)) :
    ¬ LeftModuleJC (R ⧸ essIdeal H) := by
  intro hJC
  let A := essIdeal H
  let J := Ring.jacobson R
  let M := ↥(J ^ 2)
  have hJ2 : J ^ 2 = J * J := by rw [Submodule.pow_succ, Submodule.pow_one]
  have ha := (thmEssential_a hH hHn hJH hHJ hsp).2.2.2
  have hM : Module.IsTorsionBySet R M (A : Set R) := by
    intro x a
    apply Subtype.ext
    show (a : R) * (x : R) = 0
    have hx : (x : R) ∈ J * J := hJ2 ▸ x.2
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro j₁ hj₁ j₂ hj₂
      rw [← mul_assoc]
      exact (ha j₁ hj₁ j₂ hj₂ a a.2).2
    · intro y z hy hz
      rw [mul_add, hy, hz, add_zero]
  let _ : Module (R ⧸ A) M := hM.module
  have : IsScalarTower R (R ⧸ A) M := hM.isScalarTower
  have : Module.Finite R M := Module.IsNoetherian.finite R M
  have : Module.Finite (R ⧸ A) M := Module.Finite.of_restrictScalars_finite R (R ⧸ A) M
  have h0 := hJC M inferInstance
  obtain ⟨h, hh, hh0⟩ := (Submodule.ne_bot_iff H).1 hH
  let f : R →+* R ⧸ A := Ideal.Quotient.mk A
  have : RingHomSurjective f := ⟨Ideal.Quotient.mk_surjective⟩
  -- every element of `Jⁿ J²` lies in `J(B)ⁿ M`
  have claim : ∀ n : ℕ, ∀ x ∈ J ^ n * J ^ 2, ∃ hx : x ∈ J ^ 2,
      (⟨x, hx⟩ : M) ∈ Ring.jacobson (R ⧸ A) ^ n • (⊤ : Submodule (R ⧸ A) M) := by
    intro n x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha y hy
      refine ⟨Ideal.mul_mem_left _ a hy, ?_⟩
      have heq : (⟨a * y, Ideal.mul_mem_left _ a hy⟩ : M) = f a • (⟨y, hy⟩ : M) := by
        rw [Module.IsTorsionBySet.mk_smul]
        rfl
      rw [heq]
      exact Submodule.smul_mem_smul (jacobson_pow_le_comap f n ha) Submodule.mem_top
    · rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      refine ⟨add_mem hx hy, ?_⟩
      have heq : (⟨x + y, add_mem hx hy⟩ : M) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [heq]
      exact add_mem hx' hy'
  have hmem : ∀ n : ℕ, ∃ hx : h ∈ J ^ 2,
      (⟨h, hx⟩ : M) ∈ Ring.jacobson (R ⧸ A) ^ n • (⊤ : Submodule (R ⧸ A) M) := fun n =>
    claim n h (by rw [← Ideal.IsTwoSided.pow_add]; exact hHn (n + 2) hh)
  obtain ⟨hx2, -⟩ := hmem 0
  have : (⟨h, hx2⟩ : M) ∈ ⨅ n : ℕ, Ring.jacobson (R ⧸ A) ^ n • (⊤ : Submodule (R ⧸ A) M) :=
    Submodule.mem_iInf _ |>.mpr fun n => by
      obtain ⟨_, hn⟩ := hmem n
      exact hn
  rw [h0, Submodule.mem_bot] at this
  exact hh0 (congrArg Subtype.val this)

/-- **Theorem `thm:essential`(f)**: `B = R̄` (i.e. `A = H`) iff `J̄` is essential in `T = R̄`
(as a left ideal). -/
theorem thmEssential_f [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hsp : IsSemiprimeRing (R ⧸ H)) : essIdeal H = H ↔ IsEssential (jbarIdeal H) := by
  have : IsNoetherianRing (R ⧸ H) := isNoetherianRing_quotient_of H
  have : IsNoetherianRing (R ⧸ H)ᵐᵒᵖ := isNoetherianRing_quotient_op_of H
  constructor
  · intro hA
    have hS : InfSet.sInf (sigmaPrimes H) = ⊥ := by
      rw [eq_bot_iff]
      intro x' hx'
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x'
      have : x ∈ essIdeal H := hx'
      rw [hA] at this
      rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
      exact this
    refine (hsp.essential_of_not_le_isMinimalPrime fun q hq hJq => ?_).2.2.1
    obtain ⟨p, hp, hpq⟩ := hq.1.exists_le_of_sInf_minimal_le (s := sigmaPrimes H)
      (fun p hp => hp.1) (by rw [hS]; exact bot_le)
    have := hq.eq_of_le hp.1.1 hpq
    exact hp.2 (this ▸ hJq)
  · intro hess
    have hall : ∀ q : Ideal (R ⧸ H), IsMinimalPrime q → ¬ jbarIdeal H ≤ q := by
      intro q hq hJq
      have hK := hq.sInf_ne_le
      apply hK
      have hdisj : Disjoint (jbarIdeal H) (InfSet.sInf {Q : Ideal (R ⧸ H) | IsMinimalPrime Q ∧ Q ≠ q}) := by
        rw [disjoint_iff, eq_bot_iff]
        rintro x ⟨hxJ, hxK⟩
        rw [Submodule.mem_bot]
        refine hsp.eq_zero_of_forall_isMinimalPrime fun Q hQ => ?_
        by_cases hQq : Q = q
        · exact hQq ▸ hJq hxJ
        · exact Submodule.mem_sInf.mp hxK Q ⟨hQ, hQq⟩
      rw [hess.eq_bot_of_disjoint hdisj]
      exact bot_le
    have hS : sigmaPrimes H = {p | IsMinimalPrime p} := by
      ext p
      exact ⟨fun hp => hp.1, fun hp => ⟨hp, hall p hp⟩⟩
    rw [essIdeal, hS, hsp.sInf_isMinimalPrime_eq_bot, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]

end ThmEssential

end JacobsonConjecture
