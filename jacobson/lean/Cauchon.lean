/-
Copyright: see repository README.

# Cauchon's theorem: left FBN noetherian rings satisfy Gabriel's condition (H)

Left modules throughout (the paper's right-handed statements are the mirrors, via `Rᵐᵒᵖ`).
Reuses `relAnn`, `annSub`, `IsAffiliatedPrime`, `exists_isAffiliatedPrime` from `Links.lean`.

* `exists_finset_forall_eq_zero` (finite cogeneration): for `S` right noetherian and `X` f.g.,
  any family of `R`-linear maps `X → Sⁿ` has a finite subfamily with the same common kernel
  (ACC on the right `S`-submodule of `(Sⁿ)ᵏ` spanned by the values on generators).
* `exists_affiliatedSeries`: affiliated prime series `B = N₀ < ⋯ < N_k = M` of a noetherian module.
* `IsPrimeRing.exists_ne_zero_smul_eq_zero_of_torsion`: over a prime left bounded left noetherian
  ring, a f.g. torsion module has nonzero annihilator; `IsSemiprimeRing.isFinitelyAnnihilated_of_torsionFree`:
  f.g. torsion-free modules over semiprime noetherian rings are finitely annihilated.
* `exists_affiliated_layer_embedding`: over a left FBN ring the affiliated layer
  `ann_{M/B}(P)/B` is torsion-free over `R ⧸ P`, hence embeds in `(R ⧸ P)ⁿ`.
* **`IsLeftFBN.isFinitelyAnnihilated`, `IsLeftFBN.gabrielH`** (Cauchon's theorem: left FBN,
  noetherian on both sides ⇒ (H)), proved by noetherian induction gluing along the affiliated
  series (`IsLeftFBN.exists_finset_relAnn`); consequences `IsLeftFBN.leftModuleJC`,
  **`IsLeftFBN.jOmega_eq_bot`** (JC for FBN rings).
* Right form: `IsRightFBN.isLeftFBN_op` (via `opQuotientEquiv : Tᵐᵒᵖ ⧸ Q ≃+* (T ⧸ unopIdeal Q)ᵐᵒᵖ`
  and `IsLeftBounded.of_ringEquiv`), `IsRightFBN.gabrielH_op`, `IsRightFBN.jOmega_eq_bot`.
* `cor:semilocalS`(b),(c) without the Cauchon hypothesis: `semilocalS_b_uncond`,
  `semilocalS_b_left_uncond`, `semilocalS_b_of_gabrielH_uncond`, `semilocalS_c_uncond`.
-/
import FBN
import Links
import TorsionFreeEmbed
import Closers

universe u v w

namespace JacobsonConjecture

open Submodule Function MulOpposite

set_option linter.style.haveILetI false

section Cogeneration

variable {R : Type u} [Ring R]

/-- **Finite cogeneration into a right noetherian ring.** Let `S` be a right noetherian ring which
is also a left `R`-module with `r • (s * t) = (r • s) * t`, and `X` a finitely generated left
`R`-module. For every family of `R`-linear maps `ψ i : X → Sⁿ`, finitely many of them have the
same common kernel as the whole family. -/
theorem exists_finset_forall_eq_zero {S : Type v} [Ring S] [IsNoetherianRing Sᵐᵒᵖ] [Module R S]
    (hS : ∀ (r : R) (s t : S), r • (s * t) = (r • s) * t)
    {X : Type w} [AddCommGroup X] [Module R X] [Module.Finite R X] {n : ℕ}
    {ι : Type*} (ψ : ι → X →ₗ[R] (Fin n → S)) :
    ∃ E : Finset ι, ∀ x : X, (∀ i ∈ E, ψ i x = 0) → ∀ i, ψ i x = 0 := by
  classical
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R X
  let g : Fin k → X := fun a => f fun b => if a = b then 1 else 0
  have hfg : ∀ c : Fin k → R, f c = ∑ a, c a • g a := fun c => LinearMap.pi_apply_eq_sum_univ f c
  let vec : ι → (Fin k → Fin n → Sᵐᵒᵖ) := fun i a l => op (ψ i (g a) l)
  let 𝒮 : Set (Submodule Sᵐᵒᵖ (Fin k → Fin n → Sᵐᵒᵖ)) :=
    {N | ∃ E : Finset ι, N = span Sᵐᵒᵖ (vec '' (E : Set ι))}
  obtain ⟨N, ⟨E, rfl⟩, hmax⟩ :=
    (wellFounded_gt (α := Submodule Sᵐᵒᵖ (Fin k → Fin n → Sᵐᵒᵖ))).has_min 𝒮 ⟨⊥, ∅, by simp⟩
  refine ⟨E, fun x hx i => ?_⟩
  -- `vec i` lies in the span of `vec '' E`
  have hi : vec i ∈ span Sᵐᵒᵖ (vec '' (E : Set ι)) := by
    by_contra hne
    refine hmax _ ⟨insert i E, rfl⟩ (lt_of_le_of_ne (span_mono ?_) fun h => hne ?_)
    · rw [Finset.coe_insert]
      exact Set.image_mono (Set.subset_insert _ _)
    · rw [h]
      exact subset_span ⟨i, by simp, rfl⟩
  obtain ⟨E₀, hE₀, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun Sᵐᵒᵖ).1 hi
  obtain ⟨x', rfl⟩ := hf x
  have hcomp : ∀ a l, ψ i (g a) l = ∑ j : (E₀ : Set ι), ψ j (g a) l * (c j).unop := by
    intro a l
    apply MulOpposite.op_injective
    rw [Finset.op_sum]
    change vec i a l = _
    rw [← hc, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [vec, smul_eq_mul]
  funext l
  rw [Pi.zero_apply, hfg, map_sum, Finset.sum_apply]
  simp_rw [map_smul, Pi.smul_apply, hcomp, Finset.smul_sum, hS]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_mul]
  have hj := congrFun (hx j (hE₀ j.2)) l
  rw [hfg, map_sum, Finset.sum_apply] at hj
  simp_rw [map_smul, Pi.smul_apply] at hj
  rw [hj, Pi.zero_apply, zero_mul]

/-- The left `R`-action on `R ⧸ P` is left multiplication by the image. -/
theorem quotient_smul_eq_mk_mul (P : Ideal R) [P.IsTwoSided] (r : R) (x : R ⧸ P) :
    r • x = Ideal.Quotient.mk P r * x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul]
  rfl

theorem quotient_smul_mul (P : Ideal R) [P.IsTwoSided] (r : R) (s t : R ⧸ P) :
    r • (s * t) = (r • s) * t := by
  rw [quotient_smul_eq_mk_mul, quotient_smul_eq_mk_mul, mul_assoc]

end Cogeneration

section Layer

/-- In a left bounded left noetherian ring, an element of a module killed by a regular element
is killed by `I · S` for a nonzero two-sided ideal `I`. -/
theorem IsLeftBounded.exists_ideal_smul_eq_zero {S : Type u} [Ring S] [IsNoetherianRing S]
    (hB : IsLeftBounded S) {N : Type v} [AddCommGroup N] [Module S N] {c : S}
    (hc : c ∈ nonZeroDivisors S) {y : N} (hy : c • y = 0) :
    ∃ I : Ideal S, I.IsTwoSided ∧ I ≠ ⊥ ∧ ∀ a ∈ I, ∀ s : S, (a * s) • y = 0 := by
  let E : Ideal S := LinearMap.ker (LinearMap.toSpanSingleton S N y)
  have hcE : c ∈ E := by simpa [E] using hy
  obtain ⟨I, hI2, hI0, hIE⟩ := hB E (isEssential_of_mem_nonZeroDivisors hcE hc)
  refine ⟨I, hI2, hI0, fun a ha s => ?_⟩
  have : a * s ∈ E := hIE (hI2.mul_mem_of_left s ha)
  simpa [E] using this

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- **The affiliated layer embeds in a free module over the prime factor.** Let `R` be noetherian
on both sides, `B ≤ M` (with `M` noetherian), and `P` an affiliated prime of `M/B` with `R ⧸ P`
left bounded. Then the affiliated submodule `annSub P B / B = ann_{M/B}(P)` is torsion-free over
`R ⧸ P` (boundedness), hence embeds in `(R ⧸ P)ⁿ` (`exists_injective_free_of_torsionFree`):
there is an `R`-linear `θ : annSub P B → (R ⧸ P)ⁿ` with kernel exactly `B`. -/
theorem exists_affiliated_layer_embedding [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    [IsNoetherian R M] {P : Ideal R} [P.IsTwoSided] (hBdd : IsLeftBounded (R ⧸ P))
    {B : Submodule R M} (hP : IsAffiliatedPrime P B ⊤) :
    ∃ (n : ℕ) (θ : annSub P B →ₗ[R] (Fin n → R ⧸ P)), ∀ m, θ m = 0 ↔ (m : M) ∈ B := by
  have hPp : IsPrimeTwoSided P := isPrimeTwoSided_of_isAffiliatedPrime hP
  have hprime : IsPrimeRing (R ⧸ P) := isPrimeRing_quotient hPp
  set B' := annSub P B
  have hBB' : B ≤ B' := fun b hb p _ => B.smul_mem p hb
  let B0 : Submodule R B' := B.comap B'.subtype
  have hB0 : ∀ m : B', m ∈ B0 ↔ (m : M) ∈ B := fun _ => Iff.rfl
  let N := B' ⧸ B0
  have hTors : Module.IsTorsionBySet R N (P : Set R) := by
    intro y p
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective B0 y
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hB0]
    exact m.2 p p.2
  letI : Module (R ⧸ P) N := hTors.module
  have hcompat : ∀ (s : R) (y : N), Ideal.Quotient.mk P s • y = s • y := fun _ _ => rfl
  haveI : IsNoetherian (R ⧸ P) N :=
    (isNoetherian_iff_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
      hcompat).mpr inferInstance
  -- torsion-freeness over `R ⧸ P`
  have htf : ∀ c ∈ nonZeroDivisors (R ⧸ P), ∀ y : N, c • y = 0 → y = 0 := by
    intro c hc y hy
    by_contra hy0
    obtain ⟨I, hI2, hI0, hI⟩ := hBdd.exists_ideal_smul_eq_zero hc hy
    obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective B0 y
    have hmB : m ∉ B := fun h => hy0 ((Submodule.Quotient.mk_eq_zero _).2 h)
    set Y := span R {m} ⊔ B
    have hBY : B < Y := lt_of_le_of_ne le_sup_right fun h =>
      hmB (h ▸ mem_sup_left (mem_span_singleton_self m))
    have hY : Y ≤ annSub P B ⊓ ⊤ :=
      le_inf (sup_le ((span_singleton_le_iff_mem _ _).2 hm) hBB') le_top
    have hrel := hP.relAnn_eq hBY hY
    have hx : x ∈ relAnn B Y := by
      refine mem_relAnn_span_sup.2 ⟨fun s => ?_, fun z hz => B.smul_mem x hz⟩
      have h1 := hI _ haI (Ideal.Quotient.mk P s)
      rw [← map_mul, hcompat, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero] at h1
      exact h1
    rw [hrel] at hx
    exact ha0 (Ideal.Quotient.eq_zero_iff_mem.2 hx)
  obtain ⟨n, φ, hφ⟩ :=
    exists_injective_free_of_torsionFree hprime.isSemiprimeRing (M := N) htf
  let θ : B' →ₗ[R] (Fin n → R ⧸ P) :=
    { toFun := fun m => φ (B0.mkQ m)
      map_add' := fun a b => by simp
      map_smul' := fun r m => by
        rw [map_smul, ← hcompat, map_smul, RingHom.id_apply]
        funext l
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [quotient_smul_eq_mk_mul] }
  refine ⟨n, θ, fun m => ?_⟩
  change φ (B0.mkQ m) = 0 ↔ _
  rw [← hB0, ← map_zero φ, hφ.eq_iff, ← LinearMap.mem_ker, Submodule.ker_mkQ]

end Layer

section PrimeSeries

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- **Affiliated (prime) series** (GW Ch. 3 / Ch. 8, left modules). Over a left noetherian ring,
for a noetherian module `M` and any submodule `B`, there is a chain
`B = N₀ < N₁ < ⋯ < N_k = M` such that each `Pᵢ` is a prime affiliated to `M/Nᵢ`, the layer
`Nᵢ₊₁ = ann_{M/Nᵢ}(Pᵢ)` is the affiliated submodule, and every nonzero submodule of the layer
`Nᵢ₊₁/Nᵢ` has annihilator exactly `Pᵢ` (the layers are prime modules over `R ⧸ Pᵢ`). -/
theorem exists_affiliatedSeries [IsNoetherianRing R] [IsNoetherian R M] (B : Submodule R M) :
    ∃ (k : ℕ) (N : ℕ → Submodule R M) (P : ℕ → Ideal R), N 0 = B ∧ N k = ⊤ ∧
      ∀ i < k, N i < N (i + 1) ∧ IsPrimeTwoSided (P i) ∧ IsAffiliatedPrime (P i) (N i) ⊤ ∧
        (∀ X, N i < X → X ≤ N (i + 1) → relAnn (N i) X = P i) ∧
        relAnn (N i) (N (i + 1)) = P i := by
  induction B using (wellFounded_gt (α := Submodule R M)).induction with
  | _ B ih =>
  rcases eq_or_lt_of_le (le_top : B ≤ ⊤) with hB | hB
  · exact ⟨0, fun _ => B, fun _ => ⊤, rfl, hB, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  obtain ⟨P, hP⟩ := exists_isAffiliatedPrime hB
  obtain ⟨⟨X₀, h1, h2, rfl⟩, h3⟩ := hP
  have hP : IsAffiliatedPrime (relAnn B X₀) B ⊤ := ⟨⟨X₀, h1, h2, rfl⟩, h3⟩
  set P := relAnn B X₀
  have hBB' : B < annSub P B := by simpa using hP.lt_annSub
  have hlayer : ∀ X, B < X → X ≤ annSub P B → relAnn B X = P := fun X hX hX' =>
    hP.relAnn_eq hX (le_inf hX' le_top)
  obtain ⟨k, N, Q, hN0, hNk, hN⟩ := ih _ hBB'
  refine ⟨k + 1, fun i => Nat.casesOn i B N, fun i => Nat.casesOn i P Q, rfl, hNk,
    fun i hi => ?_⟩
  cases i with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show B < N 0
      rw [hN0]
      exact hBB'
    · show IsPrimeTwoSided P
      exact isPrimeTwoSided_of_isAffiliatedPrime hP
    · exact hP
    · intro X hX hX'
      change X ≤ N 0 at hX'
      rw [hN0] at hX'
      exact hlayer X hX hX'
    · show relAnn B (N 0) = P
      rw [hN0]
      exact hlayer _ hBB' le_rfl
  | succ i => exact hN i (by omega)

end PrimeSeries

section PrimeBounded

variable {S : Type u} [Ring S]

/-- **Over a prime left bounded left noetherian ring, a finitely generated torsion module has
nonzero annihilator** (every element is killed by a regular element). -/
theorem IsPrimeRing.exists_ne_zero_smul_eq_zero_of_torsion [IsNoetherianRing S]
    (hS : IsPrimeRing S) (hB : IsLeftBounded S) {N : Type v} [AddCommGroup N] [Module S N]
    [Module.Finite S N] (htor : ∀ y : N, ∃ c ∈ nonZeroDivisors S, c • y = 0) :
    ∃ a : S, a ≠ 0 ∧ ∀ y : N, a • y = 0 := by
  classical
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' S N
  let g : Fin k → N := fun i => f fun j => if i = j then 1 else 0
  have hfg : ∀ c : Fin k → S, f c = ∑ i, c i • g i := fun c => LinearMap.pi_apply_eq_sum_univ f c
  have hI : ∀ i, ∃ I : Ideal S, I.IsTwoSided ∧ I ≠ ⊥ ∧ ∀ a ∈ I, ∀ s : S, (a * s) • g i = 0 :=
    fun i => by
      obtain ⟨c, hc, hcy⟩ := htor (g i)
      exact hB.exists_ideal_smul_eq_zero hc hcy
  choose I hI2 hI0 hIk using hI
  obtain ⟨a, ha0, ha⟩ := hS.exists_ne_zero_forall_mem Finset.univ I hI2 hI0
  refine ⟨a, ha0, fun y => ?_⟩
  obtain ⟨c, rfl⟩ := hf y
  rw [hfg, Finset.smul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_smul]
  exact hIk i a (ha i (Finset.mem_univ _)) (c i)

/-- A module embedding in a free module of finite rank over a right noetherian ring is finitely
annihilated. -/
theorem isFinitelyAnnihilated_of_injective [IsNoetherianRing Sᵐᵒᵖ] {N : Type v} [AddCommGroup N]
    [Module S N] {n : ℕ} (φ : N →ₗ[S] (Fin n → S)) (hφ : Function.Injective φ) :
    IsFinitelyAnnihilated S N := by
  classical
  let ψ : N → S →ₗ[S] (Fin n → S) := fun y => φ.comp (LinearMap.toSpanSingleton S N y)
  obtain ⟨E, hE⟩ := exists_finset_forall_eq_zero (R := S) (S := S)
    (fun r s t => by rw [smul_eq_mul, smul_eq_mul, mul_assoc]) ψ
  have hψ : ∀ y (r : S), ψ y r = 0 ↔ r • y = 0 := fun y r => by
    simp only [ψ, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply]
    rw [← map_zero φ, hφ.eq_iff]
  refine ⟨E.card, fun i => (E.equivFin.symm i : N), fun r hr x => ?_⟩
  refine (hψ x r).1 (hE r (fun y hy => (hψ y r).2 ?_) x)
  simpa using hr (E.equivFin ⟨y, hy⟩)

/-- **Over a semiprime ring noetherian on both sides, a finitely generated torsion-free module
is finitely annihilated** (it embeds in `Sⁿ`, `exists_injective_free_of_torsionFree`). -/
theorem IsSemiprimeRing.isFinitelyAnnihilated_of_torsionFree (hS : IsSemiprimeRing S)
    [IsNoetherianRing S] [IsNoetherianRing Sᵐᵒᵖ] {N : Type v} [AddCommGroup N] [Module S N]
    [Module.Finite S N] (htf : ∀ c ∈ nonZeroDivisors S, ∀ y : N, c • y = 0 → y = 0) :
    IsFinitelyAnnihilated S N := by
  obtain ⟨n, φ, hφ⟩ := exists_injective_free_of_torsionFree hS htf
  exact isFinitelyAnnihilated_of_injective φ hφ

end PrimeBounded

section Main

variable {R : Type u} [Ring R]

/-- **Cauchon's theorem, relative form.** Let `R` be left FBN and noetherian on both sides, and
`M` a noetherian left module. For every submodule `B`, the subquotient `M/B` is finitely
annihilated: finitely many elements `g ∈ G` satisfy `{r | r G ⊆ B} = {r | r M ⊆ B}`.

Proof: noetherian induction on `B` (downwards). For `B < M`, take an affiliated prime `P` of
`M/B` and the affiliated submodule `B' = ann_{M/B}(P) > B`; by induction `M/B'` is finitely
annihilated by `G`. On the left ideal `X = {r | r G ⊆ B}` each `a ∈ M` gives an `R`-linear map
`r ↦ θ(r a) : X → (R ⧸ P)ⁿ` (`θ` the layer embedding, `exists_affiliated_layer_embedding`), whose
kernel is `{r ∈ X | r a ∈ B}`; finitely many of these maps have the common kernel of all of them
(`exists_finset_forall_eq_zero`, `R ⧸ P` right noetherian). -/
theorem IsLeftFBN.exists_finset_relAnn [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hFBN : IsLeftFBN R) {M : Type v} [AddCommGroup M] [Module R M] [IsNoetherian R M]
    (B : Submodule R M) :
    ∃ G : Finset M, ∀ r : R, (∀ g ∈ G, r • g ∈ B) → ∀ m : M, r • m ∈ B := by
  classical
  induction B using (wellFounded_gt (α := Submodule R M)).induction with
  | _ B ih =>
  rcases eq_or_lt_of_le (le_top : B ≤ ⊤) with hB | hB
  · exact ⟨∅, fun r _ m => hB ▸ mem_top⟩
  obtain ⟨P, hP⟩ := exists_isAffiliatedPrime hB
  obtain ⟨⟨X₀, h1, h2, rfl⟩, h3⟩ := hP
  have hP : IsAffiliatedPrime (relAnn B X₀) B ⊤ := ⟨⟨X₀, h1, h2, rfl⟩, h3⟩
  set P := relAnn B X₀
  have hPp : IsPrimeTwoSided P := isPrimeTwoSided_of_isAffiliatedPrime hP
  have hBB' : B < annSub P B := by simpa using hP.lt_annSub
  obtain ⟨G, hG⟩ := ih _ hBB'
  obtain ⟨n, θ, hθ⟩ := exists_affiliated_layer_embedding (hFBN P hPp) hP
  let X : Ideal R := ⨅ g ∈ G, B.comap (LinearMap.toSpanSingleton R M g)
  have hX : ∀ r : R, r ∈ X ↔ ∀ g ∈ G, r • g ∈ B := fun r => by simp [X]
  have hXB' : ∀ r : X, ∀ a : M, (r : R) • a ∈ annSub P B := fun r a =>
    hG r (fun g hg => hBB'.le (((hX r).1 r.2) g hg)) a
  let ψ : M → X →ₗ[R] (Fin n → R ⧸ P) := fun a =>
    { toFun := fun r => θ ⟨(r : R) • a, hXB' r a⟩
      map_add' := fun r s => by
        rw [← map_add]
        congr 1
        ext
        simp [add_smul]
      map_smul' := fun t r => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        ext
        simp [mul_smul] }
  have hψ : ∀ a (r : X), ψ a r = 0 ↔ (r : R) • a ∈ B := fun a r => hθ _
  obtain ⟨E, hE⟩ := exists_finset_forall_eq_zero (quotient_smul_mul P) ψ
  refine ⟨G ∪ E, fun r hr m => ?_⟩
  have hrX : r ∈ X := (hX r).2 fun g hg => hr g (Finset.mem_union_left _ hg)
  exact (hψ m ⟨r, hrX⟩).1 (hE ⟨r, hrX⟩ (fun a ha => (hψ a _).2 (hr a (Finset.mem_union_right _ ha))) m)

/-- **Cauchon's theorem** (left form): over a left FBN ring noetherian on both sides, every
finitely generated left module `M` is finitely annihilated: there are `w₁, …, w_t ∈ M` with
`ann M = ⋂ ann wᵢ`. -/
theorem IsLeftFBN.isFinitelyAnnihilated [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hFBN : IsLeftFBN R) (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsFinitelyAnnihilated R M := by
  classical
  obtain ⟨G, hG⟩ := hFBN.exists_finset_relAnn (M := M) ⊥
  refine ⟨G.card, fun i => (G.equivFin.symm i : M), fun r hr x => ?_⟩
  have := hG r (fun g hg => by simpa using hr (G.equivFin ⟨g, hg⟩)) x
  simpa using this

/-- **Cauchon's theorem**: left FBN rings noetherian on both sides satisfy Gabriel's
condition (H). -/
theorem IsLeftFBN.gabrielH [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (hFBN : IsLeftFBN R) :
    GabrielH R :=
  fun M _ _ _ => hFBN.isFinitelyAnnihilated M

theorem IsLeftFBN.gabrielHsi [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (hFBN : IsLeftFBN R) :
    GabrielHsi R :=
  hFBN.gabrielH.gabrielHsi

/-- **Jategaonkar's module JC for FBN rings**: a left FBN ring noetherian on both sides satisfies
left module JC. -/
theorem IsLeftFBN.leftModuleJC [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (hFBN : IsLeftFBN R) :
    LeftModuleJC R :=
  leftModuleJC_of_gabrielH hFBN.gabrielH

/-- **Jacobson's conjecture for left FBN rings** (Jategaonkar, Cauchon): a left FBN ring
noetherian on both sides has `⋂ₙ Jⁿ = 0`. -/
theorem IsLeftFBN.jOmega_eq_bot [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (hFBN : IsLeftFBN R) :
    jOmega R = ⊥ :=
  jOmega_eq_bot_of_gabrielH hFBN.gabrielH

/-- **Jategaonkar's theorem** (left form): over a left FBN ring noetherian on both sides, a
finitely generated module with essential socle (e.g. a f.g. essential extension of a simple module)
is artinian and killed by a power of `J` (via `finann`). -/
theorem IsLeftFBN.isArtinian_of_isEssential_soc [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hFBN : IsLeftFBN R) {W : Type u} [AddCommGroup W] [Module R W] [Module.Finite R W]
    (hW : IsEssential (soc R W)) :
    IsArtinian R W ∧ ∃ k : ℕ, Ring.jacobson R ^ k • (⊤ : Submodule R W) = ⊥ :=
  finann hW (hFBN.isFinitelyAnnihilated W)

end Main

section Op

/-- Left boundedness is invariant under ring isomorphisms. -/
theorem IsLeftBounded.of_ringEquiv {A : Type u} {B : Type v} [Ring A] [Ring B] (e : A ≃+* B)
    (h : IsLeftBounded A) : IsLeftBounded B := by
  intro E hE
  have hE' : IsEssential (E.comap e) := by
    intro L hL
    have hL' : Disjoint E (Ideal.comap e.symm L) := by
      rw [Submodule.disjoint_def]
      intro x hxE hxL
      have h1 : e.symm x ∈ Ideal.comap e E := by
        rw [Ideal.mem_comap, RingEquiv.apply_symm_apply]
        exact hxE
      have h2 := Submodule.disjoint_def.1 hL _ h1 hxL
      simpa using congrArg e h2
    have h3 := hE _ hL'
    rw [eq_bot_iff]
    intro y hy
    have : e y ∈ Ideal.comap e.symm L := by simpa [Ideal.mem_comap] using hy
    rw [h3, Submodule.mem_bot] at this
    simpa using congrArg e.symm this
  obtain ⟨I, hI2, hI0, hIE⟩ := h _ hE'
  refine ⟨Ideal.comap e.symm I, ⟨fun b hx => ?_⟩, ?_, fun x hx => ?_⟩
  · rw [Ideal.mem_comap, map_mul]
    exact hI2.mul_mem_of_left _ hx
  · intro hbot
    apply hI0
    rw [eq_bot_iff]
    intro y hy
    have : e y ∈ Ideal.comap e.symm I := by simpa [Ideal.mem_comap] using hy
    rw [hbot, Submodule.mem_bot] at this
    simpa using congrArg e.symm this
  · have := hIE (Ideal.mem_comap.1 hx)
    rwa [Ideal.mem_comap, RingEquiv.apply_symm_apply] at this

variable {T : Type u} [Ring T]

/-- For a two-sided ideal `Q` of `Tᵐᵒᵖ` (i.e. a two-sided ideal of `T` seen as a right ideal),
`Tᵐᵒᵖ ⧸ Q ≃ (T ⧸ unopIdeal Q)ᵐᵒᵖ`. -/
noncomputable def opQuotientEquiv (Q : Ideal Tᵐᵒᵖ) [Q.IsTwoSided] :
    Tᵐᵒᵖ ⧸ Q ≃+* (T ⧸ unopIdeal Q)ᵐᵒᵖ :=
  let f : Tᵐᵒᵖ →+* (T ⧸ unopIdeal Q)ᵐᵒᵖ := RingHom.op (Ideal.Quotient.mk (unopIdeal Q))
  have hf : Function.Surjective f := fun y => by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y.unop
    exact ⟨op x, by simp [f, RingHom.op, hx]⟩
  have hk : RingHom.ker f = Q := by
    ext x
    simp only [RingHom.mem_ker, f, RingHom.op_apply_apply, MulOpposite.op_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem, mem_unopIdeal, MulOpposite.op_unop]
  (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hf)

theorem isPrimeTwoSided_unopIdeal {Q : Ideal Tᵐᵒᵖ} [Q.IsTwoSided] (hQ : IsPrimeTwoSided Q) :
    IsPrimeTwoSided (unopIdeal Q) := by
  obtain ⟨hne, h⟩ := isPrimeTwoSided_iff.1 hQ
  refine isPrimeTwoSided_iff.2 ⟨fun htop => hne ?_, fun a b hab => ?_⟩
  · rw [eq_top_iff]
    intro x _
    have : x.unop ∈ unopIdeal Q := htop ▸ Submodule.mem_top
    simpa [mem_unopIdeal] using this
  · have := h (op b) (op a) fun r => by
      have := hab r.unop
      rw [mem_unopIdeal] at this
      simpa [mul_assoc] using this
    rcases this with h1 | h1
    · exact Or.inr (mem_unopIdeal.2 h1)
    · exact Or.inl (mem_unopIdeal.2 h1)

/-- **Right FBN rings are left FBN as opposite rings**: `IsRightFBN T → IsLeftFBN Tᵐᵒᵖ`. -/
theorem IsRightFBN.isLeftFBN_op (h : IsRightFBN T) : IsLeftFBN Tᵐᵒᵖ := by
  intro Q _ hQ
  exact (h (unopIdeal Q) (isPrimeTwoSided_unopIdeal hQ)).of_ringEquiv (opQuotientEquiv Q).symm

/-- **Cauchon's theorem, right form**: a right FBN ring noetherian on both sides satisfies
Gabriel's condition (H) for right modules. -/
theorem IsRightFBN.gabrielH_op [IsNoetherianRing T] [IsNoetherianRing Tᵐᵒᵖ] (h : IsRightFBN T) :
    GabrielH Tᵐᵒᵖ :=
  h.isLeftFBN_op.gabrielH

theorem IsRightFBN.gabrielHsi_op [IsNoetherianRing T] [IsNoetherianRing Tᵐᵒᵖ]
    (h : IsRightFBN T) : GabrielHsi Tᵐᵒᵖ :=
  h.gabrielH_op.gabrielHsi

/-- Right module JC for right FBN rings noetherian on both sides. -/
theorem IsRightFBN.leftModuleJC_op [IsNoetherianRing T] [IsNoetherianRing Tᵐᵒᵖ]
    (h : IsRightFBN T) : LeftModuleJC Tᵐᵒᵖ :=
  h.isLeftFBN_op.leftModuleJC

/-- **Jacobson's conjecture for right FBN rings** noetherian on both sides. -/
theorem IsRightFBN.jOmega_eq_bot [IsNoetherianRing T] [IsNoetherianRing Tᵐᵒᵖ]
    (h : IsRightFBN T) : jOmega T = ⊥ :=
  jOmega_op_eq_bot_iff.1 h.isLeftFBN_op.jOmega_eq_bot

end Op

section SemilocalS

/-- **Corollary `cor:semilocalS`(b)**, left mirror, now unconditional: a semilocal left FBN ring
noetherian on both sides satisfies (H) for f.g. s.i. modules, left module JC, left `(◇)`, the left
AR property for `J`, and JC. -/
theorem semilocalS_b_left_uncond {R : Type u} [Ring R] [IsSemilocalRing R] [IsNoetherianRing R]
    [IsNoetherianRing Rᵐᵒᵖ] (hFBN : IsLeftFBN R) :
    GabrielHsi R ∧ LeftModuleJC R ∧ LeftDiamond R ∧ LeftAR R (Ring.jacobson R) ∧
      jOmega R = ⊥ :=
  semilocalS_b_left hFBN IsLeftFBN.gabrielHsi

/-- **Corollary `cor:semilocalS`(b)** (right form, as in the paper), unconditional. -/
theorem semilocalS_b_uncond {T : Type u} [Ring T] [IsSemilocalRing T] [IsNoetherianRing T]
    [IsNoetherianRing Tᵐᵒᵖ] (hFBN : IsRightFBN T) :
    GabrielHsi Tᵐᵒᵖ ∧ LeftModuleJC Tᵐᵒᵖ ∧ LeftDiamond Tᵐᵒᵖ ∧
      LeftAR Tᵐᵒᵖ (Ring.jacobson Tᵐᵒᵖ) ∧ jOmega T = ⊥ :=
  semilocalS_b hFBN IsRightFBN.gabrielHsi_op

/-- `cor:semilocalS`(b) with the full condition (H), unconditional. -/
theorem semilocalS_b_of_gabrielH_uncond {T : Type u} [Ring T] [IsSemilocalRing T]
    [IsNoetherianRing T] [IsNoetherianRing Tᵐᵒᵖ] (hFBN : IsRightFBN T) :
    GabrielH Tᵐᵒᵖ ∧ LeftModuleJC Tᵐᵒᵖ ∧ LeftDiamond Tᵐᵒᵖ ∧
      LeftAR Tᵐᵒᵖ (Ring.jacobson Tᵐᵒᵖ) ∧ jOmega T = ⊥ :=
  semilocalS_b_of_gabrielH hFBN IsRightFBN.gabrielH_op

/-- **Corollary `cor:semilocalS`(c)**, unconditional: a semilocal ring noetherian on both sides
with `rK T ≤ 1` is right FBN, `J(T)` has the right AR property, and `T` satisfies right module
JC and JC. -/
theorem semilocalS_c_uncond {T : Type u} [Ring T] [IsSemilocalRing T] [IsNoetherianRing T]
    [IsNoetherianRing Tᵐᵒᵖ] (hK : rK T ≤ 1) :
    IsRightFBN T ∧ LeftAR Tᵐᵒᵖ (Ring.jacobson Tᵐᵒᵖ) ∧ LeftModuleJC Tᵐᵒᵖ ∧ jOmega T = ⊥ :=
  semilocalS_c hK IsRightFBN.gabrielHsi_op

end SemilocalS

end JacobsonConjecture
