/-
Copyright: see repository README.

# Krull-dimension bookkeeping for factor rings and ideals

Built on `KrullDim` (layer 2). All statements are sorry-free.

* `kdim_fin_pi_le`: `Kdim (Mⁿ) ≤ Kdim M`.
* `lK_eq_kdim_quotient_ker`, `rK_eq_kdim_quotient_ker`: for a surjective ring map `f : A → B`,
  `lK B = Kdim_A (A ⧸ ker f)` and `rK B = Kdim_{Aᵐᵒᵖ} (Aᵐᵒᵖ ⧸ ker fᵒᵖ)`.
* `lK_quotient_ring`, `rK_quotient_ring`: `lK (R ⧸ I) = Kdim_R (R ⧸ I)`,
  `rK (R ⧸ I) = Kdim_{Rᵐᵒᵖ} (Rᵐᵒᵖ ⧸ Iᵒᵖ)`; `lK_quotient_ring_le`, `rK_quotient_ring_le`: factor rings do
  not increase Krull dimension.
* `exists_finset_op_span`, `mul_eq_zero_of_mem_span_op`: in a right noetherian ring every subset
  `U` has a finite subset `F` with `U ⊆ F R`, and `x F = 0 ⇒ x U = 0`.
* `kdim_ideal_eq` (paper Prop. `prop:Htf`, Kdim part, in general form): for a two-sided ideal `H`
  of a two-sided noetherian ring, `Kdim (_R H) = Kdim (_R (R ⧸ l.ann H))`; and the right form
  `kdim_opIdeal_eq`: `Kdim (H_R) = rK (R ⧸ r.ann H)`.
* `lK_eq_kdim_quotient_of_mul_self_eq_bot`, `lK_eq_lK_quotient_of_mul_self_eq_bot`,
  `rK_eq_rK_quotient_of_mul_self_eq_bot`: if `H² = 0` then `lK R = lK (R ⧸ H)` and
  `rK R = rK (R ⧸ H)` (the bookkeeping `rK R̄ = rK R` for a minimal counterexample, used in
  Prop. `prop:RvsRb`/Cor. `cor:semilocaldimfree`).
-/
import KrullDim
import PrimeIdeals
import Reductions
import Heart

universe u v

namespace JacobsonConjecture

open Deviation Submodule Function MulOpposite

/-! ### Finite powers -/

section Pi

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- `Kdim (Mⁿ) ≤ Kdim M`. -/
theorem kdim_fin_pi_le (n : ℕ) : kdim R (Fin n → M) ≤ kdim R M := by
  induction n with
  | zero =>
    rw [(kdim_eq_bot_iff (R := R) (M := Fin 0 → M)).2 inferInstance]
    exact bot_le
  | succ n ih =>
    let f : M →ₗ[R] (Fin (n + 1) → M) := LinearMap.single R (fun _ => M) 0
    let g : (Fin (n + 1) → M) →ₗ[R] (Fin n → M) := LinearMap.funLeft R M Fin.succ
    have hf : Injective f := fun a b h => by
      have := congrFun h 0
      simpa [f] using this
    have hg : Surjective g :=
      LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.succ_injective _)
    have hfg : LinearMap.range f = LinearMap.ker g := by
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        rw [LinearMap.mem_ker]
        funext i
        simp [f, g, LinearMap.funLeft_apply, Fin.succ_ne_zero]
      · intro hx
        rw [LinearMap.mem_ker] at hx
        refine ⟨x 0, ?_⟩
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [f]
        · have := congrFun hx j
          simp only [g, LinearMap.funLeft_apply, Pi.zero_apply] at this
          simp [f, this, Fin.succ_ne_zero]
    rw [kdim_eq_max_of_exact f g hf hg hfg]
    exact max_le le_rfl ih

end Pi

/-! ### Factor rings -/

section RingHom

variable {A B : Type u} [Ring A] [Ring B]

/-- For a surjective ring map `f : A → B`, `lK B = Kdim_A (A ⧸ ker f)`. -/
theorem lK_eq_kdim_quotient_ker (f : A →+* B) (hf : Surjective f) :
    lK B = kdim A (A ⧸ RingHom.ker f) := by
  rw [kdim_quotient]
  show dev (⊥ : Ideal B) ⊤ = dev (RingHom.ker f) ⊤
  apply le_antisymm
  · have hsm : StrictMono (fun L : Ideal B => Ideal.comap f L) := by
      intro L L' h
      refine lt_of_le_of_ne (Ideal.comap_mono h.le) fun he => h.ne ?_
      ext y
      obtain ⟨x, rfl⟩ := hf y
      have := SetLike.ext_iff.1 he x
      simpa [Ideal.mem_comap] using this
    have h := dev_le_of_strictMono hsm (bot_le : (⊥ : Ideal B) ≤ ⊤)
    have e1 : Ideal.comap f (⊥ : Ideal B) = RingHom.ker f := rfl
    simp only [e1, Ideal.comap_top] at h
    exact h
  · have h := dev_le_of_map (Ideal.map f) (x := RingHom.ker f) (y := ⊤) le_top
      (fun s t _ hst _ => Ideal.map_mono hst)
      (fun s t hs hst _ he => by
        have h1 := Ideal.comap_map_of_surjective f hf s
        have h2 := Ideal.comap_map_of_surjective f hf t
        have hs' : s ⊔ Ideal.comap f ⊥ = s := sup_eq_left.2 hs
        have ht' : t ⊔ Ideal.comap f ⊥ = t := sup_eq_left.2 (hs.trans hst)
        rw [← hs', ← ht', ← h1, ← h2, he])
    have e1 : Ideal.map f (RingHom.ker f) = ⊥ := (Ideal.map_eq_bot_iff_le_ker f).2 le_rfl
    rw [e1, Ideal.map_top] at h
    exact h

/-- For a surjective ring map `f : A → B`, `rK B = Kdim_{Aᵐᵒᵖ} (Aᵐᵒᵖ ⧸ ker fᵒᵖ)`. -/
theorem rK_eq_kdim_quotient_ker (f : A →+* B) (hf : Surjective f) :
    rK B = kdim Aᵐᵒᵖ (Aᵐᵒᵖ ⧸ RingHom.ker (RingHom.op f)) := by
  have hf' : Surjective (RingHom.op f) := fun y => by
    obtain ⟨x, hx⟩ := hf y.unop
    exact ⟨op x, unop_injective hx⟩
  exact lK_eq_kdim_quotient_ker (RingHom.op f) hf'

theorem lK_le_of_surjective (f : A →+* B) (hf : Surjective f) : lK B ≤ lK A := by
  rw [lK_eq_kdim_quotient_ker f hf]
  exact kdim_quotient_le _

theorem rK_le_of_surjective (f : A →+* B) (hf : Surjective f) : rK B ≤ rK A := by
  rw [rK_eq_kdim_quotient_ker f hf]
  exact kdim_quotient_le _

end RingHom

section Quotient

variable {R : Type u} [Ring R]

theorem ker_op_mk (I : Ideal R) [I.IsTwoSided] :
    RingHom.ker (RingHom.op (Ideal.Quotient.mk I)) = opIdeal I := by
  ext x
  rw [RingHom.mem_ker, mem_opIdeal]
  constructor
  · intro h
    have := congrArg unop h
    rwa [unop_zero, RingHom.op_apply_apply, unop_op, Ideal.Quotient.eq_zero_iff_mem] at this
  · intro h
    apply unop_injective
    rw [unop_zero, RingHom.op_apply_apply, unop_op, Ideal.Quotient.eq_zero_iff_mem]
    exact h

/-- `lK (R ⧸ I) = Kdim_R (R ⧸ I)`. -/
theorem lK_quotient_ring (I : Ideal R) [I.IsTwoSided] : lK (R ⧸ I) = kdim R (R ⧸ I) := by
  have := lK_eq_kdim_quotient_ker (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  rwa [Ideal.mk_ker] at this

/-- `rK (R ⧸ I) = Kdim_{Rᵐᵒᵖ} (Rᵐᵒᵖ ⧸ Iᵒᵖ)`. -/
theorem rK_quotient_ring (I : Ideal R) [I.IsTwoSided] :
    rK (R ⧸ I) = kdim Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ opIdeal I) := by
  have := rK_eq_kdim_quotient_ker (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  rwa [ker_op_mk] at this

theorem lK_quotient_ring_le (I : Ideal R) [I.IsTwoSided] : lK (R ⧸ I) ≤ lK R :=
  lK_le_of_surjective _ Ideal.Quotient.mk_surjective

theorem rK_quotient_ring_le (I : Ideal R) [I.IsTwoSided] : rK (R ⧸ I) ≤ rK R :=
  rK_le_of_surjective _ Ideal.Quotient.mk_surjective

end Quotient

/-! ### Finite generation on the right -/

section RightSpan

variable {R : Type u} [Ring R]

/-- In a right noetherian ring every subset `U` has a finite subset `F` with `U ⊆ F R`. -/
theorem exists_finset_op_span [IsNoetherianRing Rᵐᵒᵖ] (U : Set R) :
    ∃ F : Finset R, (↑F : Set R) ⊆ U ∧
      ∀ u ∈ U, op u ∈ span Rᵐᵒᵖ (op '' (↑F : Set R)) := by
  classical
  let S : Set (Submodule Rᵐᵒᵖ Rᵐᵒᵖ) :=
    {N | ∃ F : Finset R, (↑F : Set R) ⊆ U ∧ N = span Rᵐᵒᵖ (op '' (↑F : Set R))}
  obtain ⟨N, ⟨F, hFU, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian Rᵐᵒᵖ Rᵐᵒᵖ) S
      ⟨_, ∅, by simp, rfl⟩
  refine ⟨F, hFU, fun u hu => ?_⟩
  by_contra hnot
  have hsub : (↑F : Set R) ⊆ ↑(insert u F) := by
    rw [Finset.coe_insert]
    exact Set.subset_insert _ _
  have hmem : (↑(insert u F) : Set R) ⊆ U := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hu hFU
  have hle : span Rᵐᵒᵖ (op '' (↑F : Set R)) ≤ span Rᵐᵒᵖ (op '' (↑(insert u F) : Set R)) :=
    span_mono (Set.image_mono hsub)
  have hne : span Rᵐᵒᵖ (op '' (↑F : Set R)) ≠ span Rᵐᵒᵖ (op '' (↑(insert u F) : Set R)) := by
    intro heq
    apply hnot
    rw [heq]
    exact subset_span ⟨u, by simp, rfl⟩
  exact hmax _ ⟨insert u F, hmem, rfl⟩ (lt_of_le_of_ne hle hne)

/-- If `x F = 0` and `y ∈ F R`, then `x y = 0`. -/
theorem mul_eq_zero_of_mem_span_op (x : R) {F : Set R} (hF : ∀ f ∈ F, x * f = 0) {y : R}
    (hy : op y ∈ span Rᵐᵒᵖ (op '' F)) : x * y = 0 := by
  have key : ∀ z ∈ span Rᵐᵒᵖ (op '' F), x * z.unop = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨f, hf, rfl⟩ := hz
      simpa using hF f hf
    | zero => simp
    | add a b _ _ ha hb => rw [unop_add, mul_add, ha, hb, add_zero]
    | smul a z _ hz => rw [smul_eq_mul, unop_mul, ← mul_assoc, hz, zero_mul]
  simpa using key _ hy

end RightSpan

/-! ### Krull dimension of an ideal versus its annihilator -/

section IdealKdim

variable {R : Type u} [Ring R]

/-- `R ⧸ l.ann H` embeds in `Hⁿ` when `H` is finitely generated on the right. -/
theorem kdim_quotient_lann_le [IsNoetherianRing Rᵐᵒᵖ] (H : Ideal R) [H.IsTwoSided] :
    kdim R (R ⧸ lann H) ≤ kdim R H := by
  classical
  obtain ⟨F, hFH, hspan⟩ := exists_finset_op_span (H : Set R)
  let g : Fin F.card → H := fun i => ⟨(F.equivFin.symm i : R), hFH (F.equivFin.symm i).2⟩
  let φ : R →ₗ[R] (Fin F.card → H) := LinearMap.pi fun i => LinearMap.toSpanSingleton R H (g i)
  have hker : LinearMap.ker φ = lann H := by
    ext x
    rw [LinearMap.mem_ker, mem_lann]
    constructor
    · intro hx h hh
      refine mul_eq_zero_of_mem_span_op x (fun f hf => ?_) (hspan h hh)
      have := congrFun hx (F.equivFin ⟨f, hf⟩)
      have := congrArg Subtype.val this
      simpa [φ, g] using this
    · intro hx
      funext i
      apply Subtype.ext
      simpa [φ, g] using hx _ (g i).2
  rw [← hker, kdim_congr (φ.quotKerEquivRange)]
  exact (kdim_submodule_le _).trans (kdim_fin_pi_le _)

/-- `H` is a quotient of `(R ⧸ l.ann H)ⁿ` when `H` is finitely generated on the left. -/
theorem kdim_ideal_le_kdim_quotient_lann [IsNoetherianRing R] (H : Ideal R) [H.IsTwoSided] :
    kdim R H ≤ kdim R (R ⧸ lann H) := by
  classical
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := H)
  let ψi : Fin n → (R ⧸ lann H) →ₗ[R] H := fun i =>
    (lann H).liftQ (LinearMap.toSpanSingleton R H (s i)) (fun x hx => by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      apply Subtype.ext
      simpa using (mem_lann H).1 hx _ (s i).2)
  let ψ : (Fin n → R ⧸ lann H) →ₗ[R] H := ∑ i, (ψi i).comp (LinearMap.proj i)
  have hψ : Surjective ψ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i (Submodule.Quotient.mk 1), ?_⟩
    simp only [ψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero])
      (by simp), Pi.single_eq_same]
    show (ψi i) (Submodule.Quotient.mk 1) = s i
    simp only [ψi, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]
  exact (kdim_le_of_surjective ψ hψ).trans (kdim_fin_pi_le _)

/-- **`Kdim (_R H) = Kdim (_R (R ⧸ l.ann H))`** for a two-sided ideal `H` of a two-sided
noetherian ring (paper Prop. `prop:Htf`: `lK(_R H) = lK(R/P)` with `P = l.ann H`). -/
theorem kdim_ideal_eq [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (H : Ideal R)
    [H.IsTwoSided] : kdim R H = kdim R (R ⧸ lann H) :=
  le_antisymm (kdim_ideal_le_kdim_quotient_lann H) (kdim_quotient_lann_le H)

/-- The same with the ring `R ⧸ l.ann H`: `Kdim (_R H) = lK (R ⧸ l.ann H)`. -/
theorem kdim_ideal_eq_lK [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (H : Ideal R)
    [H.IsTwoSided] : kdim R H = lK (R ⧸ lann H) := by
  rw [kdim_ideal_eq, lK_quotient_ring]

instance isNoetherianRing_op_op [IsNoetherianRing R] : IsNoetherianRing Rᵐᵒᵖᵐᵒᵖ :=
  isNoetherianRing_of_ringEquiv R (RingEquiv.opOp R)

theorem mem_lann_opIdeal (H : Ideal R) [H.IsTwoSided] {x : Rᵐᵒᵖ} :
    x ∈ lann (opIdeal H) ↔ x.unop ∈ rann H := by
  rw [mem_lann, mem_rann]
  constructor
  · intro hx h hh
    have := hx (op h) (mem_opIdeal.2 hh)
    simpa using congrArg unop this
  · intro hx h hh
    apply unop_injective
    simpa using hx _ (mem_opIdeal.1 hh)

theorem lann_opIdeal (H : Ideal R) [H.IsTwoSided] : lann (opIdeal H) = opIdeal (rann H) := by
  ext x
  rw [mem_lann_opIdeal, mem_opIdeal]

/-- **Right form**: `Kdim (H_R) = rK (R ⧸ r.ann H)` (paper Prop. `prop:Htf`:
`rK(H_R) = rK(R/Q)`, `Q = r.ann H`). Here `H_R` is `opIdeal H` as a left `Rᵐᵒᵖ`-module. -/
theorem kdim_opIdeal_eq [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (H : Ideal R)
    [H.IsTwoSided] : kdim Rᵐᵒᵖ (opIdeal H) = rK (R ⧸ rann H) := by
  rw [kdim_ideal_eq (opIdeal H), lann_opIdeal, rK_quotient_ring]

/-- If `H² = 0` then `lK R = Kdim_R (R ⧸ H)`. -/
theorem lK_eq_kdim_quotient_of_mul_self_eq_bot [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (H : Ideal R) [H.IsTwoSided] (hH : H * H = ⊥) : lK R = kdim R (R ⧸ H) := by
  have hle : H ≤ lann H := fun h hh h' hh' => by
    have : h * h' ∈ H * H := Ideal.mul_mem_mul hh hh'
    rwa [hH, Submodule.mem_bot] at this
  have h1 : kdim R H ≤ kdim R (R ⧸ H) :=
    (kdim_ideal_eq H).le.trans (kdim_le_of_surjective _ (Submodule.factor_surjective hle))
  show kdim R R = _
  rw [kdim_eq_max H]
  exact max_eq_right h1

/-- **`lK R = lK (R ⧸ H)` when `H² = 0`.** -/
theorem lK_eq_lK_quotient_of_mul_self_eq_bot [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (H : Ideal R) [H.IsTwoSided] (hH : H * H = ⊥) : lK R = lK (R ⧸ H) := by
  rw [lK_eq_kdim_quotient_of_mul_self_eq_bot H hH, lK_quotient_ring]

theorem opIdeal_mul_self_eq_bot (H : Ideal R) [H.IsTwoSided] (hH : H * H = ⊥) :
    opIdeal H * opIdeal H = ⊥ := by
  rw [eq_bot_iff]
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  rw [Submodule.mem_bot]
  apply unop_injective
  have : y.unop * x.unop ∈ H * H := Ideal.mul_mem_mul (mem_opIdeal.1 hy) (mem_opIdeal.1 hx)
  rw [hH, Submodule.mem_bot] at this
  simpa using this

/-- **`rK R = rK (R ⧸ H)` when `H² = 0`** (for a minimal counterexample: `rK R = rK R̄`). -/
theorem rK_eq_rK_quotient_of_mul_self_eq_bot [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (H : Ideal R) [H.IsTwoSided] (hH : H * H = ⊥) : rK R = rK (R ⧸ H) := by
  rw [rK_quotient_ring]
  exact lK_eq_kdim_quotient_of_mul_self_eq_bot (opIdeal H) (opIdeal_mul_self_eq_bot H hH)

end IdealKdim

end JacobsonConjecture
