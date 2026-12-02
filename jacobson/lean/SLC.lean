/-
Copyright: see repository README.

# The second layer condition and `(◇)` (paper §`sec:slc`: Thm `slcfinite`, Thm `slcequiv`)

Left-module mirrors of the paper's right-module statements (library convention).

* **`slcfinite`** (paper Thm `thm:slcfinite`, BCM17 Prop. 3.3): let `R` be noetherian on both sides
  and suppose every prime `Q` with `R/Q` artinian satisfies the (left) second layer condition. If
  `V` is a simple module with `R/ann V` artinian, every finitely generated essential extension of
  `V` is artinian (hence of finite length).
  Proof: climb the module along maximal "good" finite-length submodules; at each step a uniform
  subquotient with simple socle is produced by an induction on the length (`climb`), Jategaonkar's
  Main Lemma (`mainLemma`, via `LeftSLC`) links the socle prime to the next affiliated prime, and
  Lenagan's lemma (`isLinked_isArtinian_iff`) transports artinianity along the link.
* **`slcequiv`** (paper Thm `thm:slcequiv`): for `R` semilocal and noetherian on both sides,
  left `(◇)` (`LeftDiamond R`) holds iff every maximal two-sided ideal satisfies the left second
  layer condition. The "only if" direction (`leftSLC_of_leftDiamond`) is elementary;
  "if" (`leftDiamond_of_leftSLC`) is `slcfinite`.
* **`slcdiamond`** (paper Thm `thm:slcdiamond`): the "if" direction, with module JC and the AR
  property added through `IsSemilocalRing.leftAR_tfae`.
* `isMaximalTwoSided_iff`: in a semilocal ring, maximal two-sided ideals are exactly the primes
  containing `J`; `isMaximalTwoSided_iff_isArtinian`: exactly the primes with artinian factor ring.

Sorry-free, standard axioms only.
-/
import ArtClique
import SemilocalAR

universe u

namespace JacobsonConjecture

open Submodule MulOpposite Function

variable {R : Type u} [Ring R]

/-! ### Helpers on factor rings -/

/-- Artinian factor rings pass to bigger ideals. -/
theorem isArtinian_quot_mono {I I' : Ideal R} (h : I ≤ I') [IsArtinian R (R ⧸ I)] :
    IsArtinian R (R ⧸ I') :=
  isArtinian_of_surjective _ (Submodule.mapQ I I' LinearMap.id h) (by
    intro y
    obtain ⟨x, rfl⟩ := I'.mkQ_surjective y
    exact ⟨I.mkQ x, rfl⟩)

/-- For a prime `P` of a left noetherian ring with `R/P` artinian, `R/P` is a semisimple
`R`-module. -/
theorem isSemisimpleModule_quotient_of_isArtinian [IsNoetherianRing R] {P : Ideal R}
    [P.IsTwoSided] (hP : IsPrimeTwoSided P) [hart : IsArtinian R (R ⧸ P)] :
    IsSemisimpleModule R (R ⧸ P) := by
  have : IsNoetherianRing (R ⧸ P) := isNoetherianRing_quotient P
  have : Nontrivial (R ⧸ P) := nontrivial_quotient hP.ne_top
  have : IsArtinianRing (R ⧸ P) :=
    (isArtinian_iff_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
      (quotient_mk_smul_eq P)).2 hart
  obtain ⟨S, -, hS⟩ := exists_isSimpleModule_le (L := (⊤ : Submodule (R ⧸ P) (R ⧸ P))) top_ne_bot
  have hsoc : soc (R ⧸ P) (R ⧸ P) ≠ ⊥ := by
    intro h0
    have hSb : S = ⊥ := eq_bot_iff.2 (h0 ▸ le_soc S)
    have := IsSimpleModule.nontrivial (R ⧸ P) S
    exact (Submodule.nontrivial_iff_ne_bot.1 this) hSb
  have hss := (isPrimeRing_quotient hP).isSemisimpleRing_of_soc_ne_bot hsoc
  have hc : ComplementedLattice (Submodule (R ⧸ P) (R ⧸ P)) := (isSemisimpleModule_iff _ _).1 hss
  exact (isSemisimpleModule_iff _ _).2 ((submoduleRestrictIso (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective (quotient_mk_smul_eq P)).complementedLattice_iff.1 hc)

/-- Complements of left ideals containing `Q`, when `R/Q` is a semisimple `R`-module. -/
theorem exists_compl_of_isSemisimpleModule {Q : Ideal R} [IsSemisimpleModule R (R ⧸ Q)]
    {L : Submodule R R} (hQL : Q ≤ L) :
    ∃ D : Submodule R R, Q ≤ D ∧ (∀ d ∈ D, d ∈ L → d ∈ Q) ∧ ∃ a ∈ L, ∃ b ∈ D, a + b = 1 := by
  obtain ⟨Dbar, hc⟩ := exists_isCompl (L.map Q.mkQ)
  refine ⟨Dbar.comap Q.mkQ, fun x hx => ?_, fun d hdD hdL => ?_, ?_⟩
  · rw [mem_comap, mkQ_apply, (Submodule.Quotient.mk_eq_zero Q).2 hx]
    exact Dbar.zero_mem
  · have h0 : Q.mkQ d ∈ L.map Q.mkQ ⊓ Dbar := ⟨mem_map_of_mem hdL, hdD⟩
    rw [hc.inf_eq_bot, mem_bot] at h0
    exact (Submodule.Quotient.mk_eq_zero Q).1 h0
  · have h1 : Q.mkQ 1 ∈ L.map Q.mkQ ⊔ Dbar := hc.sup_eq_top ▸ mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := mem_sup.1 h1
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hy
    obtain ⟨b, rfl⟩ := Q.mkQ_surjective z
    have hq : 1 - a - b ∈ Q := by
      have h0 : Q.mkQ (1 - a - b) = 0 := by
        rw [map_sub, map_sub, ← hyz]
        abel
      exact (Submodule.Quotient.mk_eq_zero Q).1 h0
    refine ⟨a + (1 - a - b), L.add_mem ha (hQL hq), b, hz, by abel⟩

/-- If `R/P` is a semisimple `R`-module and `P` is prime, then `P` is a maximal two-sided ideal. -/
theorem eq_top_of_lt_of_isSemisimpleModule {P Q : Ideal R} [P.IsTwoSided] [Q.IsTwoSided]
    (hP : IsPrimeTwoSided P) [IsSemisimpleModule R (R ⧸ P)] (hPQ : P < Q) : Q = ⊤ := by
  obtain ⟨D, hPD, hDQ, a, ha, b, hb, hab⟩ := exists_compl_of_isSemisimpleModule (L := Q) hPQ.le
  obtain ⟨q, hqQ, hqP⟩ := IsConcreteLE.exists_of_lt hPQ
  have hDP : ∀ d ∈ D, d ∈ P := by
    intro d hd
    refine ((isPrimeTwoSided_iff.1 hP).2 q d fun r => ?_).resolve_left hqP
    exact hDQ _ (D.smul_mem (q * r) hd) (Q.mul_mem_right d (Q.mul_mem_right r hqQ))
  rw [eq_top_iff]
  intro x _
  have h1 : (1 : R) ∈ Q := hab ▸ Q.add_mem ha (hPQ.le (hDP b hb))
  simpa using Q.mul_mem_left x h1

section Climb

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- `X/K₀ ≅ (X + L)/L` when `X ≤ K` and `K ∩ L = K₀`: the annihilators agree. -/
theorem relAnn_eq_relAnn_sup {K L K₀ X : Submodule R M} (hX : X ≤ K) (hK : K ⊓ L = K₀) :
    relAnn K₀ X = relAnn L (X ⊔ L) := by
  ext r
  constructor
  · intro hr y hy
    obtain ⟨x, hx, l, hl, rfl⟩ := mem_sup.1 hy
    rw [smul_add]
    exact L.add_mem (hK ▸ (hr x hx) |>.2) (L.smul_mem r hl)
  · intro hr x hx
    rw [← hK]
    exact ⟨K.smul_mem r (hX hx), hr x (mem_sup_left hx)⟩

end Climb

variable [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]

/-- Hypothesis of `slcfinite`: the second layer condition at every prime with artinian factor. -/
def SLCAtArtinianPrimes (R : Type u) [Ring R] : Prop :=
  ∀ Q : Ideal R, ∀ _ : Q.IsTwoSided, IsPrimeTwoSided Q → IsArtinian R (R ⧸ Q) → LeftSLC Q

/-- The climbing step. Let `L ≤ L₀` with `L₀` artinian and `R/ann L₀` artinian, let `L < Y` with
`L` essential in `Y`, and let `Y/L` be `P`-affiliated with `P Y ⊆ L`. Under the second layer
condition at all primes with artinian factor, `R/P` is artinian. (Induction on `L`: either `Y`
has a uniform subquotient with simple socle `L/K₀` and second layer inside `Y/L`, where the Main
Lemma applies, or the problem descends to a smaller `K₀ < L`.) -/
theorem climb (hSLC : SLCAtArtinianPrimes R) {M : Type u} [AddCommGroup M] [Module R M]
    [IsNoetherian R M] (L₀ : Submodule R M) [IsArtinian R L₀]
    (hL₀ : IsArtinian R (R ⧸ relAnn ⊥ L₀)) :
    ∀ L : Submodule R M, L ≤ L₀ → ∀ (Y : Submodule R M) (P : Ideal R) [P.IsTwoSided],
      L < Y → (∀ X, X ≤ Y → X ⊓ L ≤ ⊥ → X ≤ ⊥) → IsAffiliatedPrime P L Y →
      Y ≤ annSub P L → IsArtinian R (R ⧸ P) := by
  have wf : WellFounded fun X X' : Submodule R M => X' ≤ L₀ ∧ X < X' := by
    refine Subrelation.wf (r := InvImage (· < ·) fun X => X.comap L₀.subtype) ?_
      (InvImage.wf _ wellFounded_lt)
    intro X X' ⟨hX'L₀, hXX'⟩
    refine lt_of_le_of_ne (comap_mono hXX'.le) fun hEq => hXX'.ne ?_
    have h1 := congrArg (Submodule.map L₀.subtype) hEq
    simp only [map_comap_subtype] at h1
    rwa [inf_eq_right.2 (hXX'.le.trans hX'L₀), inf_eq_right.2 hX'L₀] at h1
  intro L
  induction L using wf.induction with
  | _ L ih =>
  intro hLL₀ Y P _ hLY hess haff hYP
  -- `L ≠ 0`
  have hL0 : L ≠ ⊥ := by
    intro hL
    have := hess Y le_rfl (by rw [hL, inf_bot_eq])
    exact (lt_irrefl _) (lt_of_lt_of_le (hL ▸ hLY) this)
  -- a maximal submodule `K₀` of `L`
  obtain ⟨K₀, hK₀L, hK₀max⟩ := (wellFounded_gt (α := Submodule R M)).has_min {X | X < L}
    ⟨⊥, bot_lt_iff_ne_bot.2 hL0⟩
  have hK₀L : K₀ < L := hK₀L
  have hsimple : ∀ X, K₀ ≤ X → X ≤ L → X = K₀ ∨ X = L := by
    intro X h1 h2
    by_cases hXL : X = L
    · exact Or.inr hXL
    · exact Or.inl (eq_of_le_of_not_lt h1 (hK₀max X (lt_of_le_of_ne h2 hXL))).symm
  -- a complement `K ⊇ K₀` of `L/K₀` inside `Y/K₀`
  obtain ⟨K, ⟨hKY, hKL⟩, hKmax⟩ := (wellFounded_gt (α := Submodule R M)).has_min
    {X | X ≤ Y ∧ X ⊓ L = K₀} ⟨K₀, hK₀L.le.trans hLY.le, inf_eq_left.2 hK₀L.le⟩
  have hK₀K : K₀ ≤ K := hKL ▸ inf_le_left
  have hessK : ∀ X, K ≤ X → X ≤ Y → X ⊓ L ≤ K₀ → X ≤ K := by
    intro X h1 h2 h3
    have hX : X ⊓ L = K₀ := le_antisymm h3 (le_inf (hK₀K.trans h1) hK₀L.le)
    exact (eq_of_le_of_not_lt h1 (hKmax X ⟨h2, hX⟩)).symm.le
  have hPrel : ∀ X, L < X → X ≤ Y → relAnn L X = P := fun X h1 h2 =>
    haff.relAnn_eq h1 (le_inf (h2.trans hYP) h2)
  have hPprime : IsPrimeTwoSided P := isPrimeTwoSided_of_isAffiliatedPrime haff
  by_cases hKK₀ : K = K₀
  · -- the uniform case: `Y/K₀` has essential simple socle `L/K₀`
    subst hKK₀
    set Q : Ideal R := relAnn K L with hQdef
    have hQart : IsArtinian R (R ⧸ Q) := by
      have : IsArtinian R (R ⧸ relAnn ⊥ L₀) := hL₀
      refine isArtinian_quot_mono (I := relAnn ⊥ L₀) fun r hr x hx => ?_
      rw [show r • x = 0 from (mem_bot R).1 (hr x (hLL₀ hx))]
      exact K.zero_mem
    -- normalization: `Z` with `ann(Z/K)` maximal
    obtain ⟨I₀, ⟨Z, ⟨hLZ, hZY⟩, rfl⟩, hZmax⟩ := (wellFounded_gt (α := Ideal R)).has_min
      {I | ∃ X, (L < X ∧ X ≤ Y) ∧ relAnn K X = I} ⟨_, Y, ⟨hLY, le_rfl⟩, rfl⟩
    have hessZ : ∀ X, K ≤ X → X ≤ Z → X ⊓ L ≤ K → X ≤ K := fun X h1 h2 h3 =>
      hessK X h1 (h2.trans hZY) h3
    have haffQ : IsAffiliatedPrime Q K Z := by
      refine ⟨⟨L, hK₀L, hLZ.le, rfl⟩, fun X hKX hXZ _ => ?_⟩
      have hXL : ¬ X ⊓ L ≤ K := fun h => (lt_irrefl _) (lt_of_lt_of_le hKX (hessZ X hKX.le hXZ h))
      rcases hsimple (X ⊓ L) (le_inf hKX.le hK₀L.le) inf_le_right with h | h
      · exact absurd h.le hXL
      · exact relAnn_anti (inf_eq_right.1 h)
    have hQprime : IsPrimeTwoSided Q := isPrimeTwoSided_of_isAffiliatedPrime haffQ
    have : IsSemisimpleModule R (R ⧸ Q) := isSemisimpleModule_quotient_of_isArtinian hQprime
    -- `L/K = ann_{Z/K}(Q)`
    have hlayer : L = annSub Q K ⊓ Z := by
      refine le_antisymm (le_inf (le_relAnn_iff_le_annSub.1 le_rfl) hLZ.le) ?_
      rintro x ⟨hxQ, hxZ⟩
      let L' : Submodule R R := Submodule.comap (LinearMap.toSpanSingleton R M x) L
      have hQL' : Q ≤ L' := fun q hq => hK₀L.le (hxQ q hq)
      obtain ⟨D, -, hDL', a, ha, b, hb, hab⟩ := exists_compl_of_isSemisimpleModule hQL'
      let C : Submodule R M := D.map (LinearMap.toSpanSingleton R M x) ⊔ K
      have hCZ : C ≤ Z := sup_le (by
        rintro _ ⟨d, -, rfl⟩
        exact Z.smul_mem d hxZ) (hK₀L.le.trans hLZ.le)
      have hCL : C ⊓ L ≤ K := by
        rintro y ⟨hyC, hyL⟩
        obtain ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩ := mem_sup.1 hyC
        have hdx : d • x ∈ L := by
          have := L.sub_mem hyL (hK₀L.le hk)
          simpa using this
        have hdQ : d ∈ Q := hDL' d hd hdx
        exact K.add_mem (hxQ d hdQ) hk
      have hCK := hessZ C le_sup_right hCZ hCL
      have hbL' : b ∈ L' := by
        have : b • x ∈ K := hCK (mem_sup_left ⟨b, hb, rfl⟩)
        exact hK₀L.le this
      have h1 : (1 : R) ∈ L' := hab ▸ L'.add_mem ha hbL'
      simpa [L'] using h1
    have hsetup : MainLemmaSetup Q P K L Z := by
      refine ⟨hK₀L.le, hLZ, hessZ, haffQ, hlayer, ⟨⟨Z, hLZ, le_rfl, hPrel Z hLZ hZY⟩,
        fun X hLX hXZ hle => haff.2 X hLX (hXZ.trans hZY) hle⟩,
        le_relAnn_iff_le_annSub.2 (hZY.trans hYP), fun X hLX hXZ hle => ?_⟩
      exact (eq_of_le_of_not_lt hle (hZmax _ ⟨X, ⟨hLX, hXZ.trans hZY⟩, rfl⟩)).ge
    have htf : IsTorsionFreeMod Q K L := isTorsionFreeMod_of_isArtinian (le_relAnn_iff_le_annSub.1 le_rfl)
    have hlink : IsLinked Q P :=
      (hSLC Q inferInstance hQprime hQart).isLinked (IsNoetherian.noetherian Z) hsetup htf
    exact (isLinked_isArtinian_iff hQprime hPprime hlink).1 hQart
  · -- descend to `K₀ < L` inside `K`
    have hK₀K' : K₀ < K := lt_of_le_of_ne hK₀K (Ne.symm hKK₀)
    have hrel : ∀ X, X ≤ K → relAnn K₀ X = relAnn L (X ⊔ L) := fun X hX =>
      relAnn_eq_relAnn_sup hX hKL
    have hnotL : ∀ X, K₀ < X → X ≤ K → L < X ⊔ L := by
      intro X h1 h2
      refine lt_of_le_of_ne le_sup_right fun hEq => ?_
      have hXL : X ≤ L := hEq ▸ le_sup_left
      have : X ≤ K₀ := hKL ▸ le_inf h2 hXL
      exact (lt_irrefl _) (lt_of_lt_of_le h1 this)
    refine ih K₀ ⟨hLL₀, hK₀L⟩ (hK₀L.le.trans hLL₀) K P hK₀K' ?_ ?_ ?_
    · intro X hXK hX
      refine hess X (hXK.trans hKY) ?_
      have : X ⊓ L = X ⊓ K₀ := by
        rw [← hKL, ← inf_assoc, inf_eq_left.2 hXK]
      rw [this]
      exact hX
    · refine ⟨⟨K, hK₀K', le_rfl, ?_⟩, fun X hK₀X hXK hle => ?_⟩
      · rw [hrel K le_rfl]
        exact hPrel _ (hnotL K hK₀K' le_rfl) (sup_le hKY hLY.le)
      · rw [hrel X hXK] at hle ⊢
        exact haff.2 _ (hnotL X hK₀X hXK) (sup_le (hXK.trans hKY) hLY.le) hle
    · intro k hk p hp
      rw [← hKL]
      exact ⟨K.smul_mem p hk, hYP (hKY hk) p hp⟩

/-- **Theorem `thm:slcfinite`** (BCM17 Prop. 3.3), left-module mirror. Let `R` be noetherian on
both sides and suppose every prime `Q` with `R/Q` artinian satisfies the second layer condition.
Let `V ⊆ M` be a simple essential submodule of a finitely generated module `M` (so `M` is a
finitely generated essential extension of `V`), with `R/ann V` artinian. Then `M` is artinian
(hence of finite length). -/
theorem slcfinite (hSLC : SLCAtArtinianPrimes R) {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (V : Submodule R M) [IsSimpleModule R V] (hV : IsEssential V)
    (hVart : IsArtinian R (R ⧸ relAnn ⊥ V)) : IsArtinian R M := by
  have : IsNoetherian R M := inferInstance
  let S : Set (Submodule R M) := {X | IsArtinian R X ∧ IsArtinian R (R ⧸ relAnn ⊥ X)}
  have hVS : V ∈ S := ⟨inferInstance, hVart⟩
  obtain ⟨L, ⟨hLart, hLann⟩, hLmax⟩ := (wellFounded_gt (α := Submodule R M)).has_min S ⟨V, hVS⟩
  have hV0 : V ≠ ⊥ := by
    have := IsSimpleModule.nontrivial R V
    exact Submodule.nontrivial_iff_ne_bot.1 this
  have hL0 : L ≠ ⊥ := fun hL => hLmax V hVS (hL ▸ bot_lt_iff_ne_bot.2 hV0)
  have hVL : V ≤ L := hV.le_of_isSimpleModule hL0
  have hLess : IsEssential L := hV.mono hVL
  by_cases hLtop : L = ⊤
  · subst hLtop
    exact isArtinian_of_linearEquiv Submodule.topEquiv
  exfalso
  have hLlt : L < ⊤ := lt_top_iff_ne_top.2 hLtop
  obtain ⟨P, hP⟩ := exists_isAffiliatedPrime hLlt
  have hP2 : P.IsTwoSided := by
    obtain ⟨⟨X₀, -, -, hX₀⟩, -⟩ := hP
    rw [← hX₀]
    infer_instance
  set Y := annSub P L ⊓ ⊤ with hYdef
  have hLY : L < Y := hP.lt_annSub
  have hYP : Y ≤ annSub P L := inf_le_left
  have haffY : IsAffiliatedPrime P L Y := by
    obtain ⟨⟨X₀, hLX₀, -, hX₀⟩, hmax⟩ := hP
    refine ⟨⟨X₀, hLX₀, le_inf (le_relAnn_iff_le_annSub.1 hX₀.ge) le_top, hX₀⟩,
      fun X h1 _ h3 => hmax X h1 le_top h3⟩
  have hPart : IsArtinian R (R ⧸ P) :=
    climb hSLC L hLann L le_rfl Y P hLY
      (fun X _ hX => le_of_eq (hLess.eq_bot_of_disjoint (disjoint_iff.2 (by
        rw [inf_comm]; exact le_bot_iff.1 hX)))) haffY hYP
  -- `Y` is artinian
  have hYart : IsArtinian R Y := by
    let S' : Submodule R Y := L.comap Y.subtype
    rw [isArtinian_iff_submodule_quotient S']
    constructor
    · let f : S' →ₗ[R] L := LinearMap.codRestrict L (Y.subtype.comp S'.subtype) fun x => x.2
      exact isArtinian_of_injective f fun x y hxy => by
        have h := congrArg (fun z : L => (z : M)) hxy
        exact Subtype.ext (Subtype.ext h)
    · exact isArtinian_of_finite_of_annihilated P (Y ⧸ S') fun p hp y => by
        obtain ⟨y, rfl⟩ := S'.mkQ_surjective y
        rw [← map_smul]
        exact (Submodule.Quotient.mk_eq_zero S').2 (hYP y.2 p hp)
  -- `R / ann Y` is artinian
  have hYann : IsArtinian R (R ⧸ relAnn ⊥ Y) := by
    set A := relAnn ⊥ Y
    have hAP : A ≤ P := by
      rw [← haffY.relAnn_eq hLY (le_inf hYP le_rfl)]
      intro r hr y hy
      rw [show r • y = 0 from (mem_bot R).1 (hr y hy)]
      exact L.zero_mem
    let S' : Submodule R (R ⧸ A) := Submodule.map A.mkQ P
    rw [isArtinian_iff_submodule_quotient S']
    constructor
    · have : Module.Finite R S' := inferInstance
      refine isArtinian_of_finite_of_annihilated (relAnn ⊥ L) S' fun a ha x => ?_
      obtain ⟨x, hx⟩ := x
      obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hx
      apply Subtype.ext
      show a • A.mkQ p = 0
      rw [← map_smul, mkQ_apply, Submodule.Quotient.mk_eq_zero]
      intro y hy
      rw [smul_eq_mul, mul_smul]
      exact ha _ (hYP hy p hp)
    · exact isArtinian_of_linearEquiv (Submodule.quotientQuotientEquivQuotient A P hAP).symm
  exact hLmax Y ⟨hYart, hYann⟩ hLY

/-! ### Maximal two-sided ideals -/

/-- A **maximal two-sided ideal**. -/
def IsMaximalTwoSided (Q : Ideal R) : Prop :=
  Q.IsTwoSided ∧ Q ≠ ⊤ ∧ ∀ I : Ideal R, I.IsTwoSided → Q < I → I = ⊤

private lemma isTwoSided_sup' (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided] :
    (I ⊔ J).IsTwoSided :=
  ⟨fun b ha => by
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_sup.1 ha
    rw [add_mul]
    exact add_mem (mem_sup_left (I.mul_mem_right b hi)) (mem_sup_right (J.mul_mem_right b hj))⟩

/-- Maximal two-sided ideals contain the Jacobson radical (paper, proof of `thm:slcequiv`). -/
theorem IsMaximalTwoSided.jacobson_le {Q : Ideal R} (hQ : IsMaximalTwoSided Q) :
    Ring.jacobson R ≤ Q := by
  obtain ⟨hQ2, hne, hmax⟩ := hQ
  by_contra hJ
  have := isTwoSided_sup' Q (Ring.jacobson R)
  have htop := hmax _ this (lt_of_le_of_ne le_sup_left fun hEq => hJ (hEq ▸ le_sup_right))
  obtain ⟨q, hq, j, hj, hqj⟩ := mem_sup.1 (htop ▸ mem_top : (1 : R) ∈ Q ⊔ Ring.jacobson R)
  obtain ⟨v, hv, -⟩ := exists_inv_mul_add_one hj (-1)
  have hq' : q = -1 * j + 1 := by rw [neg_one_mul, ← hqj]; abel
  apply hne
  rw [eq_top_iff]
  intro x _
  have h1 : (1 : R) ∈ Q := hv ▸ Q.mul_mem_left v (hq' ▸ hq)
  simpa using Q.mul_mem_left x h1

/-- Maximal two-sided ideals are prime. -/
theorem IsMaximalTwoSided.isPrimeTwoSided {Q : Ideal R} (hQ : IsMaximalTwoSided Q) :
    IsPrimeTwoSided Q := by
  obtain ⟨hQ2, hne, hmax⟩ := hQ
  refine isPrimeTwoSided_iff.2 ⟨hne, fun a b hab => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  have key : ∀ x : R, x ∉ Q → ∃ q ∈ Q, ∃ t ∈ twoSidedSpan x, q + t = 1 := by
    intro x hx
    have := isTwoSided_sup' Q (twoSidedSpan x)
    have htop := hmax _ this (lt_of_le_of_ne le_sup_left fun hEq =>
      hx (hEq ▸ mem_sup_right (mem_twoSidedSpan_self x)))
    exact mem_sup.1 (htop ▸ mem_top : (1 : R) ∈ Q ⊔ twoSidedSpan x)
  obtain ⟨q₁, hq₁, t₁, ht₁, h₁⟩ := key a ha
  obtain ⟨q₂, hq₂, t₂, ht₂, h₂⟩ := key b hb
  -- `(RaR)(RbR) ⊆ Q`
  let T₂ : Submodule R R :=
    { carrier := {y | ∀ r, a * r * y ∈ Q}
      add_mem' := fun hx hy r => by rw [mul_add]; exact Q.add_mem (hx r) (hy r)
      zero_mem' := fun r => by simp
      smul_mem' := fun c y hy r => by
        rw [smul_eq_mul, ← mul_assoc, mul_assoc a]
        exact hy (r * c) }
  have hbT₂ : twoSidedSpan b ≤ T₂ := span_le.2 fun _ ⟨s, hs⟩ r => by
    rw [← hs, ← mul_assoc]
    exact Q.mul_mem_right s (hab r)
  let T₁ : Submodule R R :=
    { carrier := {x | ∀ y ∈ twoSidedSpan b, x * y ∈ Q}
      add_mem' := fun hx hy y hyb => by rw [add_mul]; exact Q.add_mem (hx y hyb) (hy y hyb)
      zero_mem' := fun y _ => by simp
      smul_mem' := fun c x hx y hyb => by
        rw [smul_eq_mul, mul_assoc]
        exact Q.mul_mem_left c (hx y hyb) }
  have haT₁ : twoSidedSpan a ≤ T₁ := span_le.2 fun _ ⟨r, hr⟩ y hyb => by
    rw [← hr]
    exact hbT₂ hyb r
  have h1 : (1 : R) ∈ Q := by
    have e : (1 : R) = q₁ * (q₂ + t₂) + t₁ * q₂ + t₁ * t₂ := by
      calc (1 : R) = (q₁ + t₁) * (q₂ + t₂) := by rw [h₁, h₂, one_mul]
        _ = q₁ * (q₂ + t₂) + t₁ * q₂ + t₁ * t₂ := by noncomm_ring
    rw [e]
    exact Q.add_mem (Q.add_mem (Q.mul_mem_right _ hq₁) (Q.mul_mem_left _ hq₂)) (haT₁ ht₁ t₂ ht₂)
  exact hne (eq_top_iff.2 fun x _ => by simpa using Q.mul_mem_left x h1)

/-- A prime with `R/P` a semisimple `R`-module is a maximal two-sided ideal. -/
theorem isMaximalTwoSided_of_isSemisimpleModule {P : Ideal R} [P.IsTwoSided]
    (hP : IsPrimeTwoSided P) [IsSemisimpleModule R (R ⧸ P)] : IsMaximalTwoSided P :=
  ⟨inferInstance, hP.ne_top, fun _ _ hPI => eq_top_of_lt_of_isSemisimpleModule hP hPI⟩

/-- Over any ring, `J ≤ P` makes `J` annihilate `R ⧸ P`. -/
theorem jacobson_le_annihilator_quotient {P : Ideal R} [P.IsTwoSided] (h : Ring.jacobson R ≤ P) :
    Ring.jacobson R ≤ Module.annihilator R (R ⧸ P) := fun j hj => by
  rw [Module.mem_annihilator]
  intro y
  obtain ⟨y, rfl⟩ := P.mkQ_surjective y
  rw [← map_smul, mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
  exact P.mul_mem_right y (h hj)

/-- In a semilocal left noetherian ring, `R ⧸ Q` is artinian for every `Q ⊇ J`. -/
theorem IsSemilocalRing.isArtinian_quotient_of_jacobson_le [IsSemilocalRing R] {Q : Ideal R}
    [Q.IsTwoSided] (h : Ring.jacobson R ≤ Q) : IsArtinian R (R ⧸ Q) :=
  IsSemilocalRing.isArtinian_of_jacobson_le (jacobson_le_annihilator_quotient h)

/-- **Maximal ideals of a semilocal ring** (paper, proof of `thm:slcequiv`): a two-sided ideal is
maximal iff it is a prime containing `J`. -/
theorem IsSemilocalRing.isMaximalTwoSided_iff [IsSemilocalRing R] {Q : Ideal R} [Q.IsTwoSided] :
    IsMaximalTwoSided Q ↔ IsPrimeTwoSided Q ∧ Ring.jacobson R ≤ Q := by
  refine ⟨fun h => ⟨h.isPrimeTwoSided, h.jacobson_le⟩, fun ⟨hP, hJ⟩ => ?_⟩
  have : IsSemisimpleModule R (R ⧸ Q) :=
    IsSemilocalRing.isSemisimpleModule_of_jacobson_le (jacobson_le_annihilator_quotient hJ)
  exact isMaximalTwoSided_of_isSemisimpleModule hP

/-- In a semilocal ring noetherian ring, the maximal two-sided ideals are exactly the primes with
artinian factor ring. -/
theorem IsSemilocalRing.isMaximalTwoSided_iff_isArtinian [IsSemilocalRing R] {Q : Ideal R}
    [Q.IsTwoSided] : IsMaximalTwoSided Q ↔ IsPrimeTwoSided Q ∧ IsArtinian R (R ⧸ Q) := by
  refine ⟨fun h => ⟨h.isPrimeTwoSided,
    IsSemilocalRing.isArtinian_quotient_of_jacobson_le h.jacobson_le⟩, fun ⟨hP, hA⟩ => ?_⟩
  have : IsSemisimpleModule R (R ⧸ Q) := isSemisimpleModule_quotient_of_isArtinian hP
  exact isMaximalTwoSided_of_isSemisimpleModule hP

/-! ### Theorem `thm:slcequiv` -/

/-- Module JC kills the relative module `Z/B` by a power of `J` when its essential "first layer"
`U/B` is killed by an ideal `Q` with `R/Q` artinian. -/
theorem exists_jacobson_pow_le_relAnn (hJC : LeftModuleJC R) {M : Type u} [AddCommGroup M]
    [Module R M] {Q : Ideal R} [Q.IsTwoSided] [IsArtinian R (R ⧸ Q)] {B U Z : Submodule R M}
    (hZ : Z.FG) (hBU : B ≤ U) (hUZ : U ≤ Z) (hUQ : U ≤ annSub Q B)
    (hess : ∀ X, B ≤ X → X ≤ Z → X ⊓ U ≤ B → X ≤ B) :
    ∃ m : ℕ, Ring.jacobson R ^ m ≤ relAnn B Z := by
  set J := Ring.jacobson R
  let B' : Submodule R Z := B.comap Z.subtype
  let N := Z ⧸ B'
  have : Module.Finite R Z := Module.Finite.iff_fg.2 hZ
  let N₁ : Submodule R N := Submodule.map B'.mkQ (U.comap Z.subtype)
  have hN₁art : IsArtinian R N₁ := by
    refine isArtinian_of_finite_of_annihilated Q N₁ fun q hq y => ?_
    obtain ⟨y, hy⟩ := y
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hy
    apply Subtype.ext
    show q • B'.mkQ z = 0
    rw [← map_smul, mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hUQ hz q hq
  let gs : ℕ → Submodule R N₁ := fun n => (J ^ n • (⊤ : Submodule R N)).comap N₁.subtype
  have gs_anti : ∀ m n, m ≤ n → gs n ≤ gs m := fun m n hmn =>
    comap_mono (Submodule.smul_mono_left (Ideal.pow_le_pow_right hmn))
  let g : ℕ →o (Submodule R N₁)ᵒᵈ :=
    ⟨fun n => OrderDual.toDual (gs n), fun m n hmn => gs_anti m n hmn⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes g
  have hn' : ∀ m, n ≤ m → gs n = gs m := fun m hm => congrArg OrderDual.ofDual (hn m hm)
  have hJC' := hJC N inferInstance
  have hgn : (J ^ n • (⊤ : Submodule R N)) ⊓ N₁ = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxT, hxN₁⟩
    have hxn : (⟨x, hxN₁⟩ : N₁) ∈ gs n := hxT
    have hmem : ∀ k, x ∈ J ^ k • (⊤ : Submodule R N) := by
      intro k
      rcases le_total k n with hkn | hnk
      · exact gs_anti k n hkn hxn
      · have : (⟨x, hxN₁⟩ : N₁) ∈ gs k := (hn' k hnk) ▸ hxn
        exact this
    have : x ∈ ⨅ k : ℕ, J ^ k • (⊤ : Submodule R N) := mem_iInf _ |>.2 hmem
    rw [hJC'] at this
    exact this
  -- `Jⁿ N = 0` by essentiality of `N₁`
  set T := J ^ n • (⊤ : Submodule R N)
  have hT : T = ⊥ := by
    let X : Submodule R M := Submodule.map Z.subtype (T.comap B'.mkQ)
    have hBX : B ≤ X := fun b hb => by
      have h0 : B'.mkQ (⟨b, hUZ (hBU hb)⟩ : Z) = 0 := (Submodule.Quotient.mk_eq_zero B').2 hb
      refine ⟨⟨b, hUZ (hBU hb)⟩, ?_, rfl⟩
      show B'.mkQ _ ∈ T
      rw [h0]
      exact T.zero_mem
    have hXZ : X ≤ Z := by
      rintro _ ⟨z, -, rfl⟩
      exact z.2
    have hXU : X ⊓ U ≤ B := by
      rintro _ ⟨⟨z, hzT, rfl⟩, hzU⟩
      have h0 : B'.mkQ z ∈ T ⊓ N₁ := ⟨hzT, mem_map_of_mem hzU⟩
      rw [hgn, mem_bot] at h0
      exact (Submodule.Quotient.mk_eq_zero B').1 h0
    have hXB := hess X hBX hXZ hXU
    rw [eq_bot_iff]
    intro t ht
    obtain ⟨z, rfl⟩ := B'.mkQ_surjective t
    rw [mem_bot]
    exact (Submodule.Quotient.mk_eq_zero B').2 (hXB ⟨z, ht, rfl⟩)
  refine ⟨n, fun r hr z hz => ?_⟩
  have h0 : r • B'.mkQ ⟨z, hz⟩ ∈ T := Submodule.smul_mem_smul hr mem_top
  rw [hT, mem_bot, ← map_smul] at h0
  exact (Submodule.Quotient.mk_eq_zero B').1 h0

/-- **Theorem `thm:slcequiv`, "only if"** (elementary; no Main Lemma, no Krull symmetry), left
mirror: over a semilocal ring noetherian on both sides, left `(◇)` implies the second layer
condition at every maximal two-sided ideal. -/
theorem IsSemilocalRing.leftSLC_of_leftDiamond [IsSemilocalRing R] (h : LeftDiamond R)
    {Q : Ideal R} [Q.IsTwoSided] (hQ : IsMaximalTwoSided Q) : LeftSLC Q := by
  rintro M _ _ P _ B U Z hZ hset - ⟨hPQ, -⟩
  have hJC := leftModuleJC_of_leftDiamond h
  have : IsArtinian R (R ⧸ Q) := IsSemilocalRing.isArtinian_quotient_of_jacobson_le hQ.jacobson_le
  obtain ⟨m, hm⟩ := exists_jacobson_pow_le_relAnn hJC hZ hset.le hset.lt.le hset.U_le_annSub
    hset.essential
  have hPprime := hset.isPrime_P
  have hJP : Ring.jacobson R ≤ P :=
    hPprime.isSemiprimeTwoSided.le_of_pow_le (hm.trans hset.relAnn_le_P)
  have hPmax : IsMaximalTwoSided P := IsSemilocalRing.isMaximalTwoSided_iff.2 ⟨hPprime, hJP⟩
  exact hQ.2.1 (hPmax.2.2 Q inferInstance hPQ)

/-- **Theorem `thm:slcequiv`, "if"** (= `thm:slcdiamond`, via `slcfinite`), left mirror. -/
theorem IsSemilocalRing.leftDiamond_of_leftSLC [IsSemilocalRing R]
    (h : ∀ Q : Ideal R, ∀ _ : Q.IsTwoSided, IsMaximalTwoSided Q → LeftSLC Q) : LeftDiamond R := by
  have hSLC : SLCAtArtinianPrimes R := fun Q hQ2 hQ hA =>
    h Q hQ2 (IsSemilocalRing.isMaximalTwoSided_iff_isArtinian.2 ⟨hQ, hA⟩)
  intro W _ _ hfin ⟨S, hS, hSess⟩
  refine slcfinite hSLC S hSess ?_
  have hJ : Ring.jacobson R ≤ relAnn ⊥ S := fun j hj x hx => by
    have := (Module.mem_annihilator.1 (jacobson_le_annihilator_of_isSimpleModule (R := R) (M := S) hj))
      ⟨x, hx⟩
    rw [mem_bot]
    exact congrArg Subtype.val this
  have : IsArtinian R (R ⧸ Ring.jacobson R) :=
    IsSemilocalRing.isArtinian_quotient_of_jacobson_le le_rfl
  exact isArtinian_quot_mono hJ

/-- **Theorem `thm:slcequiv`** (left mirror): a semilocal ring noetherian on both sides satisfies
left `(◇)` iff every maximal two-sided ideal satisfies the left second layer condition. -/
theorem IsSemilocalRing.leftDiamond_iff_leftSLC [IsSemilocalRing R] :
    LeftDiamond R ↔ ∀ Q : Ideal R, ∀ _ : Q.IsTwoSided, IsMaximalTwoSided Q → LeftSLC Q :=
  ⟨fun h Q _ hQ => IsSemilocalRing.leftSLC_of_leftDiamond h hQ,
    IsSemilocalRing.leftDiamond_of_leftSLC⟩

/-- **Theorem `thm:slcdiamond`** (left mirror): under the second layer condition at the maximal
ideals, a semilocal ring noetherian on both sides satisfies `(◇)`, module JC, and `J` has the AR
property (with `thm:semilocalAR`). -/
theorem IsSemilocalRing.slcdiamond [IsSemilocalRing R]
    (h : ∀ Q : Ideal R, ∀ _ : Q.IsTwoSided, IsMaximalTwoSided Q → LeftSLC Q) :
    LeftDiamond R ∧ LeftModuleJC R ∧ LeftAR R (Ring.jacobson R) := by
  have hD := IsSemilocalRing.leftDiamond_of_leftSLC h
  have tfae := IsSemilocalRing.leftAR_tfae (R := R)
  exact ⟨hD, (tfae.out 3 4).2 hD, (tfae.out 1 4).2 hD⟩

end JacobsonConjecture
