/-
Copyright: see repository README.

# The dimension-free witness (paper Theorem `thm:dimfree`)

* `dev_le_dev_Icc`: the deviation of a subinterval `[c,d] ⊆ [a,b]` is at most its deviation inside
  the poset `Set.Icc a b`.
* `kdim_subquotient`: `Kdim (K ⧸ D) = dev [D, K]` for submodules `D ≤ K`.
* `dev_lt_of_mul_regular` (the Krull-dimension core of `thm:dimfree`, for left ideals of any
  left noetherian ring `S`): let `H ≤ K` and `D` be left ideals and `d₀ ∈ S` with `H d₀ = 0`,
  `x ∈ K, x d₀ ∈ H ⇒ x ∈ H`, `K d₀ ⊆ D ⊆ K`, `D ∩ H = 0`. If `Kdim H < d` and `lK S ≤ d`, then
  `Kdim (K ⧸ D) < d`. (The paper's `S` is `Rᵐᵒᵖ`, `K = Jᵏ`, `D = 𝔡`.)
* `exists_dimfree_submodule`: a right ideal `𝔡` with `d₀ Jᵏ ⊆ 𝔡 ⊆ Jᵏ`, `𝔡 ∩ H = 0`, maximal with
  these properties, exists.
* `dimfree` (**Theorem `thm:dimfree`**, right-module statement as in the paper): let `R` be
  noetherian on both sides, `H`, `A` two-sided ideals with `H ⊆ Jᵏ`, `H ⊆ A`, and `d₀` with
  (s′) `r.ann_{R/A}(d₀') = 0`, (AR_A) `A ∩ Jᵏ ⊆ H`. For every right ideal
  `𝔡` with `d₀ Jᵏ ⊆ 𝔡 ⊆ Jᵏ` and `𝔡 ∩ H = 0`, the right module `W = Jᵏ/𝔡` satisfies
  `Kdim W < d` whenever (a_d) `rK(R/Q) < d` (`Q = r.ann H`) and `rK R ≤ d`.
  (For finite `d` the paper writes `≤ d − 1`.)
* `dimfree_witness`: if moreover `H ⊆ Jⁿ` for all `n`, the image of `H` in `W` lies in
  `W Jⁿ` for every `n` and is nonzero: `⋂ₙ W Jⁿ ⊇ (H + 𝔡)/𝔡 ≠ 0`.
-/
import KdimTools
import MinimalKdim

universe u

namespace JacobsonConjecture

open Deviation Submodule Function MulOpposite Ideal

theorem dev_le_dev_Icc {L : Type u} [PartialOrder L] {a b c d : L} (hac : a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ b) :
    dev c d ≤ dev (⟨c, hac, hcd.trans hdb⟩ : Set.Icc a b) ⟨d, hac.trans hcd, hdb⟩ := by
  classical
  refine dev_le_dev_of_imp fun _ h => ?_
  let φ : L → Set.Icc a b := fun t =>
    if ht : a ≤ t ∧ t ≤ b then ⟨t, ht⟩ else ⟨c, hac, hcd.trans hdb⟩
  have hφ : ∀ t (ht : a ≤ t ∧ t ≤ b), φ t = ⟨t, ht⟩ := fun t ht => by simp [φ, ht.1, ht.2]
  refine DevLE.of_map φ hcd (fun s t h1 h2 h3 => ?_) (fun s t h1 h2 h3 he => ?_) ?_
  · rw [hφ s ⟨hac.trans h1, (h2.trans h3).trans hdb⟩, hφ t ⟨(hac.trans h1).trans h2, h3.trans hdb⟩]
    exact h2
  · rw [hφ s ⟨hac.trans h1, (h2.trans h3).trans hdb⟩,
      hφ t ⟨(hac.trans h1).trans h2, h3.trans hdb⟩] at he
    exact congrArg Subtype.val he
  · rw [hφ c ⟨hac, hcd.trans hdb⟩, hφ d ⟨hac.trans hcd, hdb⟩]
    exact h

/-- `Kdim (K ⧸ D) = dev [D, K]`. -/
theorem kdim_subquotient {S : Type*} [Ring S] {M : Type u} [AddCommGroup M] [Module S M]
    (K D : Submodule S M) (hDK : D ≤ K) :
    kdim S (↥K ⧸ D.comap K.subtype) = dev D K := by
  rw [kdim_quotient]
  apply le_antisymm
  · have h := dev_le_of_map (Submodule.map K.subtype) (x := D.comap K.subtype) (y := ⊤) le_top
      (fun s t _ hst _ => map_mono hst)
      (fun s t _ _ _ he => map_injective_of_injective K.injective_subtype he)
    rwa [map_comap_subtype, inf_eq_right.2 hDK, map_subtype_top] at h
  · have h := dev_le_of_map (Submodule.comap K.subtype) (x := D) (y := K) hDK
      (fun s t _ hst _ => comap_mono hst)
      (fun s t _ hst ht he => by
        have := congrArg (map K.subtype) he
        rwa [map_comap_subtype, map_comap_subtype, inf_eq_right.2 (hst.trans ht),
          inf_eq_right.2 ht] at this)
    rwa [comap_subtype_self] at h

/-- **Krull-dimension core of `thm:dimfree`** (left ideals of a left noetherian ring `S`). -/
theorem dev_lt_of_mul_regular {S : Type u} [Ring S] [IsNoetherianRing S] {H K D : Ideal S}
    (hHK : H ≤ K) {d₀ : S}
    (hreg : ∀ x ∈ K, x * d₀ ∈ H → x ∈ H) (hDK : D ≤ K) (hKD : ∀ x ∈ K, x * d₀ ∈ D)
    (hDH : D ⊓ H = ⊥) {d : WithTop (WithBot Ordinal.{u})} (hH : kdim S H < d)
    (hK : lK S ≤ d) : dev D K < d := by
  let f : S →ₗ[S] S := LinearMap.toSpanSingleton S S d₀
  have hf : ∀ x, f x = x * d₀ := fun x => by simp [f]
  let D₀ : Ideal S := Submodule.map f K
  have hD₀D : D₀ ≤ D := Submodule.map_le_iff_le_comap.2 fun x hx => by
    rw [Submodule.mem_comap, hf]
    exact hKD x hx
  have hD₀K : D₀ ≤ K := hD₀D.trans hDK
  have hD₀H : D₀ ⊓ H = ⊥ := eq_bot_iff.2 ((inf_le_inf_right H hD₀D).trans hDH.le)
  have hdbot : (⊥ : WithTop (WithBot Ordinal.{u})) < d := lt_of_le_of_lt bot_le hH
  refine lt_of_le_of_lt (dev_mono_interval hD₀D hDK le_rfl) ?_
  rw [dev_eq_max (le_sup_left : D₀ ≤ D₀ ⊔ H) (sup_le hD₀K hHK)]
  refine max_lt ?_ ?_
  · -- `[D₀, D₀ + H] ≅ [0, H]` since `D₀ ∩ H = 0`
    refine lt_of_le_of_lt ?_ hH
    rw [kdim_submodule]
    refine dev_le_dev_of_imp fun α h => ?_
    have h' : DevLE α (D₀ ⊓ H) ((D₀ ⊔ H) ⊓ H) := by
      rwa [hD₀H, inf_eq_right.2 (le_sup_right : H ≤ D₀ ⊔ H)]
    have := devLE_lower (le_sup_left : D₀ ≤ D₀ ⊔ H) h'
    rwa [inf_eq_right.2 (le_sup_right : H ≤ D₀ ⊔ H)] at this
  · -- drop lemma for `N ↦ N d₀ + H` on `[H, K]`
    by_cases hHKeq : H = K
    · have : D₀ ⊔ H = K := le_antisymm (sup_le hD₀K hHK) (hHKeq ▸ le_sup_right)
      rw [this, (dev_eq_bot_iff).2 rfl]
      exact hdbot
    have hHK' : dev H K ≤ lK S := dev_mono_interval bot_le hHK le_top
    refine lt_of_lt_of_le (lt_of_lt_of_le ?_ hHK') hK
    let φ : Set.Icc H K → Set.Icc H K := fun N =>
      ⟨Submodule.map f N.1 ⊔ H, le_sup_right, sup_le (Submodule.map_le_iff_le_comap.2 fun x hx => by
        rw [Submodule.mem_comap, hf]
        exact hDK (hKD x (N.2.2 hx))) hHK⟩
    have key : ∀ N N' : Set.Icc H K, φ N' ≤ φ N → N' ≤ N := by
      intro N N' hle x hx
      have h1 : x * d₀ ∈ Submodule.map f N.1 ⊔ H :=
        hle (show x * d₀ ∈ Submodule.map f N'.1 ⊔ H from Submodule.mem_sup_left ⟨x, hx, hf x⟩)
      obtain ⟨y, hy, z, hz, hyz⟩ := mem_sup.1 h1
      obtain ⟨w, hw, rfl⟩ := hy
      have hz' : (x - w) * d₀ ∈ H := by
        rw [sub_mul, ← hf w, ← hyz, add_sub_cancel_left]
        exact hz
      have hxw : x - w ∈ H := hreg _ (K.sub_mem (N'.2.2 hx) (N.2.2 hw)) hz'
      have := N.1.add_mem (N.2.1 hxw) hw
      rwa [sub_add_cancel] at this
    have hsm : StrictMono φ :=
      Monotone.strictMono_of_injective (fun N N' h => sup_le_sup_right (Submodule.map_mono h) H)
        (fun N N' he => le_antisymm (key N' N he.le) (key N N' he.ge))
    let a : Set.Icc H K := ⟨H, le_rfl, hHK⟩
    let b : Set.Icc H K := ⟨K, hHK, le_rfl⟩
    have hdrop : dev (φ b) b < dev a b :=
      dev_lt_of_iterate hsm (φ b).2.2 (fun n => (φ^[n] b).2.1)
        (fun h => hHKeq (congrArg Subtype.val h)) (by rw [dev_Icc hHK]; exact dev_ne_top hHK)
    calc dev (D₀ ⊔ H) K ≤ dev (φ b) b :=
          dev_le_dev_Icc (a := H) (b := K) le_sup_right (sup_le hD₀K hHK) le_rfl
      _ < dev a b := hdrop
      _ = dev H K := dev_Icc hHK

section Paper

variable {R : Type u} [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]

omit [IsNoetherianRing R] in
/-- A right ideal `𝔡` with `d₀ Jᵏ ⊆ 𝔡 ⊆ Jᵏ` and `𝔡 ∩ H = 0`, maximal with these properties,
exists as soon as `d₀ Jᵏ ∩ H = 0`. (Right ideals are left ideals of `Rᵐᵒᵖ`; `K` is `Jᵏ`.) -/
theorem exists_dimfree_submodule (H K : Ideal R) [H.IsTwoSided] [K.IsTwoSided] {d₀ : R}
    (h0 : ∀ x ∈ K, d₀ * x ∈ H → d₀ * x = 0) :
    ∃ D : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, D ≤ opIdeal K ∧ (∀ x ∈ K, op (d₀ * x) ∈ D) ∧
      D ⊓ opIdeal H = ⊥ ∧
      ∀ D' : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, D ≤ D' → D' ≤ opIdeal K → D' ⊓ opIdeal H = ⊥ → D' = D := by
  let f : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (op d₀)
  have hf : ∀ x, f x = x * op d₀ := fun x => by simp [f]
  let D₀ := Submodule.map f (opIdeal K)
  have hD₀ : ∀ x ∈ K, op (d₀ * x) ∈ D₀ := fun x hx =>
    ⟨op x, mem_opIdeal.2 hx, by rw [hf, op_mul]⟩
  let 𝒮 : Set (Submodule Rᵐᵒᵖ Rᵐᵒᵖ) := {D | D₀ ≤ D ∧ D ≤ opIdeal K ∧ D ⊓ opIdeal H = ⊥}
  have hD₀K : D₀ ≤ opIdeal K := Submodule.map_le_iff_le_comap.2 fun x hx => by
    rw [Submodule.mem_comap, hf, mem_opIdeal, unop_mul, unop_op]
    exact K.mul_mem_left _ (mem_opIdeal.1 hx)
  have hD₀H : D₀ ⊓ opIdeal H = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨x, hx, rfl⟩, hxH⟩
    rw [hf] at hxH
    have hxH' : (x * op d₀).unop ∈ H := mem_opIdeal.1 hxH
    rw [unop_mul, unop_op] at hxH'
    rw [Submodule.mem_bot, hf]
    apply unop_injective
    rw [unop_mul, unop_op, unop_zero]
    exact h0 _ (mem_opIdeal.1 hx) hxH'
  obtain ⟨D, ⟨hD₀D, hDK, hDH⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian Rᵐᵒᵖ Rᵐᵒᵖ) 𝒮
      ⟨D₀, le_rfl, hD₀K, hD₀H⟩
  refine ⟨D, hDK, fun x hx => hD₀D (hD₀ x hx), hDH, fun D' hDD' hD'K hD'H => ?_⟩
  by_contra hne
  exact hmax D' ⟨hD₀D.trans hDD', hD'K, hD'H⟩ (lt_of_le_of_ne hDD' (Ne.symm hne))

/-- **Theorem `thm:dimfree`** (Krull-dimension statement). Hypotheses: `H ⊆ Jᵏ`, `H ⊆ A`,
(s′) `d₀ x ∈ A ⇒ x ∈ A`, (AR_A) `A ∩ Jᵏ ⊆ H`; `𝔡` a right ideal with
`d₀ Jᵏ ⊆ 𝔡 ⊆ Jᵏ`, `𝔡 ∩ H = 0`; (a_d) `rK (R ⧸ r.ann H) < d`; `rK R ≤ d`. Then the right module
`W = Jᵏ/𝔡` has `Kdim W < d`. -/
theorem dimfree (H A : Ideal R) [H.IsTwoSided] [A.IsTwoSided] (k : ℕ)
    (hHk : H ≤ Ring.jacobson R ^ k) (hHA : H ≤ A) {d₀ : R}
    (hs' : ∀ x : R, d₀ * x ∈ A → x ∈ A) (hAR : A ⊓ Ring.jacobson R ^ k ≤ H)
    (D : Submodule Rᵐᵒᵖ Rᵐᵒᵖ) (hDK : D ≤ opIdeal (Ring.jacobson R ^ k))
    (hKD : ∀ x ∈ Ring.jacobson R ^ k, op (d₀ * x) ∈ D) (hDH : D ⊓ opIdeal H = ⊥)
    {d : WithTop (WithBot Ordinal.{u})} (had : rK (R ⧸ rann H) < d) (hd : rK R ≤ d) :
    kdim Rᵐᵒᵖ (↥(opIdeal (Ring.jacobson R ^ k)) ⧸
      D.comap (opIdeal (Ring.jacobson R ^ k)).subtype) < d := by
  rw [kdim_subquotient _ _ hDK]
  refine dev_lt_of_mul_regular (H := opIdeal H) (d₀ := op d₀) (fun x hx => mem_opIdeal.2 (hHk
    (mem_opIdeal.1 hx))) ?_ hDK ?_ hDH (by rwa [kdim_opIdeal_eq]) hd
  · intro x hx hxH
    rw [mem_opIdeal, unop_mul, unop_op] at hxH
    have hxA : x.unop ∈ A := hs' _ (hHA hxH)
    exact mem_opIdeal.2 (hAR ⟨hxA, mem_opIdeal.1 hx⟩)
  · intro x hx
    have := hKD x.unop (mem_opIdeal.1 hx)
    rwa [op_mul, op_unop] at this

omit [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] in
/-- **Theorem `thm:dimfree`** (witness statement): if `H ⊆ Jⁿ` for all `n`, then for every
`h ∈ H` the image of `h` in `W = Jᵏ/𝔡` lies in `W Jⁿ` for all `n`, and it is nonzero when
`h ≠ 0` (since `𝔡 ∩ H = 0`). Here `W Jⁿ` is `J(Rᵐᵒᵖ)ⁿ • W`. -/
theorem dimfree_witness (H : Ideal R) (k : ℕ) (hHn : ∀ n, H ≤ Ring.jacobson R ^ n)
    [H.IsTwoSided] (D : Submodule Rᵐᵒᵖ Rᵐᵒᵖ) (hDH : D ⊓ opIdeal H = ⊥) {h : R} (hh : h ∈ H) :
    let K := opIdeal (Ring.jacobson R ^ k)
    let hK : op h ∈ K := mem_opIdeal.2 (by rw [unop_op]; exact hHn k hh)
    (∀ n, Submodule.Quotient.mk (p := D.comap K.subtype) (⟨op h, hK⟩ : K) ∈
      (Ring.jacobson Rᵐᵒᵖ) ^ n • (⊤ : Submodule Rᵐᵒᵖ (↥K ⧸ D.comap K.subtype))) ∧
    (h ≠ 0 → Submodule.Quotient.mk (p := D.comap K.subtype) (⟨op h, hK⟩ : K) ≠ 0) := by
  intro K hK
  let JR := Ring.jacobson Rᵐᵒᵖ
  let W := ↥K ⧸ D.comap K.subtype
  have hpowK : ∀ n, Ring.jacobson R ^ (k + n) ≤ Ring.jacobson R ^ k := fun n =>
    Ideal.pow_le_pow_right (Nat.le_add_right k n)
  have claim : ∀ n, ∀ x ∈ Ring.jacobson R ^ (k + n), ∀ hx : op x ∈ K,
      Submodule.Quotient.mk (p := D.comap K.subtype) (⟨op x, hx⟩ : K) ∈
        JR ^ n • (⊤ : Submodule Rᵐᵒᵖ W) := by
    intro n
    induction n with
    | zero =>
      intro x _ hx
      rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]
      exact Submodule.mem_top
    | succ n ih =>
      intro x hx
      have hx' : x ∈ Ring.jacobson R ^ (k + n) * Ring.jacobson R := by
        rw [← Submodule.pow_succ]
        exact hx
      let C : R → Prop := fun x => ∃ hx : op x ∈ K,
        Submodule.Quotient.mk (p := D.comap K.subtype) (⟨op x, hx⟩ : K) ∈
          JR ^ (n + 1) • (⊤ : Submodule Rᵐᵒᵖ W)
      have hC : C x := by
        refine Submodule.mul_induction_on hx' ?_ ?_
        · intro a ha b hb
          have haK : op a ∈ K := mem_opIdeal.2 (by rw [unop_op]; exact hpowK n ha)
          have habK : op (a * b) ∈ K := mem_opIdeal.2 (by
            rw [unop_op]; exact IsTwoSided.mul_mem_of_left b (hpowK n ha))
          refine ⟨habK, ?_⟩
          have heq : (⟨op (a * b), habK⟩ : K) = op b • (⟨op a, haK⟩ : K) := by
            apply Subtype.ext
            simp [op_mul]
          rw [heq, Submodule.Quotient.mk_smul, Ideal.IsTwoSided.pow_succ, Submodule.mul_smul]
          exact Submodule.smul_mem_smul (op_mem_jacobson hb) (ih a ha haK)
        · rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
          have hxy : op (x + y) ∈ K := by rw [op_add]; exact K.add_mem hx hy
          refine ⟨hxy, ?_⟩
          have heq : (⟨op (x + y), hxy⟩ : K) = ⟨op x, hx⟩ + ⟨op y, hy⟩ := by
            apply Subtype.ext
            simp [op_add]
          rw [heq, Submodule.Quotient.mk_add]
          exact add_mem hx' hy'
      intro hxK
      obtain ⟨_, hmem⟩ := hC
      exact hmem
  refine ⟨fun n => claim n h (hHn _ hh) hK, fun h0 hzero => h0 ?_⟩
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, subtype_apply] at hzero
  have : op h ∈ D ⊓ opIdeal H := ⟨hzero, mem_opIdeal.2 (by rw [unop_op]; exact hh)⟩
  rw [hDH, Submodule.mem_bot] at this
  exact op_injective (by simpa using this)

end Paper

end JacobsonConjecture
