/-
Copyright: see repository README.

# Annihilator embeddings and the annihilators of the heart (paper §`sec:min`)

* `exists_finset_ker_eq_leftAnn`, `exists_injective_quotient_leftAnn` (the embedding used in
  `prop:Htf`, `thm:gm`, `thm:finann` and `prop:faithsmall`; left mirror of "`R/r.ann(Y)` embeds in
  `Yᵗ`"): if `R` is right noetherian and `Y` a left ideal, there are `y₁, …, y_t ∈ Y` with
  `l.ann(Y) = ⋂ l.ann(yᵢ)`, so `x ↦ (x yᵢ)ᵢ` embeds `R ⧸ l.ann(Y)` in `Yᵗ` as left modules.
* `IsPrimeRing.leftAnn_eq_bot`, `IsPrimeRing.exists_injective_pi` (`prop:faithsmall`, first
  step, left mirror): in a prime ring a nonzero left ideal `Y` has `l.ann(Y) = 0`, so
  `R ↪ Yᵗ` when `R` is right noetherian.
* `rann_heart_prime`, `isPrimeTwoSided_rann_heart`, `isPrimeTwoSided_lann_heart`
  (**Proposition `prop:min`(c)**, for `Q = r.ann(H)` and `P = l.ann(H)`).
* `leftAnn_eq_lann_of_le_heart` (**Proposition `prop:RvsRb`(a)**, left half): a nonzero left
  submodule `L ⊆ H` has `l.ann(L) = P`.
* `isArtinian_heart` (**Proposition `prop:semilocalmin`**, last assertion, left side): in a
  semilocal left noetherian ring, an ideal `H` with `J H = 0` has finite length as a left module.
-/
import Heart
import PrimeIdeals
import Semilocal

namespace JacobsonConjecture

open Ideal

section Embedding

variable {R : Type*} [Ring R]

/-- For `x : R`, the left ideal `{z : Rᵐᵒᵖ | x * z.unop = 0}` of `Rᵐᵒᵖ` (a right ideal of `R`). -/
def rightKill (x : R) : Ideal Rᵐᵒᵖ where
  carrier := {z | x * z.unop = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, MulOpposite.unop_add, mul_add] at ha hb ⊢
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c z hz
    simp only [Set.mem_ofPred_eq, smul_eq_mul, MulOpposite.unop_mul] at hz ⊢
    rw [← mul_assoc, hz, zero_mul]

/-- In a right noetherian ring every left ideal `Y` contains a finite set `s` with
`l.ann(Y) = ⋂_{y ∈ s} l.ann(y)`. -/
theorem exists_finset_leftAnn [IsNoetherianRing Rᵐᵒᵖ] (Y : Ideal R) :
    ∃ s : Finset R, (↑s : Set R) ⊆ Y ∧
      ∀ x : R, (∀ y ∈ s, x * y = 0) → x ∈ leftAnn (Y : Set R) := by
  classical
  let F : Set (Ideal Rᵐᵒᵖ) := {I | ∃ s : Finset R, (↑s : Set R) ⊆ Y ∧
    I = Submodule.span Rᵐᵒᵖ (MulOpposite.op '' (s : Set R))}
  obtain ⟨M0, ⟨s, hsY, rfl⟩, hmax⟩ :=
    (set_has_maximal_iff_noetherian (R := Rᵐᵒᵖ) (M := Rᵐᵒᵖ)).2 inferInstance F
      ⟨_, ∅, by simp, rfl⟩
  refine ⟨s, hsY, fun x hx => ?_⟩
  have hspan : Submodule.span Rᵐᵒᵖ (MulOpposite.op '' (s : Set R)) ≤ rightKill x := by
    rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact hx y hy
  rw [mem_leftAnn]
  intro y hy
  have hins : (↑(insert y s) : Set R) ⊆ Y := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hy hsY
  have heq : Submodule.span Rᵐᵒᵖ (MulOpposite.op '' (↑(insert y s) : Set R)) =
      Submodule.span Rᵐᵒᵖ (MulOpposite.op '' (s : Set R)) := by
    by_contra hne
    refine hmax _ ⟨insert y s, hins, rfl⟩ (lt_of_le_of_ne ?_ (Ne.symm hne))
    exact Submodule.span_mono (Set.image_mono (by simp))
  have hy' : MulOpposite.op y ∈ Submodule.span Rᵐᵒᵖ (MulOpposite.op '' (s : Set R)) := by
    rw [← heq]
    exact Submodule.subset_span ⟨y, by simp, rfl⟩
  exact hspan hy'

/-- The map `x ↦ (x y)_{y ∈ s}` from `R` to `Y^s`, for `s ⊆ Y`. -/
def toPiLeftIdeal (Y : Ideal R) (s : Finset R) (hs : (↑s : Set R) ⊆ Y) : R →ₗ[R] (s → Y) :=
  LinearMap.pi fun i => LinearMap.toSpanSingleton R Y ⟨i, hs i.2⟩

lemma toPiLeftIdeal_apply (Y : Ideal R) (s : Finset R) (hs : (↑s : Set R) ⊆ Y) (x : R) (i : s) :
    ((toPiLeftIdeal Y s hs x) i : R) = x * i := rfl

/-- **The annihilator embedding** (left mirror of "`R/r.ann(Y)` embeds in `Yᵗ`"): in a right
noetherian ring, for a left ideal `Y` there is a finite `s ⊆ Y` such that `x ↦ (x y)_{y ∈ s}`
has kernel exactly `l.ann(Y)`. -/
theorem exists_finset_ker_eq_leftAnn [IsNoetherianRing Rᵐᵒᵖ] (Y : Ideal R) :
    ∃ (s : Finset R) (hs : (↑s : Set R) ⊆ Y),
      LinearMap.ker (toPiLeftIdeal Y s hs) = leftAnn (Y : Set R) := by
  obtain ⟨s, hs, hann⟩ := exists_finset_leftAnn Y
  refine ⟨s, hs, le_antisymm (fun x hx => hann x fun y hy => ?_) fun x hx => ?_⟩
  · have := congrArg Subtype.val (congrFun (LinearMap.mem_ker.1 hx) ⟨y, hy⟩)
    simpa [toPiLeftIdeal_apply] using this
  · rw [LinearMap.mem_ker]
    funext i
    apply Subtype.ext
    rw [toPiLeftIdeal_apply]
    exact (mem_leftAnn.1 hx) _ (hs i.2)

/-- **`R ⧸ l.ann(Y)` embeds in `Yᵗ`** (as left modules) for a left ideal `Y` of a right
noetherian ring. With `Y = H` this is the first step of `prop:Htf`; with `Y` the socle it is the
embedding in the proof of `thm:gm`. -/
theorem exists_injective_quotient_leftAnn [IsNoetherianRing Rᵐᵒᵖ] (Y : Ideal R) :
    ∃ s : Finset R, ∃ f : (R ⧸ leftAnn (Y : Set R)) →ₗ[R] (s → Y), Function.Injective f := by
  obtain ⟨s, hs, hker⟩ := exists_finset_ker_eq_leftAnn Y
  refine ⟨s, (leftAnn (Y : Set R)).liftQ (toPiLeftIdeal Y s hs) hker.ge, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.liftQ_apply] at hq
  rw [Submodule.Quotient.mk_eq_zero, ← hker]
  exact hq

/-- In a prime ring a nonzero left ideal has zero left annihilator. -/
theorem IsPrimeRing.leftAnn_eq_bot (hR : IsPrimeRing R) {Y : Ideal R} (hY : Y ≠ ⊥) :
    leftAnn (Y : Set R) = ⊥ := by
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hY
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  rcases (isPrimeRing_iff.1 hR).2 x y (fun r => by
    rw [mul_assoc]; exact (mem_leftAnn.1 hx) _ (Y.mul_mem_left r hy)) with h | h
  · exact h
  · exact absurd h hy0

/-- **`prop:faithsmall`, first step** (left mirror): a prime right noetherian ring embeds in
`Yᵗ` for every nonzero left ideal `Y`. -/
theorem IsPrimeRing.exists_injective_pi [IsNoetherianRing Rᵐᵒᵖ] (hR : IsPrimeRing R)
    {Y : Ideal R} (hY : Y ≠ ⊥) :
    ∃ s : Finset R, ∃ f : R →ₗ[R] (s → Y), Function.Injective f := by
  obtain ⟨s, hs, hker⟩ := exists_finset_ker_eq_leftAnn Y
  refine ⟨s, toPiLeftIdeal Y s hs, ?_⟩
  rw [← LinearMap.ker_eq_bot, hker, hR.leftAnn_eq_bot hY]

end Embedding

section Heart

variable {R : Type*} [Ring R] (H : Ideal R) [H.IsTwoSided]

/-- **`prop:min`(c) for `Q`.** If `H` lies in every nonzero two-sided ideal, its right
annihilator `Q = r.ann(H)` is prime in the ideal-wise sense. -/
theorem rann_heart_prime (hmin : ∀ A : Ideal R, A.IsTwoSided → A ≠ ⊥ → H ≤ A)
    (A B : Ideal R) [A.IsTwoSided] [B.IsTwoSided] (hAB : A * B ≤ rann H) :
    A ≤ rann H ∨ B ≤ rann H := by
  by_cases hA : H * A = ⊥
  · left
    intro a ha
    rw [mem_rann]
    intro h hh
    have : h * a ∈ H * A := Ideal.mul_mem_mul hh ha
    rwa [hA, Submodule.mem_bot] at this
  · right
    have hle : H ≤ H * A := hmin _ inferInstance hA
    intro b hb
    rw [mem_rann]
    intro h hh
    refine Submodule.mul_induction_on (hle hh) ?_ ?_
    · intro h' hh' a ha
      rw [mul_assoc]
      exact (mem_rann.1 (hAB (Ideal.mul_mem_mul ha hb))) h' hh'
    · intro x y hx hy
      rw [add_mul, hx, hy, add_zero]

/-- `Q = r.ann(H)` is a prime ideal (`IsPrimeTwoSided`) when `H ≠ 0` is the heart. -/
theorem isPrimeTwoSided_rann_heart (hH : H ≠ ⊥)
    (hmin : ∀ A : Ideal R, A.IsTwoSided → A ≠ ⊥ → H ≤ A) : IsPrimeTwoSided (rann H) where
  isTwoSided := inferInstance
  ne_top := by
    intro htop
    apply hH
    rw [eq_bot_iff]
    intro h hh
    have : (1 : R) ∈ rann H := htop ▸ Submodule.mem_top
    simpa using (mem_rann.1 this) h hh
  mul_le := fun A B _ _ hAB => rann_heart_prime H hmin A B hAB

/-- `P = l.ann(H)` is a prime ideal (`IsPrimeTwoSided`) when `H ≠ 0` is the heart. -/
theorem isPrimeTwoSided_lann_heart (hH : H ≠ ⊥)
    (hmin : ∀ A : Ideal R, A.IsTwoSided → A ≠ ⊥ → H ≤ A) : IsPrimeTwoSided (lann H) where
  isTwoSided := inferInstance
  ne_top := by
    intro htop
    apply hH
    rw [eq_bot_iff]
    intro h hh
    have : (1 : R) ∈ lann H := htop ▸ Submodule.mem_top
    simpa using (mem_lann H).1 this h hh
  mul_le := fun A B _ _ hAB => lann_heart_prime H hmin A B hAB

omit [H.IsTwoSided] in
/-- **`prop:RvsRb`(a)**, left half: if `H` lies in every nonzero two-sided ideal, then every
nonzero left submodule `L ⊆ H` has `l.ann(L) = l.ann(H) = P`. -/
theorem leftAnn_eq_lann_of_le_heart (hmin : ∀ A : Ideal R, A.IsTwoSided → A ≠ ⊥ → H ≤ A)
    {L : Ideal R} (hLH : L ≤ H) (hL : L ≠ ⊥) : leftAnn (L : Set R) = lann H := by
  apply le_antisymm
  · intro x hx
    rw [mem_lann]
    intro h hh
    have hLR : L * ⊤ ≠ ⊥ := by
      obtain ⟨l, hl, hl0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
      intro h0
      have : l * 1 ∈ L * ⊤ := Ideal.mul_mem_mul hl Submodule.mem_top
      rw [h0, Submodule.mem_bot, mul_one] at this
      exact hl0 this
    have hle : H ≤ L * ⊤ := hmin _ inferInstance hLR
    refine Submodule.mul_induction_on (hle hh) ?_ ?_
    · intro l hl r _
      rw [← mul_assoc, (mem_leftAnn.1 hx) l hl, zero_mul]
    · intro y z hy hz
      rw [mul_add, hy, hz, add_zero]
  · intro x hx
    rw [mem_leftAnn]
    intro l hl
    exact (mem_lann H).1 hx l (hLH hl)

omit [H.IsTwoSided] in
/-- **`prop:semilocalmin`**, last assertion (left side): in a semilocal left noetherian ring an
ideal `H` with `J H = 0` has finite length as a left module. -/
theorem isArtinian_heart [IsSemilocalRing R] [IsNoetherianRing R]
    (hJH : Ring.jacobson R * H = ⊥) : IsArtinian R H := by
  apply IsSemilocalRing.isArtinian_of_jacobson_le
  intro j hj
  rw [Module.mem_annihilator]
  rintro ⟨h, hh⟩
  apply Subtype.ext
  show j * h = 0
  have : j * h ∈ Ring.jacobson R * H := Ideal.mul_mem_mul hj hh
  rwa [hJH, Submodule.mem_bot] at this

end Heart

end JacobsonConjecture
