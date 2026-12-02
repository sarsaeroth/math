/-
Copyright: see repository README.

# Prime and semiprime ideals of noncommutative rings; annihilators

Two-sided ideals are represented, as in `Heart.lean`, by `I : Ideal R` (a left ideal) together
with `I.IsTwoSided`; for two-sided `A, B` the product `A * B` is the usual product ideal.

* `IsPrimeTwoSided P`: `P` is a proper two-sided ideal with `A B ⊆ P ⇒ A ⊆ P ∨ B ⊆ P` for
  two-sided `A, B`. Elementwise: `isPrimeTwoSided_iff` (`a R b ⊆ P ⇒ a ∈ P ∨ b ∈ P`).
* `IsSemiprimeTwoSided P`: `A² ⊆ P ⇒ A ⊆ P`. Elementwise: `isSemiprimeTwoSided_iff`
  (`a R a ⊆ P ⇒ a ∈ P`). A semiprime ideal contains every left ideal with a power inside it
  (`IsSemiprimeTwoSided.le_of_pow_le`).
* `IsPrimeRing R`, `IsSemiprimeRing R` (the zero ideal is prime/semiprime), elementwise
  characterizations, and: a semiprime ring has no nonzero nilpotent (left or two-sided) ideals
  (`IsSemiprimeRing.eq_bot_of_isNilpotent`).
* `primeRadical R`: the intersection of all prime ideals; it is semiprime and contains every
  nilpotent left ideal.
* `isPrimeTwoSided_annihilator`: annihilators of simple modules are prime.
* Annihilators: `leftAnn S` (a left ideal, two-sided when `S` is a left ideal), `rightAnn S`
  (a right ideal, as an ideal of `Rᵐᵒᵖ`), the set-level `rAnnSet`, the Galois identity
  `leftAnn_rAnnSet_leftAnn`, the two-sided right annihilator `rann I` of a two-sided ideal, and
  for semiprime rings `leftAnn I = rann I` and `I ⊓ leftAnn I = 0`.
-/
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.SimpleModule.Basic

namespace JacobsonConjecture

open Ideal

variable {R : Type*} [Ring R]

section TwoSided

/-- The intersection of two two-sided ideals is two-sided. -/
instance (priority := low) isTwoSided_inf (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided] :
    (I ⊓ J).IsTwoSided :=
  ⟨fun b h => Submodule.mem_inf.mpr
    ⟨I.mul_mem_right b (Submodule.mem_inf.mp h).1, J.mul_mem_right b (Submodule.mem_inf.mp h).2⟩⟩

/-- An intersection of two-sided ideals is two-sided. -/
theorem isTwoSided_sInf {S : Set (Ideal R)} (h : ∀ P ∈ S, P.IsTwoSided) : (sInf S).IsTwoSided :=
  ⟨fun b ha => Submodule.mem_sInf.mpr fun P hP =>
    have := h P hP
    Ideal.mul_mem_right b P (Submodule.mem_sInf.mp ha P hP)⟩

/-- The two-sided ideal `{x | x R b ⊆ P}` (auxiliary). -/
def colonLeft (P : Ideal R) (b : R) : Ideal R where
  carrier := {x | ∀ r : R, x * r * b ∈ P}
  add_mem' := by
    intro x y hx hy r
    have := P.add_mem (hx r) (hy r)
    rwa [← add_mul, ← add_mul] at this
  zero_mem' := by
    intro r
    simp
  smul_mem' := by
    intro c x hx r
    simpa [smul_eq_mul, mul_assoc] using P.mul_mem_left c (hx r)

theorem mem_colonLeft {P : Ideal R} {b x : R} : x ∈ colonLeft P b ↔ ∀ r : R, x * r * b ∈ P :=
  Iff.rfl

instance (P : Ideal R) (b : R) : (colonLeft P b).IsTwoSided :=
  ⟨fun s hx => mem_colonLeft.mpr fun r => by simpa [mul_assoc] using mem_colonLeft.mp hx (s * r)⟩

/-- The ideal `{y | A R y ⊆ P}` (auxiliary); two-sided when `P` is. -/
def colonRight (P A : Ideal R) : Ideal R where
  carrier := {y | ∀ x ∈ A, ∀ r : R, x * r * y ∈ P}
  add_mem' := by
    intro y z hy hz x hx r
    have := P.add_mem (hy x hx r) (hz x hx r)
    rwa [← mul_add] at this
  zero_mem' := by
    intro x _ r
    simp
  smul_mem' := by
    intro c y hy x hx r
    simpa [smul_eq_mul, mul_assoc] using hy x hx (r * c)

theorem mem_colonRight {P A : Ideal R} {y : R} :
    y ∈ colonRight P A ↔ ∀ x ∈ A, ∀ r : R, x * r * y ∈ P :=
  Iff.rfl

instance (P A : Ideal R) [P.IsTwoSided] : (colonRight P A).IsTwoSided :=
  ⟨fun s hy => mem_colonRight.mpr fun x hx r => by
    simpa [mul_assoc] using P.mul_mem_right s (mem_colonRight.mp hy x hx r)⟩

end TwoSided

section Prime

/-- A **prime ideal** in the noncommutative (ideal-wise) sense. -/
structure IsPrimeTwoSided (P : Ideal R) : Prop where
  isTwoSided : P.IsTwoSided
  ne_top : P ≠ ⊤
  mul_le : ∀ A B : Ideal R, A.IsTwoSided → B.IsTwoSided → A * B ≤ P → A ≤ P ∨ B ≤ P

/-- A **semiprime ideal**: a two-sided ideal containing every two-sided ideal whose square it
contains. (`⊤` is semiprime.) -/
structure IsSemiprimeTwoSided (P : Ideal R) : Prop where
  isTwoSided : P.IsTwoSided
  mul_self_le : ∀ A : Ideal R, A.IsTwoSided → A * A ≤ P → A ≤ P

/-- Elementwise characterization of prime ideals: `a R b ⊆ P ⇒ a ∈ P ∨ b ∈ P`. -/
theorem isPrimeTwoSided_iff {P : Ideal R} [P.IsTwoSided] :
    IsPrimeTwoSided P ↔ P ≠ ⊤ ∧ ∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P := by
  constructor
  · intro hP
    refine ⟨hP.ne_top, fun a b hab => ?_⟩
    have hA : a ∈ colonLeft P b := mem_colonLeft.mpr hab
    have hB : b ∈ colonRight P (colonLeft P b) :=
      mem_colonRight.mpr fun x hx r => mem_colonLeft.mp hx r
    have hmul : colonLeft P b * colonRight P (colonLeft P b) ≤ P :=
      Submodule.mul_le.mpr fun x hx y hy => by simpa using mem_colonRight.mp hy x hx 1
    rcases hP.mul_le _ _ inferInstance inferInstance hmul with h | h
    · exact Or.inl (h hA)
    · exact Or.inr (h hB)
  · rintro ⟨hne, h⟩
    refine ⟨inferInstance, hne, fun A B hA hB hAB => ?_⟩
    by_contra hcon
    obtain ⟨a, ha, haP⟩ := IsConcreteLE.not_le_iff_exists.mp (not_or.mp hcon).1
    obtain ⟨b, hb, hbP⟩ := IsConcreteLE.not_le_iff_exists.mp (not_or.mp hcon).2
    rcases h a b (fun r => hAB (Ideal.mul_mem_mul (A.mul_mem_right r ha) hb)) with h' | h'
    · exact haP h'
    · exact hbP h'

/-- Elementwise characterization of semiprime ideals: `a R a ⊆ P ⇒ a ∈ P`. -/
theorem isSemiprimeTwoSided_iff {P : Ideal R} [P.IsTwoSided] :
    IsSemiprimeTwoSided P ↔ ∀ a : R, (∀ r : R, a * r * a ∈ P) → a ∈ P := by
  constructor
  · intro hP a ha
    have hmul : (colonLeft P a ⊓ colonRight P (colonLeft P a)) *
        (colonLeft P a ⊓ colonRight P (colonLeft P a)) ≤ P :=
      Submodule.mul_le.mpr fun x hx y hy => by
        simpa using mem_colonRight.mp (Submodule.mem_inf.mp hy).2 x (Submodule.mem_inf.mp hx).1 1
    exact hP.mul_self_le _ inferInstance hmul (Submodule.mem_inf.mpr
      ⟨mem_colonLeft.mpr ha, mem_colonRight.mpr fun x hx r => mem_colonLeft.mp hx r⟩)
  · intro h
    exact ⟨inferInstance, fun A hA hAA a ha =>
      h a fun r => hAA (Ideal.mul_mem_mul (A.mul_mem_right r ha) ha)⟩

/-- Prime ideals are semiprime. -/
theorem IsPrimeTwoSided.isSemiprimeTwoSided {P : Ideal R} (hP : IsPrimeTwoSided P) :
    IsSemiprimeTwoSided P :=
  ⟨hP.isTwoSided, fun A hA h => (hP.mul_le A A hA hA h).elim id id⟩

/-- A semiprime ideal contains every **left** ideal whose square it contains. -/
theorem IsSemiprimeTwoSided.le_of_mul_self_le {P : Ideal R} (hP : IsSemiprimeTwoSided P)
    {L : Ideal R} (h : L * L ≤ P) : L ≤ P := by
  have := hP.isTwoSided
  intro a ha
  refine isSemiprimeTwoSided_iff.mp hP a fun r => h ?_
  rw [mul_assoc]
  exact Ideal.mul_mem_mul ha (L.mul_mem_left r ha)

/-- A semiprime ideal contains every left ideal some power of which it contains. -/
theorem IsSemiprimeTwoSided.le_of_pow_le {P : Ideal R} (hP : IsSemiprimeTwoSided P)
    {L : Ideal R} {n : ℕ} (h : L ^ n ≤ P) : L ≤ P := by
  induction n with
  | zero =>
    rw [Submodule.pow_zero, Ideal.one_eq_top] at h
    exact le_top.trans h
  | succ n ih =>
    rcases n with _ | n
    · simpa [Submodule.pow_one] using h
    · apply ih
      apply hP.le_of_mul_self_le
      calc L ^ (n + 1) * L ^ (n + 1) ≤ L ^ (n + 1) * L :=
            Ideal.mul_mono_right (Ideal.pow_le_self n.succ_ne_zero)
        _ = L ^ (n + 1 + 1) := rfl
        _ ≤ P := h

/-- An intersection of semiprime ideals is semiprime. -/
theorem IsSemiprimeTwoSided.sInf {S : Set (Ideal R)} (h : ∀ P ∈ S, IsSemiprimeTwoSided P) :
    IsSemiprimeTwoSided (sInf S) := by
  have := isTwoSided_sInf fun P hP => (h P hP).isTwoSided
  rw [isSemiprimeTwoSided_iff]
  intro a ha
  refine Submodule.mem_sInf.mpr fun P hP => ?_
  have := (h P hP).isTwoSided
  exact isSemiprimeTwoSided_iff.mp (h P hP) a fun r => Submodule.mem_sInf.mp (ha r) P hP

variable (R) in
/-- `R` is a **prime ring**: `0` is a prime ideal. -/
def IsPrimeRing : Prop := IsPrimeTwoSided (⊥ : Ideal R)

variable (R) in
/-- `R` is a **semiprime ring**: `0` is a semiprime ideal. -/
def IsSemiprimeRing : Prop := IsSemiprimeTwoSided (⊥ : Ideal R)

/-- `R` is prime iff `R ≠ 0` and `a R b = 0 ⇒ a = 0 ∨ b = 0`. -/
theorem isPrimeRing_iff :
    IsPrimeRing R ↔ Nontrivial R ∧ ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0 := by
  rw [IsPrimeRing, isPrimeTwoSided_iff]
  simp only [Submodule.mem_bot]
  rw [Ne, subsingleton_iff_bot_eq_top, Submodule.subsingleton_iff, not_subsingleton_iff_nontrivial]

/-- `R` is semiprime iff `a R a = 0 ⇒ a = 0`. -/
theorem isSemiprimeRing_iff : IsSemiprimeRing R ↔ ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0 := by
  rw [IsSemiprimeRing, isSemiprimeTwoSided_iff]
  simp only [Submodule.mem_bot]

theorem IsPrimeRing.isSemiprimeRing (h : IsPrimeRing R) : IsSemiprimeRing R :=
  IsPrimeTwoSided.isSemiprimeTwoSided h

/-- In a semiprime ring a left ideal with `L ^ n = 0` is zero. -/
theorem IsSemiprimeRing.eq_bot_of_pow_eq_bot (h : IsSemiprimeRing R) {L : Ideal R} {n : ℕ}
    (hL : L ^ n = ⊥) : L = ⊥ :=
  eq_bot_iff.mpr (IsSemiprimeTwoSided.le_of_pow_le h hL.le)

/-- **A semiprime ring has no nonzero nilpotent left (in particular two-sided) ideals.** -/
theorem IsSemiprimeRing.eq_bot_of_isNilpotent (h : IsSemiprimeRing R) {L : Ideal R}
    (hL : IsNilpotent L) : L = ⊥ := by
  obtain ⟨n, hn⟩ := hL
  exact h.eq_bot_of_pow_eq_bot (n := n) (by rw [hn]; rfl)

variable (R) in
/-- The **prime radical** (lower nilradical): the intersection of all prime ideals. -/
def primeRadical : Ideal R := sInf {P : Ideal R | IsPrimeTwoSided P}

instance : (primeRadical R).IsTwoSided :=
  isTwoSided_sInf fun _ hP => IsPrimeTwoSided.isTwoSided hP

theorem primeRadical_le {P : Ideal R} (hP : IsPrimeTwoSided P) : primeRadical R ≤ P :=
  sInf_le hP

theorem isSemiprimeTwoSided_primeRadical : IsSemiprimeTwoSided (primeRadical R) :=
  IsSemiprimeTwoSided.sInf fun _ hP => IsPrimeTwoSided.isSemiprimeTwoSided hP

/-- Every nilpotent left ideal lies in the prime radical. -/
theorem le_primeRadical_of_isNilpotent {L : Ideal R} (hL : IsNilpotent L) :
    L ≤ primeRadical R := by
  obtain ⟨n, hn⟩ := hL
  exact isSemiprimeTwoSided_primeRadical.le_of_pow_le (n := n) (by rw [hn]; exact bot_le)

/-- The annihilator of a simple module is a prime ideal. -/
theorem isPrimeTwoSided_annihilator (M : Type*) [AddCommGroup M] [Module R M]
    [IsSimpleModule R M] : IsPrimeTwoSided (Module.annihilator R M) := by
  rw [isPrimeTwoSided_iff]
  have : Nontrivial M := IsSimpleModule.nontrivial R M
  refine ⟨?_, fun a b hab => ?_⟩
  · intro htop
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    have h1 : (1 : R) ∈ Module.annihilator R M := htop ▸ Submodule.mem_top
    exact hm (by simpa using Module.mem_annihilator.mp h1 m)
  · by_cases hb : b ∈ Module.annihilator R M
    · exact Or.inr hb
    · left
      obtain ⟨m, hm⟩ : ∃ m : M, b • m ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hb (Module.mem_annihilator.mpr hcon)
      rw [Module.mem_annihilator]
      intro m'
      have hm' : m' ∈ Submodule.span R {b • m} :=
        (IsSimpleModule.span_singleton_eq_top R hm) ▸ Submodule.mem_top
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hm'
      rw [← mul_smul, ← mul_smul]
      exact Module.mem_annihilator.mp (hab r) m

end Prime

section Annihilators

/-- The **left annihilator** `l.ann(S) = {x | x S = 0}`, a left ideal. -/
def leftAnn (S : Set R) : Ideal R where
  carrier := {x | ∀ s ∈ S, x * s = 0}
  add_mem' := by
    intro a b ha hb s hs
    rw [add_mul, ha s hs, hb s hs, add_zero]
  zero_mem' := by
    intro s _
    exact zero_mul s
  smul_mem' := by
    intro c x hx s hs
    rw [smul_eq_mul, mul_assoc, hx s hs, mul_zero]

theorem mem_leftAnn {S : Set R} {x : R} : x ∈ leftAnn S ↔ ∀ s ∈ S, x * s = 0 := Iff.rfl

/-- The left annihilator of a left ideal is two-sided. -/
instance (I : Ideal R) : (leftAnn (I : Set R)).IsTwoSided :=
  ⟨fun b hx => mem_leftAnn.mpr fun s hs => by
    rw [mul_assoc]
    exact mem_leftAnn.mp hx _ (I.mul_mem_left b hs)⟩

theorem leftAnn_antitone {S T : Set R} (h : S ⊆ T) : leftAnn T ≤ leftAnn S :=
  fun _ hx => mem_leftAnn.mpr fun s hs => mem_leftAnn.mp hx s (h hs)

/-- The **right annihilator** `r.ann(S) = {x | S x = 0}` as a set. -/
def rAnnSet (S : Set R) : Set R := {x | ∀ s ∈ S, s * x = 0}

theorem mem_rAnnSet {S : Set R} {x : R} : x ∈ rAnnSet S ↔ ∀ s ∈ S, s * x = 0 := Iff.rfl

theorem rAnnSet_antitone {S T : Set R} (h : S ⊆ T) : rAnnSet T ⊆ rAnnSet S :=
  fun _ hx s hs => hx s (h hs)

theorem subset_leftAnn_iff {S T : Set R} : S ⊆ leftAnn T ↔ ∀ s ∈ S, ∀ t ∈ T, s * t = 0 :=
  ⟨fun h _ hs => mem_leftAnn.mp (h hs), fun h s hs => mem_leftAnn.mpr (h s hs)⟩

theorem subset_rAnnSet_iff {S T : Set R} : S ⊆ rAnnSet T ↔ ∀ s ∈ S, ∀ t ∈ T, t * s = 0 :=
  Iff.rfl

theorem subset_rAnnSet_leftAnn (S : Set R) : S ⊆ rAnnSet (leftAnn S) :=
  fun s hs _ hx => mem_leftAnn.mp hx s hs

theorem subset_leftAnn_rAnnSet (S : Set R) : S ⊆ leftAnn (rAnnSet S) :=
  fun s hs => mem_leftAnn.mpr fun _ hx => hx s hs

/-- Galois identity: `l.ann(r.ann(l.ann S)) = l.ann S`. -/
theorem leftAnn_rAnnSet_leftAnn (S : Set R) : leftAnn (rAnnSet (leftAnn S)) = leftAnn S :=
  le_antisymm (leftAnn_antitone (subset_rAnnSet_leftAnn S)) (subset_leftAnn_rAnnSet _)

/-- Galois identity: `r.ann(l.ann(r.ann S)) = r.ann S`. -/
theorem rAnnSet_leftAnn_rAnnSet (S : Set R) : rAnnSet (leftAnn (rAnnSet S)) = rAnnSet S :=
  Set.Subset.antisymm (rAnnSet_antitone (subset_leftAnn_rAnnSet S))
    (subset_rAnnSet_leftAnn _)

/-- The right annihilator `r.ann(S)` as a right ideal, i.e. an ideal of `Rᵐᵒᵖ`. -/
def rightAnn (S : Set R) : Ideal Rᵐᵒᵖ where
  carrier := {x | ∀ s ∈ S, s * x.unop = 0}
  add_mem' := by
    intro a b ha hb s hs
    rw [MulOpposite.unop_add, mul_add, ha s hs, hb s hs, add_zero]
  zero_mem' := by
    intro s _
    simp
  smul_mem' := by
    intro c x hx s hs
    rw [smul_eq_mul, MulOpposite.unop_mul, ← mul_assoc, hx s hs, zero_mul]

theorem op_mem_rightAnn {S : Set R} {x : R} :
    MulOpposite.op x ∈ rightAnn S ↔ x ∈ rAnnSet S := Iff.rfl

/-- The right annihilator of a two-sided ideal, as a two-sided ideal. -/
def rann (I : Ideal R) [I.IsTwoSided] : Ideal R where
  carrier := {x | ∀ s ∈ I, s * x = 0}
  add_mem' := by
    intro a b ha hb s hs
    rw [mul_add, ha s hs, hb s hs, add_zero]
  zero_mem' := by
    intro s _
    exact mul_zero s
  smul_mem' := by
    intro c x hx s hs
    rw [smul_eq_mul, ← mul_assoc, hx _ (I.mul_mem_right c hs)]

theorem mem_rann {I : Ideal R} [I.IsTwoSided] {x : R} : x ∈ rann I ↔ ∀ s ∈ I, s * x = 0 :=
  Iff.rfl

instance (I : Ideal R) [I.IsTwoSided] : (rann I).IsTwoSided :=
  ⟨fun b hx => mem_rann.mpr fun s hs => by rw [← mul_assoc, mem_rann.mp hx s hs, zero_mul]⟩

/-- In a semiprime ring, left and right annihilators of a two-sided ideal coincide. -/
theorem IsSemiprimeRing.leftAnn_eq_rann (h : IsSemiprimeRing R) (I : Ideal R) [I.IsTwoSided] :
    leftAnn (I : Set R) = rann I := by
  have hs := isSemiprimeRing_iff.mp h
  ext x
  rw [mem_leftAnn, mem_rann]
  constructor
  · intro hx i hi
    refine hs (i * x) fun r => ?_
    have : x * (r * i) = 0 := hx _ (I.mul_mem_left r hi)
    calc i * x * r * (i * x) = i * (x * (r * i)) * x := by simp only [mul_assoc]
      _ = 0 := by rw [this, mul_zero, zero_mul]
  · intro hx i hi
    refine hs (x * i) fun r => ?_
    have : i * r * x = 0 := hx _ (I.mul_mem_right r hi)
    calc x * i * r * (x * i) = x * (i * r * x) * i := by simp only [mul_assoc]
      _ = 0 := by rw [this, mul_zero, zero_mul]

/-- In a semiprime ring a left ideal meets its left annihilator trivially. -/
theorem IsSemiprimeRing.inf_leftAnn_eq_bot (h : IsSemiprimeRing R) (I : Ideal R) :
    I ⊓ leftAnn (I : Set R) = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [Submodule.mem_inf] at ha
  rw [Submodule.mem_bot]
  refine isSemiprimeRing_iff.mp h a fun r => ?_
  rw [mul_assoc]
  exact mem_leftAnn.mp ha.2 _ (I.mul_mem_left r ha.1)

end Annihilators

end JacobsonConjecture
