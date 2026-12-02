/-
Copyright: see repository README.

# Semiprime ideals, minimal primes and the prime radical (noncommutative)

Two-sided ideals are `I : Ideal R` with `[I.IsTwoSided]`, primes are `IsPrimeTwoSided`, as in
`PrimeIdeals.lean`.

* `IsSemiprimeTwoSided.exists_isPrimeTwoSided_not_mem`: for a semiprime ideal `P` and `a ∉ P`
  there is a prime `Q ⊇ P` with `a ∉ Q` (m-sequence `a, a r₀ a, …` and Zorn).
* `IsSemiprimeTwoSided.eq_sInf_primes` (**every semiprime ideal is an intersection of primes**;
  closes the layer-1 gap) and `isSemiprimeRing_iff_primeRadical_eq_bot`.
* `IsMinimalPrime P`, `exists_isMinimalPrime_le` (every prime contains a minimal prime; Zorn,
  no chain condition), `sInf_isMinimalPrime_eq_primeRadical` (the intersection of the minimal
  primes is the prime radical), `IsSemiprimeRing.sInf_isMinimalPrime_eq_bot`.
* Left noetherian rings: `exists_primes_listProd_le` (every two-sided ideal contains a product of
  primes containing it), `finite_setOf_isMinimalPrime` (**finitely many minimal primes**),
  `primeRadical_pow_eq_bot` / `isNilpotent_primeRadical` (**the prime radical is nilpotent**),
  and `exists_isMinimalPrime_le_of_listProd`.
* `IsPrimeTwoSided.exists_le_of_sInf_le`: a prime containing the intersection of a finite set of
  primes contains one of them; `IsMinimalPrime.sInf_ne_le` (a minimal prime does not contain the
  intersection of the other minimal primes, left noetherian).
-/
import PrimeIdeals
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Noetherian.Basic

namespace JacobsonConjecture

open Ideal

variable {R : Type*} [Ring R]

/-! ### Semiprime ideals are intersections of primes -/

section Semiprime

/-- An **m-sequence** outside a semiprime ideal: `s 0 = a`, `s (n+1) = s n * rₙ * s n ∉ P`. -/
theorem IsSemiprimeTwoSided.exists_mSeq {P : Ideal R} (hP : IsSemiprimeTwoSided P) {a : R}
    (ha : a ∉ P) :
    ∃ s : ℕ → R, s 0 = a ∧ (∀ n, s n ∉ P) ∧ ∀ n, ∃ r, s (n + 1) = s n * r * s n := by
  have := hP.isTwoSided
  have hstep : ∀ x : {x : R // x ∉ P}, ∃ r : R, x.1 * r * x.1 ∉ P := by
    intro x
    by_contra h
    push Not at h
    exact x.2 (isSemiprimeTwoSided_iff.mp hP x.1 h)
  choose r hr using hstep
  let f : {x : R // x ∉ P} → {x : R // x ∉ P} := fun x => ⟨x.1 * r x * x.1, hr x⟩
  let g : ℕ → {x : R // x ∉ P} := fun n => Nat.rec ⟨a, ha⟩ (fun _ y => f y) n
  refine ⟨fun n => (g n).1, rfl, fun n => (g n).2, fun n => ⟨r (g n), rfl⟩⟩

/-- Members of an m-sequence propagate upwards in any left ideal. -/
theorem mSeq_mem_of_le {s : ℕ → R} (hs : ∀ n, ∃ r, s (n + 1) = s n * r * s n) {I : Ideal R}
    {i j : ℕ} (hij : i ≤ j) (hi : s i ∈ I) : s j ∈ I := by
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ n _ ih =>
    obtain ⟨r, hr⟩ := hs n
    rw [hr]
    exact I.mul_mem_left _ ih

/-- **Semiprime ideals and primes**: if `P` is semiprime and `a ∉ P`, some prime `Q ⊇ P`
avoids `a`. -/
theorem IsSemiprimeTwoSided.exists_isPrimeTwoSided_not_mem {P : Ideal R}
    (hP : IsSemiprimeTwoSided P) {a : R} (ha : a ∉ P) :
    ∃ Q : Ideal R, IsPrimeTwoSided Q ∧ P ≤ Q ∧ a ∉ Q := by
  have hP2 := hP.isTwoSided
  obtain ⟨s, hs0, hsP, hs⟩ := hP.exists_mSeq ha
  let S : Set (Ideal R) := {I | I.IsTwoSided ∧ P ≤ I ∧ ∀ n, s n ∉ I}
  have hPS : P ∈ S := ⟨hP2, le_rfl, hsP⟩
  obtain ⟨Q, hPQ, hQ⟩ := zorn_le_nonempty₀ S (fun c hcS hc y hy => by
    have hne : c.Nonempty := ⟨y, hy⟩
    have hdir : DirectedOn (· ≤ ·) c := hc.directedOn
    have hmem : ∀ x, x ∈ sSup c ↔ ∃ I ∈ c, x ∈ I := fun x =>
      Submodule.mem_sSup_of_directed hne hdir
    refine ⟨sSup c, ⟨⟨fun b hx => ?_⟩, ?_, fun n hn => ?_⟩, fun z hz => le_sSup hz⟩
    · obtain ⟨I, hI, hxI⟩ := (hmem _).1 hx
      have := (hcS hI).1
      exact (hmem _).2 ⟨I, hI, I.mul_mem_right b hxI⟩
    · exact (hcS hy).2.1.trans (le_sSup hy)
    · obtain ⟨I, hI, hnI⟩ := (hmem _).1 hn
      exact (hcS hI).2.2 n hnI) P hPS
  obtain ⟨⟨hQ2, hPQ', hsQ⟩, hQmax⟩ := hQ
  have hQ2' := hQ2
  -- any strictly larger two-sided ideal containing `Q` meets the sequence
  have hmeet : ∀ I : Ideal R, I.IsTwoSided → Q ≤ I → ¬ I ≤ Q → ∃ n, s n ∈ I := by
    intro I hI hQI hIQ
    by_contra h
    push Not at h
    exact hIQ (hQmax ⟨hI, hPQ'.trans hQI, h⟩ hQI)
  refine ⟨Q, ?_, hPQ', by rw [← hs0]; exact hsQ 0⟩
  rw [isPrimeTwoSided_iff]
  refine ⟨fun htop => hsQ 0 (htop ▸ Submodule.mem_top), fun x y hxy => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hxQ, hyQ⟩ := hcon
  let A := colonLeft Q y
  have hQA : Q ≤ A := fun z hz => mem_colonLeft.mpr fun r => Q.mul_mem_right y (Q.mul_mem_right r hz)
  have hxA : x ∈ A := mem_colonLeft.mpr hxy
  obtain ⟨i, hi⟩ := hmeet A inferInstance hQA fun h => hxQ (h hxA)
  let B := colonRight Q A
  have hQB : Q ≤ B := fun z hz => mem_colonRight.mpr fun w _ r => Q.mul_mem_left (w * r) hz
  have hyB : y ∈ B := mem_colonRight.mpr fun w hw r => mem_colonLeft.mp hw r
  obtain ⟨j, hj⟩ := hmeet B inferInstance hQB fun h => hyQ (h hyB)
  have hiA : s (max i j) ∈ A := mSeq_mem_of_le hs (le_max_left i j) hi
  have hjB : s (max i j) ∈ B := mSeq_mem_of_le hs (le_max_right i j) hj
  obtain ⟨r, hr⟩ := hs (max i j)
  apply hsQ (max i j + 1)
  rw [hr]
  exact mem_colonRight.mp hjB _ hiA r

/-- **Every semiprime ideal is the intersection of the primes containing it.** -/
theorem IsSemiprimeTwoSided.eq_sInf_primes {P : Ideal R} (hP : IsSemiprimeTwoSided P) :
    P = InfSet.sInf {Q : Ideal R | IsPrimeTwoSided Q ∧ P ≤ Q} := by
  apply le_antisymm
  · exact le_sInf fun Q hQ => hQ.2
  · intro a ha
    by_contra haP
    obtain ⟨Q, hQ, hPQ, haQ⟩ := hP.exists_isPrimeTwoSided_not_mem haP
    exact haQ (Submodule.mem_sInf.mp ha Q ⟨hQ, hPQ⟩)

/-- **A ring is semiprime iff its prime radical is zero.** -/
theorem isSemiprimeRing_iff_primeRadical_eq_bot : IsSemiprimeRing R ↔ primeRadical R = ⊥ := by
  constructor
  · intro h
    have := IsSemiprimeTwoSided.eq_sInf_primes (P := (⊥ : Ideal R)) h
    calc primeRadical R = InfSet.sInf {Q : Ideal R | IsPrimeTwoSided Q ∧ ⊥ ≤ Q} := by
          rw [primeRadical]; congr 1; ext Q; simp
      _ = ⊥ := this.symm
  · intro h
    have := isSemiprimeTwoSided_primeRadical (R := R)
    rw [h] at this
    exact this

/-- In a semiprime ring the intersection of all primes is zero. -/
theorem IsSemiprimeRing.primeRadical_eq_bot (h : IsSemiprimeRing R) : primeRadical R = ⊥ :=
  isSemiprimeRing_iff_primeRadical_eq_bot.mp h

end Semiprime

/-! ### Minimal primes -/

section Minimal

/-- A **minimal prime**: a prime ideal containing no smaller prime ideal. -/
def IsMinimalPrime (P : Ideal R) : Prop :=
  IsPrimeTwoSided P ∧ ∀ Q : Ideal R, IsPrimeTwoSided Q → Q ≤ P → P ≤ Q

theorem IsMinimalPrime.isPrimeTwoSided {P : Ideal R} (h : IsMinimalPrime P) : IsPrimeTwoSided P :=
  h.1

theorem IsMinimalPrime.eq_of_le {P Q : Ideal R} (h : IsMinimalPrime P) (hQ : IsPrimeTwoSided Q)
    (hQP : Q ≤ P) : Q = P :=
  le_antisymm hQP (h.2 Q hQ hQP)

/-- The intersection of a nonempty chain of primes is prime. -/
theorem isPrimeTwoSided_sInf_of_isChain {c : Set (Ideal R)} (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) (hp : ∀ P ∈ c, IsPrimeTwoSided P) : IsPrimeTwoSided (sInf c) := by
  have h2 := isTwoSided_sInf fun P hP => (hp P hP).isTwoSided
  obtain ⟨y, hy⟩ := hne
  rw [isPrimeTwoSided_iff]
  refine ⟨fun htop => (hp y hy).ne_top (top_le_iff.mp (htop ▸ sInf_le hy)), fun a b hab => ?_⟩
  by_cases ha : a ∈ sInf c
  · exact Or.inl ha
  right
  obtain ⟨Q₀, hQ₀, haQ₀⟩ : ∃ Q₀ ∈ c, a ∉ Q₀ := by
    by_contra h
    push Not at h
    exact ha (Submodule.mem_sInf.mpr h)
  have hprime : ∀ Q ∈ c, a ∉ Q → b ∈ Q := fun Q hQ haQ => by
    have := (hp Q hQ).isTwoSided
    exact ((isPrimeTwoSided_iff.mp (hp Q hQ)).2 a b
      (fun r => Submodule.mem_sInf.mp (hab r) Q hQ)).resolve_left haQ
  refine Submodule.mem_sInf.mpr fun Q hQ => ?_
  rcases hc.total hQ hQ₀ with h | h
  · exact hprime Q hQ fun haQ => haQ₀ (h haQ)
  · exact h (hprime Q₀ hQ₀ haQ₀)

/-- **Every prime contains a minimal prime.** -/
theorem exists_isMinimalPrime_le {P : Ideal R} (hP : IsPrimeTwoSided P) :
    ∃ Q : Ideal R, IsMinimalPrime Q ∧ Q ≤ P := by
  obtain ⟨Q, hQP, hQ⟩ := zorn_ge_nonempty₀ {Q : Ideal R | IsPrimeTwoSided Q}
    (fun c hcS hc y hy => ⟨sInf c, isPrimeTwoSided_sInf_of_isChain hc.symm ⟨y, hy⟩ hcS,
      fun z hz => sInf_le hz⟩) P hP
  exact ⟨Q, ⟨hQ.prop, fun Q' hQ' hQ'Q => hQ.le_of_le hQ' hQ'Q⟩, hQP⟩

/-- **The intersection of the minimal primes is the prime radical.** -/
theorem sInf_isMinimalPrime_eq_primeRadical :
    sInf {P : Ideal R | IsMinimalPrime P} = primeRadical R := by
  apply le_antisymm
  · refine le_sInf fun P hP => ?_
    obtain ⟨Q, hQ, hQP⟩ := exists_isMinimalPrime_le hP
    exact (sInf_le hQ).trans hQP
  · exact le_sInf fun P hP => primeRadical_le hP.1

/-- In a semiprime ring the minimal primes intersect in zero. -/
theorem IsSemiprimeRing.sInf_isMinimalPrime_eq_bot (h : IsSemiprimeRing R) :
    sInf {P : Ideal R | IsMinimalPrime P} = ⊥ := by
  rw [sInf_isMinimalPrime_eq_primeRadical, h.primeRadical_eq_bot]

/-- In a semiprime ring, an element lying in every minimal prime is zero. -/
theorem IsSemiprimeRing.eq_zero_of_forall_isMinimalPrime (h : IsSemiprimeRing R) {x : R}
    (hx : ∀ P : Ideal R, IsMinimalPrime P → x ∈ P) : x = 0 := by
  have : x ∈ sInf {P : Ideal R | IsMinimalPrime P} := Submodule.mem_sInf.mpr hx
  rwa [h.sInf_isMinimalPrime_eq_bot, Submodule.mem_bot] at this

end Minimal

/-! ### Products of lists of ideals -/

section ListProd

/-- The product `Pₙ ⋯ P₂ P₁` of a list `[P₁, …, Pₙ]` of ideals (`⊤` for the empty list). -/
def idealListProd : List (Ideal R) → Ideal R
  | [] => ⊤
  | P :: l => idealListProd l * P

@[simp] theorem idealListProd_nil : idealListProd ([] : List (Ideal R)) = ⊤ := rfl

@[simp] theorem idealListProd_cons (P : Ideal R) (l : List (Ideal R)) :
    idealListProd (P :: l) = idealListProd l * P := rfl

theorem isTwoSided_idealListProd (l : List (Ideal R)) (h : ∀ P ∈ l, P.IsTwoSided) :
    (idealListProd l).IsTwoSided := by
  induction l with
  | nil => exact ⟨fun b _ => Submodule.mem_top⟩
  | cons P l ih =>
    have := h P (List.mem_cons_self ..)
    have := ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)
    rw [idealListProd_cons]
    infer_instance

theorem idealListProd_append_le (l₁ l₂ : List (Ideal R)) :
    idealListProd (l₁ ++ l₂) ≤ idealListProd l₂ * idealListProd l₁ := by
  induction l₁ with
  | nil =>
    intro x hx
    simpa using Ideal.mul_mem_mul hx (Submodule.mem_top : (1 : R) ∈ ⊤)
  | cons P l ih =>
    rw [List.cons_append, idealListProd_cons, idealListProd_cons, ← mul_assoc]
    exact Ideal.mul_mono_left ih

/-- A product of two-sided ideals lies in each factor. -/
theorem idealListProd_le_of_mem (l : List (Ideal R)) (h2 : ∀ P ∈ l, P.IsTwoSided) {P : Ideal R}
    (hP : P ∈ l) : idealListProd l ≤ P := by
  induction l with
  | nil => simp at hP
  | cons P' l ih =>
    rw [idealListProd_cons]
    rcases List.mem_cons.mp hP with rfl | hP'
    · exact Ideal.mul_le_right
    · have := isTwoSided_idealListProd l fun Q hQ => h2 Q (List.mem_cons_of_mem _ hQ)
      exact (Submodule.mul_le.mpr fun x hx y _ => (idealListProd l).mul_mem_right y hx).trans
        (ih (fun Q hQ => h2 Q (List.mem_cons_of_mem _ hQ)) hP')

/-- A prime containing a product of two-sided ideals contains one of the factors. -/
theorem IsPrimeTwoSided.exists_le_of_idealListProd_le {Q : Ideal R} (hQ : IsPrimeTwoSided Q)
    (l : List (Ideal R)) (h2 : ∀ P ∈ l, P.IsTwoSided) (hle : idealListProd l ≤ Q) :
    ∃ P ∈ l, P ≤ Q := by
  induction l with
  | nil => exact absurd (top_le_iff.mp hle) hQ.ne_top
  | cons P l ih =>
    have hP := h2 P (List.mem_cons_self ..)
    have hl : ∀ P ∈ l, P.IsTwoSided := fun Q hQ => h2 Q (List.mem_cons_of_mem _ hQ)
    have := isTwoSided_idealListProd l hl
    rcases hQ.mul_le (idealListProd l) P this hP hle with h | h
    · obtain ⟨P', hP', hP'Q⟩ := ih hl h
      exact ⟨P', List.mem_cons_of_mem _ hP', hP'Q⟩
    · exact ⟨P, List.mem_cons_self .., h⟩

/-- If a left ideal `N` lies in every member of `l`, then `N ^ length l ≤ ∏ l`. -/
theorem pow_length_le_idealListProd {N : Ideal R} (l : List (Ideal R)) (h : ∀ P ∈ l, N ≤ P) :
    N ^ l.length ≤ idealListProd l := by
  induction l with
  | nil => simp
  | cons P l ih =>
    rw [List.length_cons, Submodule.pow_succ, idealListProd_cons]
    exact Ideal.mul_mono (ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))
      (h P (List.mem_cons_self ..))

end ListProd

/-! ### Left noetherian rings: finitely many minimal primes, nilpotent prime radical -/

section Noetherian

variable [IsNoetherianRing R]

/-- In a left noetherian ring every two-sided ideal `I` contains a product of primes, each
containing `I`. -/
theorem exists_primes_listProd_le (I : Ideal R) [I.IsTwoSided] :
    ∃ l : List (Ideal R), (∀ P ∈ l, IsPrimeTwoSided P ∧ I ≤ P) ∧ idealListProd l ≤ I := by
  by_contra hcon
  let S : Set (Ideal R) := {I | I.IsTwoSided ∧
    ¬ ∃ l : List (Ideal R), (∀ P ∈ l, IsPrimeTwoSided P ∧ I ≤ P) ∧ idealListProd l ≤ I}
  obtain ⟨M, ⟨hM2, hM⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian R R) S ⟨I, inferInstance, hcon⟩
  have hM2' := hM2
  -- strictly larger two-sided ideals have the property
  have hbig : ∀ A : Ideal R, A.IsTwoSided → M < A →
      ∃ l : List (Ideal R), (∀ P ∈ l, IsPrimeTwoSided P ∧ A ≤ P) ∧ idealListProd l ≤ A := by
    intro A hA hMA
    by_contra h
    exact hmax A ⟨hA, h⟩ hMA
  by_cases htop : M = ⊤
  · exact hM ⟨[], by simp, by simp [htop]⟩
  by_cases hprime : IsPrimeTwoSided M
  · refine hM ⟨[M], by simpa using hprime, ?_⟩
    rw [idealListProd_cons, idealListProd_nil]
    exact Ideal.mul_le_right
  rw [isPrimeTwoSided_iff] at hprime
  push Not at hprime
  obtain ⟨a, b, hab, haM, hbM⟩ := hprime htop
  let A := colonLeft M b
  let B := colonRight M A
  have hMA : M ≤ A := fun z hz =>
    mem_colonLeft.mpr fun r => Ideal.mul_mem_right b M (Ideal.mul_mem_right r M hz)
  have hMB : M ≤ B := fun z hz => mem_colonRight.mpr fun w _ r => Ideal.mul_mem_left M (w * r) hz
  have haA : a ∈ A := mem_colonLeft.mpr hab
  have hbB : b ∈ B := mem_colonRight.mpr fun w hw r => mem_colonLeft.mp hw r
  have hAB : A * B ≤ M := Submodule.mul_le.mpr fun x hx y hy => by
    simpa using mem_colonRight.mp hy x hx 1
  obtain ⟨l₁, hl₁, hl₁A⟩ := hbig A inferInstance (lt_of_le_of_ne hMA fun h => haM (h ▸ haA))
  obtain ⟨l₂, hl₂, hl₂B⟩ := hbig B inferInstance (lt_of_le_of_ne hMB fun h => hbM (h ▸ hbB))
  refine hM ⟨l₂ ++ l₁, fun P hP => ?_, ?_⟩
  · rcases List.mem_append.mp hP with hP | hP
    · exact ⟨(hl₂ P hP).1, hMB.trans (hl₂ P hP).2⟩
    · exact ⟨(hl₁ P hP).1, hMA.trans (hl₁ P hP).2⟩
  · exact (idealListProd_append_le l₂ l₁).trans ((Ideal.mul_mono hl₁A hl₂B).trans hAB)

/-- There is a finite list of primes whose product is zero. -/
theorem exists_primes_listProd_eq_bot :
    ∃ l : List (Ideal R), (∀ P ∈ l, IsPrimeTwoSided P) ∧ idealListProd l = ⊥ := by
  obtain ⟨l, hl, hle⟩ := exists_primes_listProd_le (⊥ : Ideal R)
  exact ⟨l, fun P hP => (hl P hP).1, le_bot_iff.mp hle⟩

/-- Every minimal prime belongs to a fixed finite list of primes with zero product. -/
theorem exists_isMinimalPrime_mem_list :
    ∃ l : List (Ideal R), (∀ P ∈ l, IsPrimeTwoSided P) ∧ idealListProd l = ⊥ ∧
      ∀ P : Ideal R, IsMinimalPrime P → P ∈ l := by
  obtain ⟨l, hl, hl0⟩ := exists_primes_listProd_eq_bot (R := R)
  refine ⟨l, hl, hl0, fun P hP => ?_⟩
  obtain ⟨P', hP', hP'P⟩ := hP.1.exists_le_of_idealListProd_le l
    (fun Q hQ => (hl Q hQ).isTwoSided) (by rw [hl0]; exact bot_le)
  rwa [← hP.eq_of_le (hl P' hP') hP'P]

/-- **A left noetherian ring has only finitely many minimal primes.** -/
theorem finite_setOf_isMinimalPrime : {P : Ideal R | IsMinimalPrime P}.Finite := by
  obtain ⟨l, -, -, hmem⟩ := exists_isMinimalPrime_mem_list (R := R)
  exact (List.finite_toSet l).subset fun P hP => hmem P hP

/-- **The prime radical of a left noetherian ring is nilpotent.** -/
theorem primeRadical_pow_eq_bot : ∃ n : ℕ, primeRadical R ^ n = ⊥ := by
  obtain ⟨l, hl, hl0⟩ := exists_primes_listProd_eq_bot (R := R)
  refine ⟨l.length, le_bot_iff.mp ?_⟩
  rw [← hl0]
  exact pow_length_le_idealListProd l fun P hP => primeRadical_le (hl P hP)

theorem isNilpotent_primeRadical : IsNilpotent (primeRadical R) := by
  obtain ⟨n, hn⟩ := primeRadical_pow_eq_bot (R := R)
  exact ⟨n, hn⟩

/-- **The minimal primes of a left noetherian ring, as a finset; their intersection is the prime
radical.** -/
theorem exists_finset_isMinimalPrime :
    ∃ s : Finset (Ideal R), (∀ P, P ∈ s ↔ IsMinimalPrime P) ∧
      sInf (s : Set (Ideal R)) = primeRadical R := by
  refine ⟨finite_setOf_isMinimalPrime.toFinset, fun P => by simp, ?_⟩
  rw [Set.Finite.coe_toFinset]
  exact sInf_isMinimalPrime_eq_primeRadical

end Noetherian

/-! ### Primes over finite intersections of primes -/

section FiniteInter

/-- A prime containing the intersection of a finite set of two-sided ideals contains one of
them. -/
theorem IsPrimeTwoSided.exists_le_of_sInf_le {Q : Ideal R} (hQ : IsPrimeTwoSided Q)
    {s : Set (Ideal R)} (hs : s.Finite) (h2 : ∀ P ∈ s, P.IsTwoSided) (hle : sInf s ≤ Q) :
    ∃ P ∈ s, P ≤ Q := by
  let l := hs.toFinset.toList
  have hmem : ∀ P, P ∈ l ↔ P ∈ s := fun P => by simp [l]
  have hprod : idealListProd l ≤ sInf s := le_sInf fun P hP =>
    idealListProd_le_of_mem l (fun Q hQ => h2 Q ((hmem Q).1 hQ)) ((hmem P).2 hP)
  obtain ⟨P, hP, hPQ⟩ := hQ.exists_le_of_idealListProd_le l (fun Q hQ => h2 Q ((hmem Q).1 hQ))
    (hprod.trans hle)
  exact ⟨P, (hmem P).1 hP, hPQ⟩

variable [IsNoetherianRing R]

/-- In a left noetherian ring, a minimal prime `P` does not contain the intersection of the
other minimal primes. -/
theorem IsMinimalPrime.sInf_ne_le {P : Ideal R} (hP : IsMinimalPrime P) :
    ¬ sInf {Q : Ideal R | IsMinimalPrime Q ∧ Q ≠ P} ≤ P := by
  intro hle
  obtain ⟨Q, ⟨hQ, hQP⟩, hQle⟩ := hP.1.exists_le_of_sInf_le
    (s := {Q : Ideal R | IsMinimalPrime Q ∧ Q ≠ P})
    (finite_setOf_isMinimalPrime.subset fun Q hQ => hQ.1)
    (fun Q hQ => hQ.1.1.isTwoSided) hle
  exact hQP (hP.eq_of_le hQ.1 hQle)

/-- The primes minimal over an intersection of a set `Σ` of minimal primes: a prime containing
`⋂ Σ` contains a member of `Σ` (left noetherian, so `Σ` is finite). -/
theorem IsPrimeTwoSided.exists_le_of_sInf_minimal_le {Q : Ideal R} (hQ : IsPrimeTwoSided Q)
    {s : Set (Ideal R)} (hs : ∀ P ∈ s, IsMinimalPrime P) (hle : sInf s ≤ Q) :
    ∃ P ∈ s, P ≤ Q :=
  hQ.exists_le_of_sInf_le (finite_setOf_isMinimalPrime.subset hs)
    (fun P hP => (hs P hP).1.isTwoSided) hle

end FiniteInter

end JacobsonConjecture
