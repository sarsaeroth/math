import Mathlib

/-!
# Split extensions with fixed-point-free action; the matrices of Theorem L′

Paper statements (preprint, Part I, virtually free groups and the Landau counterexample):

* **Lemma (split extensions with fixed-point-free torsion)**, finite form: let `Δ` be a finite
  group acting on a finite abelian group `V` (written multiplicatively here) such that every
  `δ ≠ 1` fixes only the identity of `V`. Then
    `k(V ⋊ Δ) = k(Δ) + #(Δ-orbits on V ∖ {1})`.
  Lean: `Egyptian.SplitExt.card_conjClasses` (in the form
  `k(V ⋊ Δ) + 1 = k(Δ) + #(Δ-orbits on V)`) and `Egyptian.SplitExt.card_conjClasses'`
  (orbits on `V ∖ {1}` = orbits other than `{1}`).
* **Matrix facts for Theorem L′**: `A = [[0,-1],[1,-1]]`, `B = [[1,-3],[1,-2]]`. Over any
  commutative ring `A³ = B³ = 1`, `A ≠ 1`, `B ≠ 1` (so both have order 3 when `1 ≠ 0`),
  `AB = -[[1,-2],[0,1]]` and `(AB)² = [[1,-4],[0,1]]`; over a field in which `3 ≠ 0` (e.g.
  `ZMod p`, `p ≠ 3` prime) none of `A, A², B, B²` has a nonzero fixed vector (no eigenvalue 1).
  Lean: `Egyptian.SplitExt.A_pow_three`, `B_pow_three`, `orderOf_A`, `orderOf_B`, `AB_eq`,
  `AB_sq`, `A_fixed`, `A_sq_fixed`, `B_fixed`, `B_sq_fixed`, and the `ZMod p` versions
  `orderOf_A_zmod`, `orderOf_B_zmod`, `A_fixed_zmod`, ….

Not formalised: `⟨A, B⟩ = SL₂(p)`, and the infinite (virtually free) part of the lemma.
-/

namespace Egyptian.SplitExt

open SemidirectProduct

section SplitExtension

variable {V Δ : Type*} [CommGroup V] [Group Δ] (φ : Δ →* MulAut V)

/-- The orbit relation of `Δ` acting on `V` through `φ`. -/
def orbitSetoid : Setoid V where
  r v w := ∃ δ : Δ, φ δ v = w
  iseqv := by
    refine ⟨fun v => ⟨1, by simp⟩, ?_, ?_⟩
    · rintro v w ⟨δ, rfl⟩
      exact ⟨δ⁻¹, by rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl⟩
    · rintro u v w ⟨δ, rfl⟩ ⟨ε, rfl⟩
      exact ⟨ε * δ, by rw [map_mul, MulAut.mul_apply]⟩

/-- The set of `Δ`-orbits on `V`. -/
abbrev Orbits := Quotient (orbitSetoid φ)

variable {φ}

/-- Conjugation by `inl f` in `V ⋊ Δ`. -/
lemma conj_inl (f v : V) (s : Δ) :
    (inl f : V ⋊[φ] Δ) * ⟨v, s⟩ * (inl f)⁻¹ = ⟨f * v * φ s f⁻¹, s⟩ := by
  ext <;> simp [mul_left, mul_right, inv_left, inv_right]

lemma conj_inr (t : Δ) (s : Δ) :
    (inr t : V ⋊[φ] Δ) * ⟨1, s⟩ * (inr t)⁻¹ = ⟨1, t * s * t⁻¹⟩ := by
  ext <;> simp [mul_left, mul_right, inv_left, inv_right]

variable [Finite V]

/-- For `s` acting without nontrivial fixed points, every element of the coset `V s` is
conjugate to `(1, s)`. -/
lemma isConj_coset (hfpf : ∀ δ : Δ, δ ≠ 1 → ∀ v : V, φ δ v = v → v = 1) {s : Δ} (hs : s ≠ 1)
    (v : V) : IsConj (⟨v, s⟩ : V ⋊[φ] Δ) ⟨1, s⟩ := by
  -- `f ↦ f * (φ s f)⁻¹` is injective, hence surjective
  let ψ : V → V := fun f => f * (φ s f)⁻¹
  have hinj : Function.Injective ψ := by
    intro f f' h
    simp only [ψ] at h
    have : φ s (f'⁻¹ * f) = f'⁻¹ * f := by
      rw [map_mul, map_inv]
      calc (φ s f')⁻¹ * φ s f = f'⁻¹ * (f' * (φ s f')⁻¹) * φ s f := by group
        _ = f'⁻¹ * (f * (φ s f)⁻¹) * φ s f := by rw [h]
        _ = _ := by group
    have := hfpf s hs _ this
    exact (inv_mul_eq_one.mp this).symm
  obtain ⟨f, hf⟩ := (Finite.injective_iff_surjective.mp hinj) v⁻¹
  refine isConj_iff.mpr ⟨(inl f : V ⋊[φ] Δ), ?_⟩
  rw [conj_inl]
  ext
  · simp only [ψ] at hf
    simp only [map_inv]
    calc f * v * (φ s f)⁻¹ = (f * (φ s f)⁻¹) * v := by rw [mul_right_comm]
      _ = 1 := by rw [hf, inv_mul_cancel]
  · rfl

lemma isConj_of_right (hfpf : ∀ δ : Δ, δ ≠ 1 → ∀ v : V, φ δ v = v → v = 1)
    (g₁ g₂ : V ⋊[φ] Δ) (h : IsConj g₁.right g₂.right) (h2 : g₂.right ≠ 1) : IsConj g₁ g₂ := by
  have h1 : g₁.right ≠ 1 := by
    intro h1; rw [h1, isConj_one_right] at h; exact h2 h
  have e1 := isConj_coset hfpf h1 g₁.left
  have e2 := isConj_coset hfpf h2 g₂.left
  obtain ⟨t, ht⟩ := isConj_iff.mp h
  have e3 : IsConj (⟨1, g₁.right⟩ : V ⋊[φ] Δ) ⟨1, g₂.right⟩ := by
    refine isConj_iff.mpr ⟨inr t, ?_⟩
    rw [conj_inr, ht]
  exact (e1.trans e3).trans e2.symm

omit [Finite V] in
/-- Conjugacy of elements of `V` inside `V ⋊ Δ` is the `Δ`-orbit relation. -/
lemma isConj_inl_iff (v w : V) :
    IsConj (inl v : V ⋊[φ] Δ) (inl w) ↔ ∃ δ : Δ, φ δ v = w := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := isConj_iff.mp h
    refine ⟨c.right, ?_⟩
    have := congrArg SemidirectProduct.left hc
    simpa [mul_left, mul_right, inv_left] using this
  · rintro ⟨δ, rfl⟩
    exact isConj_iff.mpr ⟨inr δ, by rw [inl_aut, map_inv]⟩

variable [Finite Δ]

instance : Finite (V ⋊[φ] Δ) := Finite.of_equiv _ SemidirectProduct.equivProd.symm

/-- **Split-extension lemma** (finite form): if every `δ ≠ 1` acts on `V` without nontrivial
fixed points, then `k(V ⋊ Δ) + 1 = k(Δ) + #(Δ-orbits on V)`. -/
theorem card_conjClasses (hfpf : ∀ δ : Δ, δ ≠ 1 → ∀ v : V, φ δ v = v → v = 1) :
    Nat.card (ConjClasses (V ⋊[φ] Δ)) + 1 = Nat.card (ConjClasses Δ) + Nat.card (Orbits φ) := by
  classical
  have : Fintype (ConjClasses Δ) := Fintype.ofFinite _
  have : Finite (Orbits φ) := Quotient.finite _
  set F : ConjClasses (V ⋊[φ] Δ) → ConjClasses Δ := ConjClasses.map rightHom
  have hF : ∀ g, F (ConjClasses.mk g) = ConjClasses.mk g.right := fun g => rfl
  -- fibres over nontrivial classes are singletons
  have hfib : ∀ c : ConjClasses Δ, c ≠ ConjClasses.mk 1 → Nat.card {a // F a = c} = 1 := by
    intro c hc
    obtain ⟨s, rfl⟩ := ConjClasses.mk_surjective c
    have hs : s ≠ 1 := fun h => hc (by rw [h])
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩, ⟨⟨ConjClasses.mk (inr s), rfl⟩⟩⟩
    obtain ⟨g₁, rfl⟩ := ConjClasses.mk_surjective a
    obtain ⟨g₂, rfl⟩ := ConjClasses.mk_surjective b
    rw [hF, ConjClasses.mk_eq_mk_iff_isConj] at ha hb
    have h2 : g₂.right ≠ 1 := by
      intro h; rw [h, isConj_one_right] at hb; exact hs hb
    apply Subtype.ext
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_of_right hfpf g₁ g₂ (ha.trans hb.symm) h2)
  -- the fibre over the trivial class is the set of orbits
  have hfib1 : Nat.card {a // F a = ConjClasses.mk 1} = Nat.card (Orbits φ) := by
    symm
    let e : Orbits φ → {a // F a = ConjClasses.mk 1} := Quotient.lift
      (fun v => ⟨ConjClasses.mk (inl v), by rw [hF]; rfl⟩)
      (fun v w h => Subtype.ext (ConjClasses.mk_eq_mk_iff_isConj.mpr ((isConj_inl_iff v w).mpr h)))
    refine Nat.card_congr (Equiv.ofBijective e ⟨?_, ?_⟩)
    · intro x y hxy
      obtain ⟨v, rfl⟩ := Quotient.exists_rep x
      obtain ⟨w, rfl⟩ := Quotient.exists_rep y
      have := congrArg Subtype.val hxy
      simp only [e, Quotient.lift_mk] at this
      exact Quotient.sound ((isConj_inl_iff v w).mp (ConjClasses.mk_eq_mk_iff_isConj.mp this))
    · rintro ⟨a, ha⟩
      obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective a
      rw [hF, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left] at ha
      refine ⟨Quotient.mk _ g.left, Subtype.ext ?_⟩
      simp only [e, Quotient.lift_mk]
      congr 1
      rw [← inl_left_mul_inr_right g, ha, map_one, mul_one]
      rfl
  -- sum over fibres
  have hsum : Nat.card (ConjClasses (V ⋊[φ] Δ)) = ∑ c : ConjClasses Δ, Nat.card {a // F a = c} := by
    rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv F)]
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (ConjClasses.mk (1 : Δ))), hfib1,
    Finset.sum_congr rfl (fun c hc => hfib c (Finset.ne_of_mem_erase hc)), Finset.sum_const,
    smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  have : 0 < Nat.card (ConjClasses Δ) := Nat.card_pos
  omega

/-- **Split-extension lemma**, stated with orbits on `V ∖ {1}`: these are the orbits other
than the orbit `{1}` of the identity. -/
theorem card_conjClasses' (hfpf : ∀ δ : Δ, δ ≠ 1 → ∀ v : V, φ δ v = v → v = 1) :
    Nat.card (ConjClasses (V ⋊[φ] Δ)) = Nat.card (ConjClasses Δ) +
      Nat.card {O : Orbits φ // O ≠ Quotient.mk _ 1} := by
  classical
  have : Fintype (Orbits φ) := @Fintype.ofFinite _ (Quotient.finite _)
  have h := card_conjClasses hfpf
  have h2 : Nat.card {O : Orbits φ // O ≠ Quotient.mk _ 1} + 1 = Nat.card (Orbits φ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Nat.card_eq_fintype_card,
      Fintype.card_subtype_eq]
    have : 0 < Fintype.card (Orbits φ) := Fintype.card_pos_iff.mpr ⟨Quotient.mk _ 1⟩
    omega
  omega

omit [Finite V] [Finite Δ] in
/-- The orbit of `1` is `{1}`. -/
lemma orbit_one (v : V) : (Quotient.mk (orbitSetoid φ) v = Quotient.mk _ 1) ↔ v = 1 := by
  constructor
  · intro h
    obtain ⟨δ, hδ⟩ := Quotient.exact h
    have : φ δ v = φ δ 1 := by rw [hδ, map_one]
    exact (φ δ).injective this
  · rintro rfl; rfl

end SplitExtension

/-! ### The matrices `A` and `B` -/

section Matrices

open Matrix

variable {R : Type*} [CommRing R]

/-- `A = [[0,-1],[1,-1]]`. -/
def A : Matrix (Fin 2) (Fin 2) R := !![0, -1; 1, -1]
/-- `B = [[1,-3],[1,-2]]`. -/
def B : Matrix (Fin 2) (Fin 2) R := !![1, -3; 1, -2]

theorem A_pow_three : (A : Matrix (Fin 2) (Fin 2) R) ^ 3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [A, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

theorem B_pow_three : (B : Matrix (Fin 2) (Fin 2) R) ^ 3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [B, pow_succ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem AB_eq : (A : Matrix (Fin 2) (Fin 2) R) * B = -!![1, -2; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem AB_sq : ((A : Matrix (Fin 2) (Fin 2) R) * B) ^ 2 = !![1, -4; 0, 1] := by
  rw [AB_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem A_ne_one [Nontrivial R] : (A : Matrix (Fin 2) (Fin 2) R) ≠ 1 := by
  intro h
  have := congrFun (congrFun h 1) 0
  simp [A] at this

theorem B_ne_one [Nontrivial R] : (B : Matrix (Fin 2) (Fin 2) R) ≠ 1 := by
  intro h
  have := congrFun (congrFun h 1) 0
  simp [B] at this

theorem orderOf_A [Nontrivial R] : orderOf (A : Matrix (Fin 2) (Fin 2) R) = 3 :=
  orderOf_eq_prime A_pow_three A_ne_one

theorem orderOf_B [Nontrivial R] : orderOf (B : Matrix (Fin 2) (Fin 2) R) = 3 :=
  orderOf_eq_prime B_pow_three B_ne_one

theorem A_sq : (A : Matrix (Fin 2) (Fin 2) R) ^ 2 = !![-1, 1; -1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

theorem B_sq : (B : Matrix (Fin 2) (Fin 2) R) ^ 2 = !![-2, 3; -1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [B, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring

section Field

variable {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
include h3

lemma eq_zero_of_three_mul {a : K} (h : 3 * a = 0) : a = 0 :=
  (mul_eq_zero.mp h).resolve_left h3

/-- `A` has no eigenvalue `1` when `3 ≠ 0`. -/
theorem A_fixed (v : Fin 2 → K) (h : A *ᵥ v = v) : v = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [A, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have e1 : v 1 = 0 := eq_zero_of_three_mul h3 (by linear_combination -h0 - h1)
  have e0 : v 0 = 0 := by linear_combination -h0 - e1
  ext i; fin_cases i <;> simp [e0, e1]

/-- `A²` has no eigenvalue `1` when `3 ≠ 0`. -/
theorem A_sq_fixed (v : Fin 2 → K) (h : (A ^ 2) *ᵥ v = v) : v = 0 := by
  rw [A_sq] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have e0 : v 0 = 0 := eq_zero_of_three_mul h3 (by linear_combination -h0 - h1)
  have e1 : v 1 = 0 := by linear_combination -h1 - e0
  ext i; fin_cases i <;> simp [e0, e1]

/-- `B` has no eigenvalue `1` when `3 ≠ 0`. -/
theorem B_fixed (v : Fin 2 → K) (h : B *ᵥ v = v) : v = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [B, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have e1 : v 1 = 0 := h0.resolve_left h3
  have e0 : v 0 = 0 := by linear_combination h1 + 3 * e1
  ext i; fin_cases i <;> simp [e0, e1]

/-- `B²` has no eigenvalue `1` when `3 ≠ 0`. -/
theorem B_sq_fixed (v : Fin 2 → K) (h : (B ^ 2) *ᵥ v = v) : v = 0 := by
  rw [B_sq] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have e0 : v 0 = 0 := h1
  have e1 : v 1 = 0 := eq_zero_of_three_mul h3 (by linear_combination h0 + 3 * e0)
  ext i; fin_cases i <;> simp [e0, e1]

end Field

section ZModP

variable {p : ℕ} [Fact p.Prime]

lemma three_ne_zero_zmod (hp3 : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  intro h
  have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp3 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp this)

theorem orderOf_A_zmod : orderOf (A : Matrix (Fin 2) (Fin 2) (ZMod p)) = 3 := orderOf_A
theorem orderOf_B_zmod : orderOf (B : Matrix (Fin 2) (Fin 2) (ZMod p)) = 3 := orderOf_B
theorem AB_sq_zmod : ((A : Matrix (Fin 2) (Fin 2) (ZMod p)) * B) ^ 2 = !![1, -4; 0, 1] := AB_sq

theorem A_fixed_zmod (hp3 : p ≠ 3) (v : Fin 2 → ZMod p) (h : A *ᵥ v = v) : v = 0 :=
  A_fixed (three_ne_zero_zmod hp3) v h
theorem A_sq_fixed_zmod (hp3 : p ≠ 3) (v : Fin 2 → ZMod p) (h : (A ^ 2) *ᵥ v = v) : v = 0 :=
  A_sq_fixed (three_ne_zero_zmod hp3) v h
theorem B_fixed_zmod (hp3 : p ≠ 3) (v : Fin 2 → ZMod p) (h : B *ᵥ v = v) : v = 0 :=
  B_fixed (three_ne_zero_zmod hp3) v h
theorem B_sq_fixed_zmod (hp3 : p ≠ 3) (v : Fin 2 → ZMod p) (h : (B ^ 2) *ᵥ v = v) : v = 0 :=
  B_sq_fixed (three_ne_zero_zmod hp3) v h

end ZModP

end Matrices

end Egyptian.SplitExt
