import Mathlib

/-!
# Finite-level crystallographic class counting

Paper statements covered (preprint, Part I, crystallographic completions, finite level):

* **Conjugation formula.** In a semidirect product `N ⋊[φ] H`, conjugating `x = (v, h)` by
  `a ∈ N` gives `(a · v · φ_h(a)⁻¹, h)`; for abelian `N` written additively this is
  `a x a⁻¹ = (v + (1 − h)a, h)` (`Egyptian.CrystFinite.inl_conj`).
* **Orbits in a coset.** For abelian `N`, the elements of the coset `N · h` that are conjugate to
  `x = (v, h)` under the normal subgroup `N` are exactly the `(w, h)` with
  `w ∈ v + range(1 − h)` (`Egyptian.CrystFinite.conj_by_N_iff`, `conj_by_N_iff_quotient`), so the
  `N`-orbits in the coset are in bijection with `coker(1 − h) = N / range(1 − h)`.
* **Counting.** `|coker(1 − h)| = |ker(1 − h)|` (`card_coker_eq_card_ker`), and the core
  linear-algebra identity `|range(1 − h)| · |ker(1 − h)| = mⁿ` on `(ZMod m)ⁿ`
  (`card_range_mul_card_ker_zmod`, and the semidirect-product version
  `card_range_mul_card_ker_semidirect`).

Here `1 − h` is the multiplicative map `δ_h : n ↦ n · (φ_h n)⁻¹` (a homomorphism because `N` is
commutative); its kernel is the fixed-point subgroup of `h`.  The matrix group `H ≤ GL_n(ZMod m)`
of the paper is the special case of an arbitrary action `φ : H →* MulAut (Multiplicative V)`
with `V = Fin n → ZMod m` (every additive automorphism of `(ZMod m)ⁿ` is `ZMod m`-linear).
-/

namespace Egyptian.CrystFinite

open SemidirectProduct

section General

variable {N H : Type*} [Group N] [Group H] {φ : H →* MulAut N}

/-- Conjugation of `x = (v, h)` by an element `a` of the normal subgroup `N`. -/
theorem inl_conj (a : N) (x : N ⋊[φ] H) :
    inl a * x * (inl a)⁻¹ = ⟨a * x.left * φ x.right a⁻¹, x.right⟩ := by
  ext <;> simp [mul_assoc]

end General

section Abelian

variable {N H : Type*} [CommGroup N] [Group H] (φ : H →* MulAut N)

/-- The map `δ_h : n ↦ n · (φ_h n)⁻¹`, i.e. `1 − h` in additive notation. -/
def delta (h : H) : N →* N where
  toFun n := n * (φ h n)⁻¹
  map_one' := by simp
  map_mul' a b := by
    simp only [map_mul, mul_inv]
    ac_rfl

@[simp] theorem delta_apply (h : H) (n : N) : delta φ h n = n * (φ h n)⁻¹ := rfl

/-- The kernel of `1 − h` is the fixed-point subgroup of `h`. -/
theorem mem_ker_delta (h : H) (n : N) : n ∈ (delta φ h).ker ↔ φ h n = n := by
  rw [MonoidHom.mem_ker, delta_apply, mul_inv_eq_one, eq_comm]

/-- **Conjugation formula, abelian case**: `a (v,h) a⁻¹ = (v + (1−h) a, h)`. -/
theorem inl_conj_comm (a : N) (v : N) (h : H) :
    inl a * (⟨v, h⟩ : N ⋊[φ] H) * (inl a)⁻¹ = ⟨v * delta φ h a, h⟩ := by
  rw [inl_conj]
  ext
  · simp only [delta_apply, map_inv]
    ac_rfl
  · rfl

/-- **Orbits in the coset of `h`**: `(w, h)` is conjugate to `(v, h)` under `N` iff
`w ∈ v + range(1 − h)`. -/
theorem conj_by_N_iff (v w : N) (h : H) :
    (∃ a : N, inl a * (⟨v, h⟩ : N ⋊[φ] H) * (inl a)⁻¹ = ⟨w, h⟩) ↔
      v⁻¹ * w ∈ (delta φ h).range := by
  constructor
  · rintro ⟨a, ha⟩
    rw [inl_conj_comm] at ha
    have : v * delta φ h a = w := congrArg SemidirectProduct.left ha
    exact ⟨a, by rw [← this]; group⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [inl_conj_comm, ha]
    congr 1
    group

/-- The same statement: the `N`-orbits in the coset `N · h` are the fibres of
`N → coker(1 − h)`. -/
theorem conj_by_N_iff_quotient (v w : N) (h : H) :
    (∃ a : N, inl a * (⟨v, h⟩ : N ⋊[φ] H) * (inl a)⁻¹ = ⟨w, h⟩) ↔
      (QuotientGroup.mk v : N ⧸ (delta φ h).range) = QuotientGroup.mk w := by
  rw [conj_by_N_iff, QuotientGroup.eq]

/-- `|N| = |coker(1 − h)| · |range(1 − h)|`. -/
theorem card_eq_coker_mul_range (h : H) :
    Nat.card N = Nat.card (N ⧸ (delta φ h).range) * Nat.card (delta φ h).range :=
  Subgroup.card_eq_card_quotient_mul_card_subgroup _

/-- `|N| = |range(1 − h)| · |ker(1 − h)|` (first isomorphism theorem). -/
theorem card_eq_range_mul_ker (h : H) :
    Nat.card N = Nat.card (delta φ h).range * Nat.card (delta φ h).ker := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (delta φ h).ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (delta φ h)).toEquiv]

/-- **Number of `N`-orbits in the coset of `h`**: `|coker(1 − h)| = |ker(1 − h)|`, for finite
`N`. -/
theorem card_coker_eq_card_ker [Finite N] (h : H) :
    Nat.card (N ⧸ (delta φ h).range) = Nat.card (delta φ h).ker := by
  have h1 := card_eq_coker_mul_range φ h
  have h2 := card_eq_range_mul_ker φ h
  have hpos : 0 < Nat.card (delta φ h).range := Nat.card_pos
  rw [h1, mul_comm (Nat.card (delta φ h).range)] at h2
  exact Nat.eq_of_mul_eq_mul_right hpos h2

end Abelian

section ZModN

/-- **Core linear-algebra identity** on `(ZMod m)ⁿ`: for every additive endomorphism `f`
(e.g. `f = 1 − h` for a matrix `h`), `|range f| · |ker f| = mⁿ`. -/
theorem card_range_mul_card_ker_zmod {m n : ℕ} [NeZero m]
    (f : (Fin n → ZMod m) →+ (Fin n → ZMod m)) :
    Nat.card f.range * Nat.card f.ker = m ^ n := by
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv,
    ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup]
  simp [Nat.card_eq_fintype_card, ZMod.card]

/-- `|coker f| = |ker f|` for an additive endomorphism of `(ZMod m)ⁿ`. -/
theorem card_coker_eq_card_ker_zmod {m n : ℕ} [NeZero m]
    (f : (Fin n → ZMod m) →+ (Fin n → ZMod m)) :
    Nat.card ((Fin n → ZMod m) ⧸ f.range) = Nat.card f.ker := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.range
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv] at h2
  rw [h2, mul_comm] at h1
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  exact (Nat.eq_of_mul_eq_mul_right hpos h1).symm

/-- The identity `|range(1 − h)| · |ker(1 − h)| = mⁿ` in the semidirect product
`(ZMod m)ⁿ ⋊ H`, for any action of `H` by automorphisms (in particular a matrix group). -/
theorem card_range_mul_card_ker_semidirect {m n : ℕ} [NeZero m] {H : Type*} [Group H]
    (φ : H →* MulAut (Multiplicative (Fin n → ZMod m))) (h : H) :
    Nat.card (delta φ h).range * Nat.card (delta φ h).ker = m ^ n := by
  rw [← card_eq_range_mul_ker]
  simp [Nat.card_eq_fintype_card, ZMod.card]

/-- Hence the number of `(ZMod m)ⁿ`-orbits in the coset of `h` is `mⁿ / |range(1 − h)|`. -/
theorem card_orbits_semidirect {m n : ℕ} [NeZero m] {H : Type*} [Group H]
    (φ : H →* MulAut (Multiplicative (Fin n → ZMod m))) (h : H) :
    Nat.card (Multiplicative (Fin n → ZMod m) ⧸ (delta φ h).range) * Nat.card (delta φ h).range
      = m ^ n := by
  rw [card_coker_eq_card_ker, mul_comm, card_range_mul_card_ker_semidirect]

end ZModN

end Egyptian.CrystFinite
