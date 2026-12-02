import Mathlib

/-!
# G1: the combinatorics of index-`m` sublattices (`m` prime)

For a prime `m` and `r ≥ 1`, a point `x` of `ℙ^{r-1}(𝔽_m)`, represented by `a = x.rep ≠ 0`, gives the
sublattice `Λ_x = {e ∈ ℤ^r : a · ē = 0 (mod m)}` (`latt`), of index `m` (`latt_index`).
(Conversely every sublattice of index `m` contains `mℤ^r` and is of this form; that direction is
not formalized.)

* `card_points`: there are `1 + m + ⋯ + m^{r-1}` points (`m² + m + 1` for `r = 3`, `m + 1` for
  `r = 2`).
* `card_points_orth`: a vector `ē ≠ 0` is orthogonal to exactly `1 + m + ⋯ + m^{r-2}` of them
  (`m + 1` for `r = 3`, `1` for `r = 2`); i.e. `e ≢ 0 (mod m)` lies in exactly that many `Λ_x`
  (`mem_latt_iff`).
* `G1_count`: if a finite `E ⊆ ℤ^r`, with no `e ≡ 0 (mod m)`, meets every `Λ_x`, then
  `#ℙ^{r-1}(𝔽_m) ≤ |E| · #ℙ^{r-2}(𝔽_m)`; for `r = 3`: `m² + m + 1 ≤ |E|(m + 1)`, so `|E| > m`.
-/

namespace G1

open scoped LinearAlgebra.Projectivization

variable (m : ℕ) [Fact m.Prime] (r : ℕ)

/-- The functional `a ↦ a · v` on `𝔽_m^r`. -/
def dotL (v : Fin r → ZMod m) : (Fin r → ZMod m) →ₗ[ZMod m] ZMod m where
  toFun a := a ⬝ᵥ v
  map_add' a b := add_dotProduct a b v
  map_smul' c a := by simp [smul_dotProduct]

lemma dotL_surjective {v : Fin r → ZMod m} (hv : v ≠ 0) : Function.Surjective (dotL m r v) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  intro t
  refine ⟨Pi.single i (t / v i), ?_⟩
  simp only [dotL, LinearMap.coe_mk, AddHom.coe_mk, single_dotProduct]
  field_simp

/-- **Number of points.** `#ℙ^{r-1}(𝔽_m) = 1 + m + ⋯ + m^{r-1}`. -/
theorem card_points :
    Nat.card (ℙ (ZMod m) (Fin r → ZMod m)) = ∑ i ∈ Finset.range r, m ^ i := by
  rw [Projectivization.card_of_finrank (ZMod m) _ (Module.finrank_fin_fun (ZMod m)), Nat.card_zmod]

/-- **Points orthogonal to a non-zero vector.** For `v ≠ 0`, exactly `1 + m + ⋯ + m^{r-2}` points
`x` satisfy `x.rep · v = 0`. -/
theorem card_points_orth {v : Fin r → ZMod m} (hv : v ≠ 0) :
    Nat.card {x : ℙ (ZMod m) (Fin r → ZMod m) // x.rep ⬝ᵥ v = 0} =
      ∑ i ∈ Finset.range (r - 1), m ^ i := by
  set K := LinearMap.ker (dotL m r v)
  have hK : Module.finrank (ZMod m) K = r - 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (dotL m r v)
    rw [LinearMap.range_eq_top.mpr (dotL_surjective m r hv), finrank_top,
      Module.finrank_self, Module.finrank_fin_fun] at h
    have e : Module.finrank (ZMod m) K = Module.finrank (ZMod m) (dotL m r v).ker := rfl
    omega
  have hinj : Function.Injective (K.subtype) := K.injective_subtype
  let f := Projectivization.map (σ := RingHom.id (ZMod m)) K.subtype hinj
  have finj : Function.Injective f := Projectivization.map_injective _ hinj
  have hrange : Set.range f = {x | x.rep ⬝ᵥ v = 0} := by
    ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, rfl⟩
      induction y using Projectivization.ind with
      | h w hw =>
        simp only [f]
        rw [Projectivization.map_mk]
        obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod m) (K.subtype w)
          (by simpa using hw)
        rw [← ha]
        have : (w : Fin r → ZMod m) ⬝ᵥ v = 0 := w.2
        simp [Units.smul_def, smul_dotProduct, this]
    · intro hx
      refine ⟨Projectivization.mk (ZMod m) (⟨x.rep, LinearMap.mem_ker.mpr hx⟩ : K) ?_, ?_⟩
      · intro h0; exact x.rep_ne_zero (congrArg Subtype.val h0)
      · simp only [f]
        rw [Projectivization.map_mk]
        exact Projectivization.mk_rep x
  calc Nat.card {x : ℙ (ZMod m) (Fin r → ZMod m) // x.rep ⬝ᵥ v = 0}
      = Nat.card (Set.range f) := by rw [hrange]; rfl
    _ = Nat.card (ℙ (ZMod m) K) := Nat.card_range_of_injective finj
    _ = ∑ i ∈ Finset.range (r - 1), m ^ i := by
      rw [Projectivization.card_of_finrank (ZMod m) _ hK, Nat.card_zmod]

/-- Reduction mod `m` of an integer vector. -/
def red (e : Fin r → ℤ) : Fin r → ZMod m := fun i => (e i : ZMod m)

/-- The sublattice `Λ_x = {e ∈ ℤ^r : x.rep · ē = 0}` attached to a point `x`. -/
lemma red_zero : red m r 0 = 0 := by funext i; simp [red]

lemma red_add (a b : Fin r → ℤ) : red m r (a + b) = red m r a + red m r b := by
  funext i; simp [red]

noncomputable def lattHom (x : ℙ (ZMod m) (Fin r → ZMod m)) : (Fin r → ℤ) →+ ZMod m where
  toFun e := x.rep ⬝ᵥ red m r e
  map_zero' := by simp only [red_zero, dotProduct_zero]
  map_add' a b := by simp only [red_add, dotProduct_add]

noncomputable def latt (x : ℙ (ZMod m) (Fin r → ZMod m)) : AddSubgroup (Fin r → ℤ) := (lattHom m r x).ker

lemma mem_latt_iff (x : ℙ (ZMod m) (Fin r → ZMod m)) (e : Fin r → ℤ) :
    e ∈ latt m r x ↔ x.rep ⬝ᵥ red m r e = 0 := Iff.rfl

/-- `Λ_x` has index `m` in `ℤ^r`. -/
theorem latt_index (x : ℙ (ZMod m) (Fin r → ZMod m)) : (latt m r x).index = m := by
  classical
  rw [latt, AddSubgroup.index_ker]
  have hsurj : Function.Surjective (lattHom m r x) := by
    obtain ⟨i, hi⟩ : ∃ i, x.rep i ≠ 0 := by
      by_contra h; push Not at h; exact x.rep_ne_zero (funext h)
    intro t
    refine ⟨Pi.single i ((t / x.rep i).val : ℤ), ?_⟩
    simp only [lattHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have : red m r (Pi.single i ((t / x.rep i).val : ℤ)) = Pi.single i (t / x.rep i) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [red]
      · simp [red, hj]
    rw [this, dotProduct_single]
    field_simp
  rw [AddMonoidHom.range_eq_top.mpr hsurj]
  simp

/-- **G1, counting core.** Let `E ⊆ ℤ^r` be finite with no `e ≡ 0 (mod m)`. If `E` meets every
lattice `Λ_x`, then `#ℙ^{r-1}(𝔽_m) ≤ |E| · #ℙ^{r-2}(𝔽_m)`. -/
theorem G1_count (E : Finset (Fin r → ℤ)) (hE : ∀ e ∈ E, red m r e ≠ 0)
    (hmeet : ∀ x : ℙ (ZMod m) (Fin r → ZMod m), ∃ e ∈ E, e ∈ latt m r x) :
    ∑ i ∈ Finset.range r, m ^ i ≤ E.card * ∑ i ∈ Finset.range (r - 1), m ^ i := by
  classical
  have : Fintype (ℙ (ZMod m) (Fin r → ZMod m)) := Fintype.ofFinite _
  rw [← card_points, Nat.card_eq_fintype_card, ← Finset.card_univ]
  have hcover : (Finset.univ : Finset (ℙ (ZMod m) (Fin r → ZMod m))) ⊆
      E.biUnion (fun e => Finset.univ.filter (fun x => x.rep ⬝ᵥ red m r e = 0)) := by
    intro x _
    obtain ⟨e, he, hx⟩ := hmeet x
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
  rw [← smul_eq_mul, ← Finset.sum_const]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro e he
  rw [← card_points_orth m r (hE e he), Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **G1 for three bases.** `m² + m + 1 ≤ |E| (m + 1)`; in particular `|E| > m`. -/
theorem G1_three (E : Finset (Fin 3 → ℤ)) (hE : ∀ e ∈ E, red m 3 e ≠ 0)
    (hmeet : ∀ x : ℙ (ZMod m) (Fin 3 → ZMod m), ∃ e ∈ E, e ∈ latt m 3 x) :
    m ^ 2 + m + 1 ≤ E.card * (m + 1) ∧ m < E.card := by
  have h := G1_count m 3 E hE hmeet
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one] at h
  have hm := (Fact.out : m.Prime).two_le
  refine ⟨by nlinarith, ?_⟩
  by_contra hlt
  push Not at hlt
  have : E.card * (m + 1) ≤ m * (m + 1) := Nat.mul_le_mul_right _ hlt
  nlinarith

/-- **G1 for two bases.** Every `ē ≠ 0` lies in exactly one of the `m + 1` lattices `Λ_x`. -/
theorem G1_two {v : Fin 2 → ZMod m} (hv : v ≠ 0) :
    Nat.card (ℙ (ZMod m) (Fin 2 → ZMod m)) = m + 1 ∧
      Nat.card {x : ℙ (ZMod m) (Fin 2 → ZMod m) // x.rep ⬝ᵥ v = 0} = 1 := by
  rw [card_points, card_points_orth m 2 hv]
  simp [Finset.sum_range_succ, add_comm]

/-- Reduction mod `m` as an additive homomorphism. -/
def redHom : (Fin r → ℤ) →+ (Fin r → ZMod m) where
  toFun := red m r
  map_zero' := red_zero m r
  map_add' := red_add m r

/-- **G1, the converse.** Every subgroup of `ℤ^r` of prime index `m` is one of the lattices `Λ_x`,
`x ∈ ℙ^{r-1}(𝔽_m)`. (So the lattices counted in `card_points` are all the sublattices of index `m`.) -/
theorem exists_latt_eq (L : AddSubgroup (Fin r → ℤ)) (hL : L.index = m) :
    ∃ x : ℙ (ZMod m) (Fin r → ZMod m), L = latt m r x := by
  classical
  have hm := (Fact.out : m.Prime)
  -- `ker red ⊆ L`
  have hker : ∀ e, red m r e = 0 → e ∈ L := by
    intro e he
    have hdiv : ∀ i, (m : ℤ) ∣ e i := fun i => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; exact congrFun he i
    have : e = (m : ℕ) • (fun i => e i / m) := by
      ext i; simp only [Pi.smul_apply, nsmul_eq_mul]; push_cast
      exact (Int.mul_ediv_cancel' (hdiv i)).symm
    rw [this, ← hL]
    exact L.nsmul_index_mem _
  set W := L.map (redHom m r)
  set Wsub := AddSubgroup.toZModSubmodule m W
  have hne : Wsub ≠ ⊤ := by
    intro htop
    apply hm.one_lt.ne'
    rw [← hL, AddSubgroup.index_eq_one, eq_top_iff]
    intro e _
    have : red m r e ∈ W := by
      have : red m r e ∈ Wsub := htop ▸ Submodule.mem_top
      exact this
    obtain ⟨l, hl, hle⟩ := AddSubgroup.mem_map.mp this
    have hsub : red m r (e - l) = 0 := by
      have : red m r (e - l + l) = red m r (e - l) + red m r l := red_add m r _ _
      rw [sub_add_cancel] at this
      have h2 : red m r l = red m r e := hle
      rw [h2] at this
      have := this.symm; rwa [add_eq_right] at this
    have := L.add_mem (hker _ hsub) hl
    rwa [sub_add_cancel] at this
  obtain ⟨f, hf0, hle⟩ := Wsub.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
  set a : Fin r → ZMod m := fun i => f (fun j => if i = j then 1 else 0)
  have hfa : ∀ v, f v = a ⬝ᵥ v := by
    intro v
    rw [LinearMap.pi_apply_eq_sum_univ f v, dotProduct]
    apply Finset.sum_congr rfl
    intro i _; simp only [smul_eq_mul, a]; ring
  have ha : a ≠ 0 := by
    intro h0; apply hf0; apply LinearMap.ext; intro v; rw [hfa, h0, zero_dotProduct]; rfl
  set x := Projectivization.mk (ZMod m) a ha
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod m) a ha
  have hLle : L ≤ latt m r x := by
    intro e he
    rw [mem_latt_iff]
    have h1 : red m r e ∈ Wsub := AddSubgroup.mem_map.mpr ⟨e, he, rfl⟩
    have h2 := hle h1
    rw [LinearMap.mem_ker, hfa] at h2
    show (Projectivization.mk (ZMod m) a ha).rep ⬝ᵥ red m r e = 0
    rw [← hu, Units.smul_def, smul_dotProduct, h2, smul_zero]
  refine ⟨x, le_antisymm hLle ?_⟩
  have h := AddSubgroup.relIndex_mul_index hLle
  rw [latt_index, hL] at h
  have h1 : L.relIndex (latt m r x) = 1 := by
    have := hm.pos
    nlinarith [h]
  exact AddSubgroup.relIndex_eq_one.mp h1

end G1
