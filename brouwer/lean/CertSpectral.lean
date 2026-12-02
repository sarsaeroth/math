import CertComplete
import Duality
import Mathlib.Data.List.GetD

/-!
# Soundness of the spectral certificates

* `gram_entry`: the facet Gram matrix `∂ᵀ∂` has entry `gramF F F'` at two facets of equal size
  (`#F` on the diagonal, the sign `(-1)^(pos_F x + pos_F' x')` if `F ∖ F' = {x}`, `F' ∖ F = {x'}`,
  and `0` otherwise), and `0` outside `𝓕 × 𝓕`.
* `gramF_map`: relabelling the vertices by any injective map multiplies `gramF F F'` by
  `sgn F · sgn F'` with `sgn F = ±1`.
* `lgram_eq`: the computable `lgram` agrees with `gramF` on duplicate-free lists.
* `cert_quad`: a certificate accepted by `certOK` gives `Q·zᵀMz ≤ ∑_A a (u·z)² + Y‖z‖²`.
* `spectral_bound`: if a family `X` is carried by an injective vertex map onto the listed family
  `Z` and `certOK t bound Z c`, then `λ₁ + ⋯ + λ_t ≤ bound` for the Laplacian of `X`.
-/

namespace Simplicial.Cert

open Finset Matrix

section Order

variable {α : Type*} [LinearOrder α]

def posF (F : Finset α) (x : α) : ℕ := #(F.filter (· < x))

/-- the facet Gram entry of two facets of equal size -/
def gramF (F F' : Finset α) : ℤ :=
  if #(F \ F') = 0 then (#F : ℤ)
  else if #(F \ F') = 1 then (-1) ^ (∑ x ∈ F \ F', posF F x + ∑ x ∈ F' \ F, posF F' x) else 0

lemma neg_one_pow_ite (n : ℕ) : ((-1 : ℤ) ^ n) = if Nat.beq (n % 2) 0 then 1 else -1 := by
  rcases Nat.even_or_odd n with h | h
  · have h2 : n % 2 = 0 := Nat.even_iff.1 h
    rw [h.neg_one_pow, h2]; rfl
  · have h2 : n % 2 = 1 := Nat.odd_iff.1 h
    rw [h.neg_one_pow, h2]; rfl

lemma posL_eq {a : List ℕ} (ha : a.Nodup) (x : ℕ) : posL a x = posF a.toFinset x := by
  unfold posL posF
  rw [← List.toFinset_card_of_nodup (ha.filter _), List.toFinset_filter]
  congr 1

lemma sgnExp_eq {a b : List ℕ} (ha : a.Nodup) :
    sgnExp a b = ∑ x ∈ a.toFinset \ b.toFinset, posF a.toFinset x := by
  unfold sgnExp
  have hd : (diffL a b).Nodup := ha.filter _
  have ht : (diffL a b).toFinset = a.toFinset \ b.toFinset := by
    unfold diffL; rw [List.toFinset_filter]; ext y; simp [memL_false]
  rw [← ht, List.sum_toFinset _ hd]
  congr 1
  exact List.map_congr_left fun x _ => posL_eq ha x

lemma lgram_eq {a b : List ℕ} (ha : a.Nodup) (hb : b.Nodup) :
    lgram a b = gramF a.toFinset b.toFinset := by
  unfold lgram gramF
  rw [diffL_length ha, sgnExp_eq ha, sgnExp_eq hb, List.toFinset_card_of_nodup ha]
  rcases Nat.lt_trichotomy #(a.toFinset \ b.toFinset) 1 with h | h | h
  · have h0 : #(a.toFinset \ b.toFinset) = 0 := by omega
    rw [h0]; simp
  · rw [h, neg_one_pow_ite]; simp
  · obtain ⟨n, hn⟩ : ∃ n, #(a.toFinset \ b.toFinset) = n + 2 := ⟨_, (Nat.sub_add_cancel h).symm⟩
    rw [hn]; simp

/-! ### Relabelling -/

variable {β : Type*} [LinearOrder β]

/-- the sign of the vertex map `φ` on `F` (product over inverted pairs) -/
def sgn (φ : α ↪ β) (F : Finset α) : ℤ :=
  ∏ a ∈ F, ∏ b ∈ F, if a < b ∧ φ b < φ a then -1 else 1

lemma sgn_sq (φ : α ↪ β) (F : Finset α) : sgn φ F * sgn φ F = 1 := by
  unfold sgn
  rw [← prod_mul_distrib]
  refine prod_eq_one fun a _ => ?_
  rw [← prod_mul_distrib]
  refine prod_eq_one fun b _ => ?_
  split_ifs <;> norm_num

lemma prod_sign_filter (G : Finset α) (p : α → Prop) [DecidablePred p] :
    ∏ y ∈ G, (if p y then (-1 : ℤ) else 1) = (-1) ^ #(G.filter p) := by
  rw [prod_ite, prod_const_one, mul_one, prod_const]

lemma sgn_insert (φ : α ↪ β) {x : α} {G : Finset α} (hx : x ∉ G) :
    sgn φ (insert x G) = sgn φ G * (-1) ^ posF (insert x G) x *
      (-1) ^ posF ((insert x G).map φ) (φ x) := by
  unfold sgn
  rw [prod_insert hx, prod_insert hx]
  simp only [lt_irrefl, false_and, if_false, one_mul]
  rw [prod_congr rfl fun a _ => prod_insert hx, prod_mul_distrib]
  have key : ∀ y ∈ G, (if x < y ∧ φ y < φ x then (-1 : ℤ) else 1) *
      (if y < x ∧ φ x < φ y then -1 else 1) =
      (if y < x then -1 else 1) * (if φ y < φ x then -1 else 1) := by
    intro y hy
    have hne : y ≠ x := fun h => hx (h ▸ hy)
    have hne' : φ y ≠ φ x := fun h => hne (φ.injective h)
    rcases lt_or_gt_of_ne hne with h1 | h1 <;> rcases lt_or_gt_of_ne hne' with h2 | h2 <;>
      simp [h1, h2, lt_asymm h1, lt_asymm h2]
  have e1 : posF (insert x G) x = #(G.filter (· < x)) := by
    unfold posF; rw [filter_insert, if_neg (lt_irrefl x)]
  have e2 : posF ((insert x G).map φ) (φ x) = #(G.filter (fun y => φ y < φ x)) := by
    unfold posF
    rw [map_insert, filter_insert, if_neg (lt_irrefl _), filter_map, card_map]
    rfl
  rw [e1, e2, ← prod_sign_filter, ← prod_sign_filter]
  have hAB : (∏ y ∈ G, if x < y ∧ φ y < φ x then (-1 : ℤ) else 1) *
      (∏ y ∈ G, if y < x ∧ φ x < φ y then (-1 : ℤ) else 1) =
      (∏ y ∈ G, if y < x then (-1 : ℤ) else 1) * (∏ y ∈ G, if φ y < φ x then (-1 : ℤ) else 1) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]; exact prod_congr rfl key
  set S := ∏ a ∈ G, ∏ b ∈ G, if a < b ∧ φ b < φ a then (-1 : ℤ) else 1
  set A := ∏ y ∈ G, if x < y ∧ φ y < φ x then (-1 : ℤ) else 1
  set B := ∏ y ∈ G, if y < x ∧ φ x < φ y then (-1 : ℤ) else 1
  linear_combination S * hAB

lemma split_adj {F F' : Finset α} (hc : #F = #F') (h1 : #(F \ F') = 1) :
    ∃ x x', x ∉ F ∩ F' ∧ x' ∉ F ∩ F' ∧ F = insert x (F ∩ F') ∧ F' = insert x' (F ∩ F') ∧
      F \ F' = {x} ∧ F' \ F = {x'} := by
  obtain ⟨x, hx⟩ := card_eq_one.1 h1
  obtain ⟨x', hx'⟩ := card_eq_one.1 ((card_sdiff_comm hc).symm.trans h1)
  have hxF : x ∈ F ∧ x ∉ F' := mem_sdiff.1 (hx ▸ mem_singleton_self x)
  have hxF' : x' ∈ F' ∧ x' ∉ F := mem_sdiff.1 (hx' ▸ mem_singleton_self x')
  refine ⟨x, x', fun h => hxF.2 (mem_inter.1 h).2, fun h => hxF'.2 (mem_inter.1 h).1, ?_, ?_, hx, hx'⟩
  · ext y; constructor
    · intro hy
      by_cases hy' : y ∈ F'
      · exact mem_insert_of_mem (mem_inter.2 ⟨hy, hy'⟩)
      · have : y ∈ F \ F' := mem_sdiff.2 ⟨hy, hy'⟩
        rw [hx, mem_singleton] at this; rw [this]; exact mem_insert_self _ _
    · intro hy
      rcases mem_insert.1 hy with rfl | hy
      · exact hxF.1
      · exact (mem_inter.1 hy).1
  · ext y; constructor
    · intro hy
      by_cases hy' : y ∈ F
      · exact mem_insert_of_mem (mem_inter.2 ⟨hy', hy⟩)
      · have : y ∈ F' \ F := mem_sdiff.2 ⟨hy, hy'⟩
        rw [hx', mem_singleton] at this; rw [this]; exact mem_insert_self _ _
    · intro hy
      rcases mem_insert.1 hy with rfl | hy
      · exact hxF'.1
      · exact (mem_inter.1 hy).2

lemma gramF_map (φ : α ↪ β) {F F' : Finset α} (hc : #F = #F') :
    gramF (F.map φ) (F'.map φ) = sgn φ F * sgn φ F' * gramF F F' := by
  have hcm : #(F.map φ \ F'.map φ) = #(F \ F') := by rw [map_sdiff_map, card_map]
  unfold gramF
  rw [hcm, card_map]
  rcases Nat.lt_trichotomy #(F \ F') 1 with h | h | h
  · have h0 : #(F \ F') = 0 := by omega
    have hFF : F = F' := by
      have hsub : F ⊆ F' := by rw [← sdiff_eq_empty_iff_subset, ← card_eq_zero]; exact h0
      exact eq_of_subset_of_card_le hsub hc.ge
    subst hFF
    rw [if_pos h0, if_pos h0, sgn_sq, one_mul]
  · rw [if_neg (by omega), if_pos h, if_neg (by omega), if_pos h]
    obtain ⟨x, x', hx, hx', hF, hF', hd, hd'⟩ := split_adj hc h
    have hD1 : F.map φ \ F'.map φ = {φ x} := by rw [map_sdiff_map, hd, map_singleton]
    have hD2 : F'.map φ \ F.map φ = {φ x'} := by rw [map_sdiff_map, hd', map_singleton]
    rw [hD1, hD2, hd, hd']
    simp only [sum_singleton]
    have s1 := sgn_insert φ hx
    have s2 := sgn_insert φ hx'
    rw [← hF] at s1
    rw [← hF'] at s2
    rw [s1, s2]
    have hs := sgn_sq φ (F ∩ F')
    have e1 : ((-1 : ℤ) ^ posF F x) * (-1) ^ posF F x = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    have e2 : ((-1 : ℤ) ^ posF F' x') * (-1) ^ posF F' x' = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    rw [pow_add, pow_add]
    set s := sgn φ (F ∩ F')
    set a := (-1 : ℤ) ^ posF F x
    set a' := (-1 : ℤ) ^ posF F' x'
    set b := (-1 : ℤ) ^ posF (F.map φ) (φ x)
    set b' := (-1 : ℤ) ^ posF (F'.map φ) (φ x')
    linear_combination (-(b * b')) * hs + (-(b * b' * s * s)) * e1 + (-(b * b' * s * s * a * a)) * e2
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), mul_zero]

end Order

/-! ### The Gram matrix of a family -/

section GramEntry

variable {V : Type*} [Fintype V] [LinearOrder V]

lemma gram_apply (𝓕 : Finset (Finset V)) (F F' : Finset V) :
    ((bdryMat 𝓕)ᵀ * bdryMat 𝓕) F F' =
      if F ∈ 𝓕 ∧ F' ∈ 𝓕 then ∑ G, bdry F G * bdry F' G else 0 := by
  simp only [Matrix.mul_apply, transpose_apply, bdryMat, of_apply]
  by_cases h : F ∈ 𝓕 ∧ F' ∈ 𝓕
  · rw [if_pos h]; exact sum_congr rfl fun G _ => by rw [if_pos h.1, if_pos h.2]
  · rw [if_neg h]
    refine sum_eq_zero fun G _ => ?_
    by_cases h1 : F ∈ 𝓕
    · have h2 : F' ∉ 𝓕 := fun h2 => h ⟨h1, h2⟩
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma cofacet_of_bdry_ne {F G : Finset V} (h : bdry F G ≠ 0) : IsCofacet G F := by
  by_contra hc; exact h (by rw [bdry, if_neg hc])

lemma sum_bdry_mul (F F' : Finset V) (hc : #F = #F') :
    ∑ G, bdry F G * bdry F' G = (gramF F F' : ℝ) := by
  unfold gramF
  rcases Nat.lt_trichotomy #(F \ F') 1 with h | h | h
  · have h0 : #(F \ F') = 0 := by omega
    have hFF : F = F' := by
      have hsub : F ⊆ F' := by rw [← sdiff_eq_empty_iff_subset, ← card_eq_zero]; exact h0
      exact eq_of_subset_of_card_le hsub hc.ge
    subst hFF
    rw [if_pos h0]
    have : ∀ G, bdry F G * bdry F G = ind G F := fun G => by
      rw [← sq]; exact bdry_isBoundaryLike F G
    simp only [this, sum_ind]; simp
  · rw [if_neg (by omega), if_pos h]
    obtain ⟨x, x', hx, hx', hF, hF', hd, hd'⟩ := split_adj hc h
    have hxF : x ∈ F := by rw [hF]; exact mem_insert_self _ _
    have hx'F' : x' ∈ F' := by rw [hF']; exact mem_insert_self _ _
    have hG0 : F.erase x = F ∩ F' := by
      conv_lhs => rw [hF]
      exact erase_insert hx
    have hG0' : F'.erase x' = F ∩ F' := by
      conv_lhs => rw [hF']
      exact erase_insert hx'
    rw [sum_eq_single (F ∩ F')]
    · have e1 : bdry F (F ∩ F') = (-1) ^ posF F x := by rw [← hG0, bdry_erase hxF]; rfl
      have e2 : bdry F' (F ∩ F') = (-1) ^ posF F' x' := by rw [← hG0', bdry_erase hx'F']; rfl
      rw [e1, e2, hd, hd', sum_singleton, sum_singleton]
      push_cast; ring
    · intro G _ hG
      by_contra hne
      have h1 := cofacet_of_bdry_ne (left_ne_zero_of_mul hne)
      have h2 := cofacet_of_bdry_ne (right_ne_zero_of_mul hne)
      have hsub : G ⊆ F ∩ F' := subset_inter h1.1 h2.1
      have hcard : #(F ∩ F') + 1 = #F := by rw [← hG0, card_erase_add_one hxF]
      exact hG (eq_of_subset_of_card_le hsub (by omega))
    · intro h'; exact absurd (mem_univ _) h'
  · rw [if_neg (by omega), if_neg (by omega)]
    push_cast
    refine sum_eq_zero fun G _ => ?_
    by_contra hne
    have h1 := cofacet_of_bdry_ne (left_ne_zero_of_mul hne)
    have h2 := cofacet_of_bdry_ne (right_ne_zero_of_mul hne)
    have hsub : G ⊆ F ∩ F' := subset_inter h1.1 h2.1
    have := card_le_card hsub
    have h3 := card_sdiff_add_card_inter F F'
    omega

end GramEntry

/-! ### Certificates give a quadratic-form bound -/

section Quad

lemma list_range_sum {M : Type*} [AddCommMonoid M] (f : ℕ) (g : ℕ → M) :
    ((List.range f).map g).sum = ∑ j ∈ range f, g j := by
  induction f with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

lemma sumR_cast (g : ℕ → ℤ) (n : ℕ) : ((sumR g n : ℤ) : ℝ) = ∑ j ∈ range n, (g j : ℝ) := by
  induction n with
  | zero => simp [sumR]
  | succ n ih => rw [sumR, Int.cast_add, ih, sum_range_succ]

lemma sumA_cast (Z : List (List ℕ)) (A : List (ℕ × List ℤ)) :
    ((sumA Z A : ℤ) : ℝ) =
      (A.map (fun p => (p.1 : ℝ) * ∑ i ∈ range Z.length, (vg p.2 i : ℝ) ^ 2)).sum := by
  induction A with
  | nil => simp [sumA]
  | cons p A ih =>
    rw [sumA, Int.cast_add, ih, List.map_cons, List.sum_cons, Int.cast_mul, sq2, sumR_cast]
    push_cast
    simp only [sq]

lemma qt_cons (p : ℕ × List ℤ) (A : List (ℕ × List ℤ)) (i j : ℕ) :
    qt (p :: A) i j = (p.1 : ℤ) * vg p.2 i * vg p.2 j + qt A i j := by
  simp [qt]

lemma qt_quad (A : List (ℕ × List ℤ)) (f : ℕ) (z : ℕ → ℝ) :
    ∑ i ∈ range f, ∑ j ∈ range f, z i * z j * (qt A i j : ℝ) =
      (A.map (fun p => (p.1 : ℝ) * (∑ i ∈ range f, (vg p.2 i : ℝ) * z i) ^ 2)).sum := by
  induction A with
  | nil => simp [qt]
  | cons p A ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [qt_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast, mul_add, sum_add_distrib]
    congr 1
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring

lemma qt_quad_nonneg (A : List (ℕ × List ℤ)) (f : ℕ) (z : ℕ → ℝ) :
    0 ≤ ∑ i ∈ range f, ∑ j ∈ range f, z i * z j * (qt A i j : ℝ) := by
  rw [qt_quad]
  exact List.sum_nonneg fun x hx => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
    exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

lemma dd_nonneg (f : ℕ) (R : ℕ → ℕ → ℤ)
    (h : ∀ i < f, offAbsR f R i ≤ 2 * R i i)
    (z : ℕ → ℝ) : 0 ≤ ∑ i ∈ range f, ∑ j ∈ range f, z i * z j * (R i j : ℝ) := by
  set S : ℕ → ℝ := fun i => ∑ j ∈ range f, (if i = j then 0 else (|(R i j : ℝ)| + |(R j i : ℝ)|))
  have hS : ∀ i ∈ range f, S i ≤ 2 * (R i i : ℝ) := by
    intro i hi
    have h' := h i (mem_range.1 hi)
    have hc := (Int.cast_le (R := ℝ)).2 h'
    unfold offAbsR at hc
    rw [sumR_cast, Int.cast_mul, Int.cast_ofNat] at hc
    have e : ∀ j, (((if Nat.beq i j then 0 else ((R i j).natAbs + (R j i).natAbs : ℕ)) : ℤ) : ℝ) =
        if i = j then 0 else (|(R i j : ℝ)| + |(R j i : ℝ)|) := by
      intro j
      by_cases hij : i = j
      · subst hij; simp [Nat.beq_refl]
      · have hb : Nat.beq i j = false := by
          rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; exact hij
        rw [hb, if_neg hij]
        simp only [Bool.false_eq_true, if_false]
        rw [Nat.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_natCast, Nat.cast_natAbs,
          Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
    have hsum : S i = ∑ j ∈ range f,
        (((if Nat.beq i j then 0 else ((R i j).natAbs + (R j i).natAbs : ℕ)) : ℤ) : ℝ) :=
      sum_congr rfl fun j _ => (e j).symm
    exact le_trans (le_of_eq hsum) hc
  have hpt : ∀ i j, (if i = j then z i ^ 2 * (R i i : ℝ) else 0) -
      (if i = j then 0 else |(R i j : ℝ)| * z i ^ 2 / 2) -
      (if i = j then 0 else |(R i j : ℝ)| * z j ^ 2 / 2) ≤ z i * z j * (R i j : ℝ) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp; ring_nf; rfl
    · simp only [if_neg hij]
      have h1 : -(|(R i j : ℝ)| * |z i * z j|) ≤ z i * z j * R i j := by
        have := neg_abs_le (z i * z j * (R i j : ℝ))
        rw [abs_mul, mul_comm] at this; linarith
      have h2 : |z i * z j| ≤ (z i ^ 2 + z j ^ 2) / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|z i| - |z j|), sq_abs (z i), sq_abs (z j)]
      nlinarith [abs_nonneg (R i j : ℝ), mul_le_mul_of_nonneg_left h2 (abs_nonneg (R i j : ℝ))]
  refine le_trans ?_ (sum_le_sum fun i _ => sum_le_sum fun j _ => hpt i j)
  simp only [sum_sub_distrib]
  rw [sum_comm (f := fun i j => if i = j then (0 : ℝ) else |(R i j : ℝ)| * z j ^ 2 / 2)]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_nonneg fun i hi => ?_
  rw [sum_ite_eq (range f) i, if_pos hi]
  have e : ∑ x ∈ range f, (if i = x then (0 : ℝ) else |(R i x : ℝ)| * z i ^ 2 / 2) +
      ∑ x ∈ range f, (if x = i then (0 : ℝ) else |(R x i : ℝ)| * z i ^ 2 / 2) = z i ^ 2 * S i / 2 := by
    rw [← sum_add_distrib, mul_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, if_neg (Ne.symm hij), if_neg hij]; ring
  have := hS i hi
  have hz := sq_nonneg (z i)
  nlinarith [mul_le_mul_of_nonneg_left this hz]

lemma cert_quad (Z : List (List ℕ)) (c : SCert) (hdd : ddOK Z c = true) (z : ℕ → ℝ) :
    (c.Q : ℝ) * ∑ i ∈ range Z.length, ∑ j ∈ range Z.length,
        z i * z j * (lgram (Z.getD i []) (Z.getD j []) : ℝ) ≤
      (c.A.map (fun p => (p.1 : ℝ) * (∑ i ∈ range Z.length, (vg p.2 i : ℝ) * z i) ^ 2)).sum +
        c.Y * ∑ i ∈ range Z.length, z i ^ 2 := by
  have hR : 0 ≤ ∑ i ∈ range Z.length, ∑ j ∈ range Z.length, z i * z j * (rent Z c i j : ℝ) := by
    refine dd_nonneg Z.length (rent Z c) (fun i hi => ?_) z
    have := List.all_eq_true.1 hdd i (List.mem_range.2 hi)
    have h2 := of_decide_eq_true this
    exact h2
  have hB := qt_quad_nonneg c.B Z.length z
  have hA := qt_quad c.A Z.length z
  have hY : ∑ i ∈ range Z.length, ∑ j ∈ range Z.length, z i * z j * ((if Nat.beq i j then (c.Y : ℤ) else 0 : ℤ) : ℝ)
      = c.Y * ∑ i ∈ range Z.length, z i ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_eq_single i]
    · simp [Nat.beq_eq]; ring
    · intro j _ hji
      have : Nat.beq i j = false := by rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; exact Ne.symm hji
      simp [this]
    · intro h; exact absurd hi h
  have key : ∀ i j, z i * z j * ((c.Q : ℝ) * (lgram (Z.getD i []) (Z.getD j []) : ℝ)) =
      z i * z j * (qt c.A i j : ℝ) - z i * z j * (qt c.B i j : ℝ) +
      z i * z j * ((if Nat.beq i j then (c.Y : ℤ) else 0 : ℤ) : ℝ) - z i * z j * (rent Z c i j : ℝ) := by
    intro i j
    unfold rent; push_cast; ring
  have : (c.Q : ℝ) * ∑ i ∈ range Z.length, ∑ j ∈ range Z.length, z i * z j * (lgram (Z.getD i []) (Z.getD j []) : ℝ)
      = (∑ i ∈ range Z.length, ∑ j ∈ range Z.length, z i * z j * (qt c.A i j : ℝ)) -
        (∑ i ∈ range Z.length, ∑ j ∈ range Z.length, z i * z j * (qt c.B i j : ℝ)) +
        (∑ i ∈ range Z.length, ∑ j ∈ range Z.length, z i * z j * ((if Nat.beq i j then (c.Y : ℤ) else 0 : ℤ) : ℝ)) -
        (∑ i ∈ range Z.length, ∑ j ∈ range Z.length, z i * z j * (rent Z c i j : ℝ)) := by
    rw [mul_sum]
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← key i j]; ring
  rw [this, hY, hA]
  linarith

end Quad

/-! ### The spectral bound -/

section Main

variable {V : Type*} [Fintype V] [LinearOrder V]

lemma sum_finset_list_sum {ι γ : Type*} (s : Finset ι) (A : List γ) (g : ι → γ → ℝ) :
    ∑ i ∈ s, (A.map (g i)).sum = (A.map (fun p => ∑ i ∈ s, g i p)).sum := by
  induction A with
  | nil => simp
  | cons p A ih => simp [sum_add_distrib, ih]

lemma getD_mem {Z : List (List ℕ)} {i : ℕ} (hi : i < Z.length) : Z.getD i [] ∈ Z := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _

theorem spectral_bound (X : Finset (Finset V)) (k : ℕ) (hX : ∀ F ∈ X, #F = k) (φ : V ↪ ℕ)
    (Z : List (List ℕ)) (hZ : validFam k Z = true) (hφ : famImg φ X = famS Z) (t : ℕ)
    (ht : t ≤ Fintype.card (Finset V)) (bound : ℤ) (c : SCert) (hc : certOK t bound Z c = true) :
    ∑ i : Fin t, (laplacian_isHermitian X).eigenvalues₀ (Fin.castLE ht i) ≤ bound := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at hc
  obtain ⟨⟨hQ, htr⟩, hdd⟩ := hc
  set f := Z.length with hf
  have hfac := validFam_facets hZ
  have hnd := validFam_nodup hZ
  -- the facets of `X` in the order of `Z`
  set E : ℕ → Finset V := fun i => univ.filter (fun v => φ v ∈ (Z.getD i []).toFinset) with hE
  have hE1 : ∀ i < f, E i ∈ X ∧ (E i).map φ = (Z.getD i []).toFinset := by
    intro i hi
    have hmem : (Z.getD i []).toFinset ∈ famS Z := by
      unfold famS; exact List.mem_toFinset.2 (List.mem_map_of_mem (getD_mem hi))
    rw [← hφ] at hmem
    unfold famImg at hmem
    obtain ⟨F, hF, hFm⟩ := mem_image.1 hmem
    have : E i = F := by
      ext v; simp only [hE, mem_filter, mem_univ, true_and, ← hFm, mem_map' φ]
    rw [this]; exact ⟨hF, hFm⟩
  have hEinj : ∀ i < f, ∀ j < f, E i = E j → i = j := by
    intro i hi j hj h
    have h2 : (Z.getD i []).toFinset = (Z.getD j []).toFinset := by
      rw [← (hE1 i hi).2, ← (hE1 j hj).2, h]
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h2
    have := (List.Nodup.getElem_inj_iff hnd (i := i) (j := j) (hi := by simpa using hi)
      (hj := by simpa using hj)).1 (by simpa using h2)
    exact this
  have hEsurj : ∀ F ∈ X, ∃ i < f, E i = F := by
    intro F hF
    have : F.map φ ∈ famS Z := by rw [← hφ]; exact mem_image_of_mem _ hF
    unfold famS at this
    obtain ⟨L, hL, hLF⟩ := List.mem_map.1 (List.mem_toFinset.1 this)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hL
    refine ⟨i, hi, ?_⟩
    have h1 := (hE1 i hi).2
    rw [List.getD_eq_getElem _ _ hi, hLF] at h1
    exact Finset.map_injective φ h1
  have reidx : ∀ g : Finset V → ℝ, ∑ F ∈ X, g F = ∑ i ∈ range f, g (E i) := by
    intro g
    symm
    refine sum_nbij E (fun i hi => (hE1 i (mem_range.1 hi)).1)
      (fun i hi j hj h => hEinj i (mem_range.1 hi) j (mem_range.1 hj) h)
      (fun F hF => ?_) (fun i _ => rfl)
    obtain ⟨i, hi, rfl⟩ := hEsurj F hF
    exact ⟨i, mem_range.2 hi, rfl⟩
  set s : ℕ → ℝ := fun i => (sgn φ (E i) : ℝ) with hs
  have hs2 : ∀ i, s i * s i = 1 := fun i => by
    simp only [hs]; exact_mod_cast sgn_sq φ (E i)
  -- Gram entries
  set G := (bdryMat X)ᵀ * bdryMat X with hG
  have hGE : ∀ i < f, ∀ j < f, G (E i) (E j) = s i * s j * (lgram (Z.getD i []) (Z.getD j []) : ℝ) := by
    intro i hi j hj
    obtain ⟨hiX, hiφ⟩ := hE1 i hi
    obtain ⟨hjX, hjφ⟩ := hE1 j hj
    have hck : #(E i) = #(E j) := (hX _ hiX).trans (hX _ hjX).symm
    rw [hG, gram_apply, if_pos ⟨hiX, hjX⟩, sum_bdry_mul _ _ hck]
    have hm := gramF_map φ hck
    rw [hiφ, hjφ, ← lgram_eq (hfac _ (getD_mem hi)).2.1 (hfac _ (getD_mem hj)).2.1] at hm
    have hz : gramF (E i) (E j) = sgn φ (E i) * sgn φ (E j) * lgram (Z.getD i []) (Z.getD j []) := by
      rw [hm]
      have ha := sgn_sq φ (E i)
      have hb := sgn_sq φ (E j)
      linear_combination (-(gramF (E i) (E j))) * ha +
        (-(gramF (E i) (E j)) * sgn φ (E i) * sgn φ (E i)) * hb
    rw [hz]; push_cast; rfl
  -- the quadratic form of `G`
  have hqf : ∀ x : Finset V → ℝ, (c.Q : ℝ) * qf G x ≤
      (c.A.map (fun p => (p.1 : ℝ) *
        (∑ i ∈ range f, (vg p.2 i : ℝ) * (s i * x (E i))) ^ 2)).sum +
        c.Y * ∑ i ∈ range f, (s i * x (E i)) ^ 2 := by
    intro x
    have hz : qf G x = ∑ i ∈ range f, ∑ j ∈ range f, (s i * x (E i)) * (s j * x (E j)) *
        (lgram (Z.getD i []) (Z.getD j []) : ℝ) := by
      rw [qf_eq_sum]
      have hout : ∀ F F', x F * G F F' * x F' =
          if F ∈ X ∧ F' ∈ X then x F * G F F' * x F' else 0 := by
        intro F F'
        split_ifs with h
        · rfl
        · rw [hG, gram_apply, if_neg h]; ring
      rw [sum_congr rfl fun F _ => sum_congr rfl fun F' _ => hout F F']
      rw [← sum_subset (subset_univ X) (fun F _ hF => sum_eq_zero fun F' _ => by
        rw [if_neg (fun h => hF h.1)])]
      rw [sum_congr rfl fun F hF => (sum_subset (subset_univ X) (fun F' _ hF' => by
        rw [if_neg (fun h => hF' h.2)])).symm]
      rw [sum_congr rfl fun F hF => sum_congr rfl fun F' hF' => if_pos ⟨hF, hF'⟩]
      rw [reidx]
      refine sum_congr rfl fun i hi => ?_
      rw [reidx]
      refine sum_congr rfl fun j hj => ?_
      rw [hGE i (mem_range.1 hi) j (mem_range.1 hj)]
      ring
    rw [hz]
    exact cert_quad Z c hdd (fun i => s i * x (E i))
  -- trace of `P G`
  rw [topSum_laplacian_eq_gram X t ht]
  refine sum_eigenvalues₀_le _ t ht _ fun P hPs hPi hPt => ?_
  have htrace : (P * G).trace = ∑ col, qf G (fun a => P a col) := by
    rw [← trace_conj]
    have hPGP : Pᵀ * G * P = P * (G * P) := by rw [hPs, Matrix.mul_assoc]
    rw [hPGP, Matrix.trace_mul_comm P (G * P), Matrix.mul_assoc, hPi]
    exact Matrix.trace_mul_comm P G
  -- column sums
  set u' : List ℤ → Finset V → ℝ := fun u F => ∑ i ∈ range f, if E i = F then (vg u i : ℝ) * s i else 0
  have hcolA : ∀ u : List ℤ, ∑ col, (∑ i ∈ range f, (vg u i : ℝ) * (s i * P (E i) col)) ^ 2 ≤
      ∑ i ∈ range f, (vg u i : ℝ) ^ 2 := by
    intro u
    have e1 : ∀ col, ∑ i ∈ range f, (vg u i : ℝ) * (s i * P (E i) col) = (P *ᵥ u' u) col := by
      intro col
      simp only [mulVec, dotProduct, u', mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single (E i)]
      · rw [if_pos rfl, ← transpose_apply P, hPs]; ring
      · intro F _ hF; rw [if_neg (Ne.symm hF)]; ring
      · intro h; exact absurd (mem_univ _) h
    simp only [e1]
    rw [← qf_proj hPs hPi]
    refine le_trans (qf_proj_le hPs hPi _) (le_of_eq ?_)
    simp only [u', sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    rw [sum_eq_single i]
    · rw [sum_eq_single (E i)]
      · rw [if_pos rfl]
        linear_combination ((vg u i : ℝ) * vg u i) * hs2 i
      · intro F _ hF; rw [if_neg (Ne.symm hF)]; ring
      · intro h; exact absurd (mem_univ _) h
    · intro j hj hji
      refine sum_eq_zero fun F _ => ?_
      split_ifs with h1 h2
      · exfalso; apply hji; apply hEinj j (mem_range.1 hj) i (mem_range.1 hi); rw [h1, h2]
      all_goals ring
    · intro h; exact absurd hi h
  have hdiag : ∀ F, 0 ≤ P F F := by
    intro F
    have : P F F = ∑ col, P F col ^ 2 := by
      conv_lhs => rw [← hPi]
      simp only [Matrix.mul_apply, sq]
      refine sum_congr rfl fun col _ => ?_
      rw [← transpose_apply P col F, hPs]
    rw [this]; exact sum_nonneg fun _ _ => sq_nonneg _
  have hcolY : ∑ col, ∑ i ∈ range f, (s i * P (E i) col) ^ 2 ≤ t := by
    rw [sum_comm]
    have : ∀ i, ∑ col, (s i * P (E i) col) ^ 2 = P (E i) (E i) := by
      intro i
      have h1 : P (E i) (E i) = ∑ col, P (E i) col ^ 2 := by
        conv_lhs => rw [← hPi]
        simp only [Matrix.mul_apply, sq]
        refine sum_congr rfl fun col _ => ?_
        rw [← transpose_apply P col (E i), hPs]
      rw [h1]
      refine sum_congr rfl fun col _ => ?_
      rw [mul_pow, sq (s i), hs2 i, one_mul]
    simp only [this]
    rw [← reidx (fun F => P F F), ← hPt]
    exact sum_le_univ_sum_of_nonneg hdiag
  have hQpos : (0 : ℝ) < c.Q := by exact_mod_cast hQ
  have hmain : (c.Q : ℝ) * (P * G).trace ≤ (c.Q : ℝ) * bound := by
    rw [htrace, mul_sum]
    refine le_trans (sum_le_sum fun col _ => hqf _) ?_
    rw [sum_add_distrib, sum_finset_list_sum, ← mul_sum]
    have hA : (c.A.map (fun p => ∑ col, (p.1 : ℝ) * (∑ i ∈ range f, (vg p.2 i : ℝ) *
        (s i * P (E i) col)) ^ 2)).sum ≤
        (c.A.map (fun p => (p.1 : ℝ) * ∑ i ∈ range f, (vg p.2 i : ℝ) ^ 2)).sum := by
      refine List.sum_le_sum fun p _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hcolA p.2) (Nat.cast_nonneg _)
    have hYt : (c.Y : ℝ) * ∑ col, ∑ i ∈ range f, (s i * P (E i) col) ^ 2 ≤ c.Y * t :=
      mul_le_mul_of_nonneg_left hcolY (Nat.cast_nonneg _)
    have htr' : ((c.A.map (fun p => (p.1 : ℝ) * ∑ i ∈ range f, (vg p.2 i : ℝ) ^ 2)).sum +
        (t : ℝ) * c.Y) ≤ (c.Q : ℝ) * bound := by
      have := (Int.cast_le (R := ℝ)).2 htr
      rw [Int.cast_add, sumA_cast, Int.cast_mul, Int.cast_mul] at this
      push_cast at this
      exact this
    linarith
  exact le_of_mul_le_mul_left hmain hQpos

/-- **Generic case theorem.** Level data passing `complete`'s hypotheses and certificates for the
classes of level `f` with `e2 ≥ emin2` give `λ₁ + ⋯ + λ_t ≤ bound f` for every ridge-connected
family of `k`-sets with `f` facets and `E2s ≥ emin2`. -/
theorem case_bound (k t fmax : ℕ) (T : ℕ → BT) (thr2 : ℕ → ℕ)
    (h1 : (T 1).toL = [[List.range k]])
    (hval : ∀ f, 1 ≤ f → f ≤ fmax → validT k (T f) = true)
    (hlev : ∀ f, 2 ≤ f → f ≤ fmax → LevelOK (thr2 f) (T (f - 1)) (T f))
    (hthr : ∀ f, 2 ≤ f → f ≤ fmax → thr2 (f - 1) = 0 ∨ thr2 (f - 1) + 2 * (f - 1) ≤ thr2 f)
    (f emin2 : ℕ) (hf1 : 1 ≤ f) (hf : f ≤ fmax) (hthrf : thr2 f ≤ emin2) (bound : ℕ → ℤ)
    (hcerts : CertsOK t emin2 bound (T f))
    (X : Finset (Finset V)) (hX : RC k X) (hcard : #X = f) (hE : emin2 ≤ E2s X)
    (ht : t ≤ Fintype.card (Finset V)) :
    ∑ i : Fin t, (laplacian_isHermitian X).eigenvalues₀ (Fin.castLE ht i) ≤ bound f := by
  set ψ : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  have hX' := hX.famImg ψ
  have hc' : #(famImg ψ X) = f := by rw [famImg_card, hcard]
  obtain ⟨σ, Z, hZ, hσZ⟩ := complete k fmax T thr2 h1 hval hlev hthr _ hX' (by omega)
    (by rw [hc', E2s_famImg]; omega)
  rw [hc'] at hZ
  rw [famImg_trans] at hσZ
  have hvalZ : validFam k Z = true := List.all_eq_true.1 (hval f hf1 hf) Z hZ
  have he2 : emin2 ≤ e2L Z := by rw [e2L_eq hvalZ, ← hσZ, E2s_famImg]; exact hE
  obtain ⟨c, hc⟩ := hcerts Z hZ he2
  have hlen : Z.length = f := by rw [← card_famS hvalZ, ← hσZ, famImg_card, hcard]
  rw [hlen] at hc
  exact spectral_bound X k hX.card_mem _ Z hvalZ hσZ t ht (bound f) c hc

/-- `t ≤ 2^k` suffices for the size condition when the family has a `k`-set. -/
lemma t_le_card {k t : ℕ} (X : Finset (Finset V)) (hX : RC k X) (htk : t ≤ 2 ^ k) :
    t ≤ Fintype.card (Finset V) := by
  obtain ⟨F, hF⟩ := hX.nonempty
  have := card_le_univ F
  rw [hX.card_mem F hF] at this
  rw [Fintype.card_finset]
  exact htk.trans (Nat.pow_le_pow_right (by norm_num) this)

end Main

end Simplicial.Cert
