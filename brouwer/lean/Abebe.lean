import Main

/-!
# Abebe's conjecture for simplicial Laplacians

Formalization of `brower/directions/06_conjecture_B_general.md` §3A
(paper: `paper_simplicial/simplicial_brouwer.tex`, §2).

Setting: `V` is a finite linearly ordered vertex set, `𝓕 : Finset (Finset V)` is a family of
`k`-sets (the facets of a pure `(k-1)`-dimensional complex) and `f = #𝓕`.

* `bdry F G` is the signed boundary coefficient: for `x ∈ F`,
  `bdry F (F.erase x) = (-1) ^ #{y ∈ F | y < x}` (`bdry_erase`), and `bdry F G = 0` unless
  `G = F.erase x` for some `x ∈ F`.
* `laplacian 𝓕 = ∑_{F ∈ 𝓕} b_F b_Fᵀ` (`laplacian_eq_sum`), a real symmetric matrix indexed by
  all of `Finset V` (unused coordinates only add zero eigenvalues).
* `degree_split_bound` (Theorem 3A.1): for `t ≤ #(Finset V)`,
  `λ₁ + ⋯ + λ_t ≤ f + t(t-1)/2 + √(k(k-1) t f)`.
* `uniform_bound` (Corollary 3A.2): for `k ≥ 3`,
  `λ₁ + ⋯ + λ_t - (k-1) f ≤ t(t-1)/2 + k(k-1)t/(4(k-2))`.
* `lambda_one_le` : `λ₁ ≤ f + k - 1` (the `t = 1` input).
* `abebe` (Theorem 3A.3, Abebe's conjecture): for `k ≥ 3` and `1 ≤ t ≤ #(Finset V)`,
  `λ₁ + ⋯ + λ_t ≤ (k-1) f + C(t+k-1, k)`.

Here `λ₁ ≥ λ₂ ≥ ⋯` are Mathlib's antitone `eigenvalues₀`. The main inequalities are proved for
every `b` whose entries are `±1` on the codimension-one faces of `F` and `0` elsewhere
(`IsBoundaryLike`); the signs play no role.
-/

open Finset Matrix

namespace Simplicial

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G` is a codimension-one face of `F`, i.e. `G = F.erase x` for some `x ∈ F`. -/
abbrev IsCofacet (G F : Finset V) : Prop := G ⊆ F ∧ G.card + 1 = F.card

/-- The `0/1` indicator of `IsCofacet G F`. -/
noncomputable def ind (G F : Finset V) : ℝ := if IsCofacet G F then 1 else 0

/-- Entries are `±1` on the codimension-one faces of `F` and `0` elsewhere. -/
def IsBoundaryLike (b : Finset V → Finset V → ℝ) : Prop :=
  ∀ F G, b F G ^ 2 = ind G F

/-- The Laplacian `∑_{F ∈ 𝓕} b_F b_Fᵀ`. -/
def lap (b : Finset V → Finset V → ℝ) (𝓕 : Finset (Finset V)) :
    Matrix (Finset V) (Finset V) ℝ :=
  Matrix.of fun G G' => ∑ F ∈ 𝓕, b F G * b F G'

variable {b : Finset V → Finset V → ℝ} {𝓕 : Finset (Finset V)}

lemma lap_apply (G G' : Finset V) : lap b 𝓕 G G' = ∑ F ∈ 𝓕, b F G * b F G' := rfl

lemma lap_eq_sum : lap b 𝓕 = ∑ F ∈ 𝓕, vecMulVec (b F) (b F) := by
  ext G G'
  simp [lap, Matrix.sum_apply, vecMulVec_apply]

lemma lap_isHermitian : (lap b 𝓕).IsHermitian :=
  Matrix.IsHermitian.ext fun G G' => by simp [lap_apply, mul_comm]

lemma ind_mul_self (G F : Finset V) : ind G F * ind G F = ind G F := by
  unfold ind; split_ifs <;> norm_num

lemma ind_nonneg (G F : Finset V) : 0 ≤ ind G F := by
  unfold ind; split_ifs <;> norm_num

lemma b_mul_self (hb : IsBoundaryLike b) (F G : Finset V) : b F G * b F G = ind G F := by
  rw [← sq, hb]

lemma b_eq_zero (hb : IsBoundaryLike b) {F G : Finset V} (h : ¬ IsCofacet G F) : b F G = 0 := by
  have := hb F G
  rw [ind, if_neg h] at this
  exact (pow_eq_zero_iff two_ne_zero).1 this

lemma cofacet_of_b_ne_zero (hb : IsBoundaryLike b) {F G : Finset V} (h : b F G ≠ 0) :
    IsCofacet G F := by
  by_contra hc; exact h (b_eq_zero hb hc)

lemma abs_b_le_one (hb : IsBoundaryLike b) (F G : Finset V) : |b F G| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, hb]
  unfold ind; split_ifs <;> norm_num

/-- Two distinct codimension-one faces of `F` span `F`. -/
lemma cofacet_union {G G' F : Finset V} (hG : IsCofacet G F) (hG' : IsCofacet G' F)
    (hne : G ≠ G') : F = G ∪ G' := by
  have h1 : G ∪ G' ⊆ F := union_subset hG.1 hG'.1
  have h2 : G ⊂ G ∪ G' := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left, fun h => hne ?_⟩
    have hsub : G' ⊆ G := h ▸ subset_union_right
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  have h3 := card_lt_card h2
  exact (eq_of_subset_of_card_le h1 (by omega)).symm

/-- `F` has exactly `#F` codimension-one faces. -/
lemma sum_ind (F : Finset V) : ∑ G, ind G F = #F := by
  simp only [ind]
  rw [sum_boole]
  congr 1
  rcases Nat.eq_zero_or_pos #F with h0 | hpos
  · have : univ.filter (fun G => IsCofacet G F) = ∅ :=
      filter_eq_empty_iff.2 fun G _ hG => by have := hG.2; omega
    rw [this, h0, card_empty]
  · have : univ.filter (fun G => IsCofacet G F) = F.powersetCard (#F - 1) := by
      ext G; simp only [mem_filter, mem_univ, true_and, mem_powersetCard]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [this, card_powersetCard, Nat.choose_symm hpos, Nat.choose_one_right]

/-- If at most one term of a sum is nonzero, the sum is that term (or zero). -/
lemma atMostOne_cases {α : Type*} {s : Finset α} {x : α → ℝ}
    (h : ∀ a ∈ s, ∀ a' ∈ s, x a ≠ 0 → x a' ≠ 0 → a = a') :
    (∀ a ∈ s, x a = 0) ∨ ∃ a ∈ s, ∀ a' ∈ s, a' ≠ a → x a' = 0 := by
  by_cases hx : ∃ a ∈ s, x a ≠ 0
  · obtain ⟨a, ha, hxa⟩ := hx
    exact Or.inr ⟨a, ha, fun a' ha' hne => by
      by_contra h'; exact hne (h a' ha' a ha h' hxa)⟩
  · push_neg at hx; exact Or.inl hx

lemma sq_sum_of_atMostOne {α : Type*} {s : Finset α} {x : α → ℝ}
    (h : ∀ a ∈ s, ∀ a' ∈ s, x a ≠ 0 → x a' ≠ 0 → a = a') :
    (∑ a ∈ s, x a) ^ 2 = ∑ a ∈ s, x a ^ 2 := by
  rcases atMostOne_cases h with h0 | ⟨a, ha, h1⟩
  · rw [sum_eq_zero h0, sum_eq_zero (fun a ha => by rw [h0 a ha]; ring)]; ring
  · rw [sum_eq_single_of_mem a ha h1,
      sum_eq_single_of_mem a ha (fun a' ha' hne => by rw [h1 a' ha' hne]; ring)]

lemma abs_sum_le_of_atMostOne {α : Type*} {s : Finset α} {x : α → ℝ}
    (h : ∀ a ∈ s, ∀ a' ∈ s, x a ≠ 0 → x a' ≠ 0 → a = a') (hx : ∀ a ∈ s, |x a| ≤ 1) :
    |∑ a ∈ s, x a| ≤ 1 := by
  rcases atMostOne_cases h with h0 | ⟨a, ha, h1⟩
  · rw [sum_eq_zero h0]; simp
  · rw [sum_eq_single_of_mem a ha h1]; exact hx a ha

/-! ### Off-diagonal part -/

/-- An off-diagonal entry has at most one nonzero term, at `F = G ∪ G'`. -/
lemma lap_offdiag_sq (hb : IsBoundaryLike b) {G G' : Finset V} (hne : G ≠ G') :
    (lap b 𝓕 G G') ^ 2 = ∑ F ∈ 𝓕, ind G F * ind G' F := by
  rw [lap_apply, sq_sum_of_atMostOne]
  · exact sum_congr rfl fun F _ => by rw [mul_pow, hb, hb]
  · intro F _ F' _ h1 h2
    rw [cofacet_union (cofacet_of_b_ne_zero hb (left_ne_zero_of_mul h1))
        (cofacet_of_b_ne_zero hb (right_ne_zero_of_mul h1)) hne,
      cofacet_union (cofacet_of_b_ne_zero hb (left_ne_zero_of_mul h2))
        (cofacet_of_b_ne_zero hb (right_ne_zero_of_mul h2)) hne]

/-- `∑_{G ≠ G'} L_{GG'}² = k(k-1) f`. -/
lemma sum_offdiag_sq (hb : IsBoundaryLike b) {k : ℕ} (h𝓕 : ∀ F ∈ 𝓕, #F = k) :
    ∑ G, ∑ G', (if G = G' then 0 else lap b 𝓕 G G') ^ 2 = (k : ℝ) * (k - 1) * #𝓕 := by
  have hterm : ∀ G G' : Finset V, (if G = G' then 0 else lap b 𝓕 G G') ^ 2 =
      ∑ F ∈ 𝓕, (ind G F * ind G' F - if G = G' then ind G F * ind G' F else 0) := by
    intro G G'
    by_cases h : G = G'
    · simp [h]
    · simp only [h, if_false, sub_zero]; exact lap_offdiag_sq hb h
  simp_rw [hterm]
  rw [(sum_congr rfl fun G _ => sum_comm).trans sum_comm]
  have hF : ∀ F ∈ 𝓕, ∑ G, ∑ G', (ind G F * ind G' F - if G = G' then ind G F * ind G' F else 0)
      = (k : ℝ) * (k - 1) := by
    intro F hF
    simp only [sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, if_true, ind_mul_self, sum_ind,
      h𝓕 F hF, ← sum_mul]
    ring
  rw [sum_congr rfl hF, sum_const, nsmul_eq_mul]
  ring

/-- Frobenius Cauchy–Schwarz: `∑_{G,G'} P_{GG'} B_{G'G} ≤ ‖P‖_F ‖B‖_F`. -/
lemma sum_mul_le_sqrt {ι : Type*} [Fintype ι] (P B : Matrix ι ι ℝ) :
    ∑ G, ∑ G', P G G' * B G' G ≤
      √((∑ G, ∑ G', P G G' ^ 2) * ∑ G, ∑ G', B G G' ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ι)) (fun p => P p.1 p.2)
    (fun p => B p.2 p.1)
  rw [← Fintype.sum_prod_type' (fun G G' => P G G' * B G' G),
    ← Fintype.sum_prod_type' (fun G G' => P G G' ^ 2)]
  have hB : ∑ G, ∑ G', B G G' ^ 2 = ∑ p : ι × ι, B p.2 p.1 ^ 2 := by
    rw [Fintype.sum_prod_type' (fun G G' => B G' G ^ 2)]; exact sum_comm
  rw [hB]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)

/-! ### Diagonal part -/

/-- Exchange lemma: a `[0,1]`-weighting of total mass `t` is dominated by the best `t`-subset. -/
lemma exchange {ι : Type*} [Fintype ι] [DecidableEq ι] (w d : ι → ℝ) (t : ℕ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (hsum : ∑ i, w i = t) :
    ∃ T : Finset ι, #T = t ∧ ∑ i, w i * d i ≤ ∑ i ∈ T, d i := by
  have ht : t ≤ Fintype.card ι := by
    have : (t : ℝ) ≤ Fintype.card ι := by
      rw [← hsum]
      calc ∑ i, w i ≤ ∑ _i : ι, (1 : ℝ) := sum_le_sum fun i _ => hw1 i
        _ = Fintype.card ι := by simp
    exact_mod_cast this
  obtain ⟨T, hT, hmax⟩ := exists_max_image (powersetCard t univ) (fun T => ∑ i ∈ T, d i)
    (powersetCard_nonempty.2 (by simpa using ht))
  rw [mem_powersetCard] at hT
  refine ⟨T, hT.2, ?_⟩
  have hswap : ∀ i ∉ T, ∀ j ∈ T, d i ≤ d j := by
    intro i hi j hj
    have hi' : i ∉ T.erase j := fun h => hi (mem_of_mem_erase h)
    have hpos : 0 < #T := card_pos.2 ⟨j, hj⟩
    have hmem : insert i (T.erase j) ∈ powersetCard t univ := by
      rw [mem_powersetCard]
      refine ⟨subset_univ _, ?_⟩
      rw [card_insert_of_notMem hi', card_erase_of_mem hj]
      omega
    have := hmax _ hmem
    rw [sum_insert hi', ← add_sum_erase T d hj] at this
    linarith
  by_cases hTne : T.Nonempty
  · set c := T.inf' hTne d
    have hc1 : ∀ j ∈ T, c ≤ d j := fun j hj => inf'_le _ hj
    have hc2 : ∀ i ∉ T, d i ≤ c := fun i hi => le_inf' _ _ fun j hj => hswap i hi j hj
    have hpt : ∀ i, w i * d i ≤
        (if i ∈ T then d i else 0) + c * (w i - if i ∈ T then 1 else 0) := by
      intro i
      by_cases hi : i ∈ T
      · rw [if_pos hi, if_pos hi]
        nlinarith [mul_nonneg (sub_nonneg.2 (hw1 i)) (sub_nonneg.2 (hc1 i hi))]
      · rw [if_neg hi, if_neg hi]
        nlinarith [mul_nonneg (hw0 i) (sub_nonneg.2 (hc2 i hi))]
    have := sum_le_sum fun i (_ : i ∈ univ) => hpt i
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_ite_mem, univ_inter, sum_ite_mem,
      univ_inter, hsum, sum_const, nsmul_eq_mul, mul_one, hT.2] at this
    linarith
  · have hT0 : T = ∅ := not_nonempty_iff_eq_empty.1 hTne
    have ht0 : t = 0 := by rw [← hT.2, hT0, card_empty]
    have hw : ∀ i, w i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg (fun i _ => hw0 i)).1 (by rw [hsum, ht0]; simp) i (mem_univ i)
    simp [hw, hT0]

/-- Counting bound: for every set `T` of `t` faces, `∑_{G ∈ T} d_G ≤ f + t(t-1)/2`. -/
lemma sum_degree_le (T : Finset (Finset V)) :
    ∑ G ∈ T, ∑ F ∈ 𝓕, ind G F ≤ #𝓕 + (#T : ℝ) * (#T - 1) / 2 := by
  set j : Finset V → ℕ := fun F => #(T.filter (IsCofacet · F)) with hj
  have hswap : ∑ G ∈ T, ∑ F ∈ 𝓕, ind G F = ∑ F ∈ 𝓕, (j F : ℝ) := by
    rw [sum_comm]
    refine sum_congr rfl fun F _ => ?_
    simp only [ind, hj]; rw [sum_boole]
  have key : ∑ F ∈ 𝓕, #((T.filter (IsCofacet · F)).offDiag) ≤ #T.offDiag := by
    calc ∑ F ∈ 𝓕, #((T.filter (IsCofacet · F)).offDiag)
        = ∑ F ∈ 𝓕, ∑ q ∈ T.offDiag, if IsCofacet q.1 F ∧ IsCofacet q.2 F then 1 else 0 := by
          refine sum_congr rfl fun F _ => ?_
          rw [← card_filter]; congr 1; ext q; simp only [mem_offDiag, mem_filter]; tauto
      _ = ∑ q ∈ T.offDiag, ∑ F ∈ 𝓕, if IsCofacet q.1 F ∧ IsCofacet q.2 F then 1 else 0 :=
          sum_comm
      _ ≤ ∑ q ∈ T.offDiag, 1 := by
          refine sum_le_sum fun q hq => ?_
          rw [← card_filter]
          refine card_le_one.2 fun F hF F' hF' => ?_
          simp only [mem_filter] at hF hF'
          have hne := (mem_offDiag.1 hq).2.2
          rw [cofacet_union hF.2.1 hF.2.2 hne, cofacet_union hF'.2.1 hF'.2.2 hne]
      _ = #T.offDiag := by rw [card_eq_sum_ones]
  have keyR : ∑ F ∈ 𝓕, ((j F : ℝ) * j F - j F) ≤ (#T : ℝ) * #T - #T := by
    have h1 : ∀ F, ((j F : ℝ) * j F - j F) = (#((T.filter (IsCofacet · F)).offDiag) : ℝ) := by
      intro F
      rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    have h2 : ((#T : ℝ) * #T - #T) = (#T.offDiag : ℝ) := by
      rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    simp only [h1, h2]
    exact_mod_cast key
  have hpt : ∀ F, (j F : ℝ) ≤ 1 + ((j F : ℝ) * j F - j F) / 2 := by
    intro F
    rcases Nat.lt_or_ge (j F) 2 with h | h
    · interval_cases (j F) <;> norm_num
    · have : (2 : ℝ) ≤ j F := by exact_mod_cast h
      nlinarith
  rw [hswap]
  calc ∑ F ∈ 𝓕, (j F : ℝ) ≤ ∑ F ∈ 𝓕, (1 + ((j F : ℝ) * j F - j F) / 2) :=
        sum_le_sum fun F _ => hpt F
    _ = #𝓕 + (∑ F ∈ 𝓕, ((j F : ℝ) * j F - j F)) / 2 := by
        rw [sum_add_distrib, ← sum_div]; simp
    _ ≤ #𝓕 + (#T : ℝ) * (#T - 1) / 2 := by nlinarith [keyR]

/-! ### The trace inequality -/

/-- **Core of Theorem 3A.1**: for every symmetric idempotent `P` with `tr P = t`,
`tr (P L) ≤ f + t(t-1)/2 + √(k(k-1) t f)`. -/
theorem trace_mul_lap_le (hb : IsBoundaryLike b) {k : ℕ} (h𝓕 : ∀ F ∈ 𝓕, #F = k)
    {P : Matrix (Finset V) (Finset V) ℝ} (hPs : Pᵀ = P) (hPi : P * P = P) {t : ℕ}
    (hPt : P.trace = t) :
    (P * lap b 𝓕).trace ≤ #𝓕 + (t : ℝ) * (t - 1) / 2 + √((k : ℝ) * (k - 1) * t * #𝓕) := by
  set L := lap b 𝓕 with hL
  set B : Matrix (Finset V) (Finset V) ℝ := Matrix.of fun G G' => if G = G' then 0 else L G G'
    with hB
  have hsym : ∀ i j, P j i = P i j := fun i j => by rw [← transpose_apply P i j, hPs]
  -- split `tr (P L)` into diagonal and off-diagonal parts
  have hsplit : (P * L).trace = ∑ G, P G G * L G G + ∑ G, ∑ G', P G G' * B G' G := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun G _ => ?_
    have : ∀ G', P G G' * L G' G = (if G = G' then P G G' * L G' G else 0) + P G G' * B G' G := by
      intro G'
      by_cases h : G = G'
      · subst h; simp [hB]
      · simp [hB, h, Ne.symm h]
    rw [sum_congr rfl fun G' _ => this G', sum_add_distrib, sum_ite_eq]
    simp
  -- diagonal entries of `P`
  have hPdiag : ∀ G, P G G = ∑ G', P G G' ^ 2 := by
    intro G
    conv_lhs => rw [← hPi]
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun G' _ => by rw [hsym G G', sq]
  have hP0 : ∀ G, 0 ≤ P G G := fun G => by
    rw [hPdiag]; exact sum_nonneg fun _ _ => sq_nonneg _
  have hP1 : ∀ G, P G G ≤ 1 := by
    intro G
    have h1 : P G G ^ 2 ≤ P G G := by
      conv_rhs => rw [hPdiag]
      exact single_le_sum (f := fun G' => P G G' ^ 2) (fun _ _ => sq_nonneg _) (mem_univ G)
    nlinarith [hP0 G]
  have hPsum : ∑ G, P G G = t := by rw [← hPt]; rfl
  -- diagonal part
  have hLdiag : ∀ G, L G G = ∑ F ∈ 𝓕, ind G F := fun G => by
    rw [hL, lap_apply]; exact sum_congr rfl fun F _ => b_mul_self hb F G
  have hdiag : ∑ G, P G G * L G G ≤ #𝓕 + (t : ℝ) * (t - 1) / 2 := by
    obtain ⟨T, hT, hle⟩ := exchange (fun G => P G G) (fun G => L G G) t hP0 hP1 hPsum
    refine hle.trans ?_
    simp only [hLdiag]
    have := sum_degree_le (𝓕 := 𝓕) T
    rwa [hT] at this
  -- off-diagonal part
  have hPF : ∑ G, ∑ G', P G G' ^ 2 = t := by
    rw [← hPsum]; exact sum_congr rfl fun G _ => (hPdiag G).symm
  have hBF : ∑ G, ∑ G', B G G' ^ 2 = (k : ℝ) * (k - 1) * #𝓕 := by
    rw [← sum_offdiag_sq hb h𝓕]; rfl
  have hoff : ∑ G, ∑ G', P G G' * B G' G ≤ √((k : ℝ) * (k - 1) * t * #𝓕) := by
    refine (sum_mul_le_sqrt P B).trans (le_of_eq ?_)
    rw [hPF, hBF]; ring_nf
  rw [hsplit]
  linarith

/-! ### `t = 1`: a Schur-test bound -/

/-- `|⟨b_F, b_{F'}⟩| ≤ 1` for distinct facets. -/
lemma abs_gram_le_one (hb : IsBoundaryLike b) {F F' : Finset V} (hne : F ≠ F') :
    |∑ G, b F G * b F' G| ≤ 1 := by
  refine abs_sum_le_of_atMostOne ?_ fun G _ => ?_
  · intro G _ G' _ h1 h2
    by_contra hGG
    exact hne ((cofacet_union (cofacet_of_b_ne_zero hb (left_ne_zero_of_mul h1))
      (cofacet_of_b_ne_zero hb (left_ne_zero_of_mul h2)) hGG).trans
      (cofacet_union (cofacet_of_b_ne_zero hb (right_ne_zero_of_mul h1))
      (cofacet_of_b_ne_zero hb (right_ne_zero_of_mul h2)) hGG).symm)
  · rw [abs_mul]
    exact mul_le_one₀ (abs_b_le_one hb F G) (abs_nonneg _) (abs_b_le_one hb F' G)

/-- For every unit vector `v`, `vᵀ L v ≤ k + f - 1` (Gershgorin on the facet Gram matrix,
written as a Schur test). -/
theorem quad_le (hb : IsBoundaryLike b) {k : ℕ} (hk : 1 ≤ k) (h𝓕 : ∀ F ∈ 𝓕, #F = k)
    (v : Finset V → ℝ) (hv : ∑ G, v G ^ 2 = 1) :
    ∑ G, ∑ G', v G * lap b 𝓕 G G' * v G' ≤ k + #𝓕 - 1 := by
  set u : Finset V → ℝ := fun F => ∑ G, v G * b F G with hu
  set M : Finset V → Finset V → ℝ := fun F F' => ∑ G, b F G * b F' G with hM
  set X := ∑ F ∈ 𝓕, u F ^ 2 with hX
  have hquad : ∑ G, ∑ G', v G * lap b 𝓕 G G' * v G' = X := by
    calc ∑ G, ∑ G', v G * lap b 𝓕 G G' * v G'
        = ∑ G, ∑ G', ∑ F ∈ 𝓕, v G * (b F G * b F G') * v G' := by
          simp only [lap_apply, mul_sum, sum_mul]
      _ = ∑ F ∈ 𝓕, ∑ G, ∑ G', (v G * b F G) * (v G' * b F G') := by
          refine ((sum_congr rfl fun G _ => sum_comm).trans sum_comm).trans ?_
          exact sum_congr rfl fun F _ => sum_congr rfl fun G _ => sum_congr rfl fun G' _ => by ring
      _ = X := by simp only [hX, hu, sq, sum_mul_sum]
  rw [hquad]
  set w : Finset V → ℝ := fun G => ∑ F ∈ 𝓕, u F * b F G with hw
  have hXw : X = ∑ G, v G * w G := by
    calc X = ∑ F ∈ 𝓕, u F * ∑ G, v G * b F G := by
          rw [hX]; exact sum_congr rfl fun F _ => by rw [sq]
      _ = ∑ G, v G * w G := by
          simp only [hw, mul_sum]
          exact sum_comm.trans (sum_congr rfl fun G _ => sum_congr rfl fun F _ => by ring)
  have hX0 : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  -- `X² ≤ ∑ w²`
  have hCS : X ^ 2 ≤ ∑ G, w G ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq univ v w
    rw [hv, one_mul] at this
    rwa [hXw]
  -- `∑ w² = ∑_{F,F'} u_F u_F' M_FF'`
  have hw2 : ∑ G, w G ^ 2 = ∑ F ∈ 𝓕, ∑ F' ∈ 𝓕, u F * u F' * M F F' := by
    calc ∑ G, w G ^ 2
        = ∑ G, ∑ F ∈ 𝓕, ∑ F' ∈ 𝓕, (u F * b F G) * (u F' * b F' G) := by
          simp only [hw, sq, sum_mul_sum]
      _ = ∑ F ∈ 𝓕, ∑ F' ∈ 𝓕, ∑ G, (u F * b F G) * (u F' * b F' G) :=
          sum_comm.trans (sum_congr rfl fun F _ => sum_comm)
      _ = ∑ F ∈ 𝓕, ∑ F' ∈ 𝓕, u F * u F' * M F F' :=
          sum_congr rfl fun F _ => sum_congr rfl fun F' _ => by
            simp only [hM, mul_sum]; exact sum_congr rfl fun G _ => by ring
  have hpt : ∀ F F', u F * u F' * M F F' ≤
      (u F ^ 2 / 2) * |M F F'| + (u F' ^ 2 / 2) * |M F' F| := by
    intro F F'
    have hMs : M F' F = M F F' := by simp only [hM]; exact sum_congr rfl fun G _ => mul_comm _ _
    rw [hMs]
    have h1 : u F * u F' * M F F' ≤ |u F| * |u F'| * |M F F'| := by
      rw [← abs_mul, ← abs_mul]; exact le_abs_self _
    have h2 : |u F| * |u F'| ≤ u F ^ 2 / 2 + u F' ^ 2 / 2 := by
      nlinarith [sq_nonneg (|u F| - |u F'|), sq_abs (u F), sq_abs (u F')]
    nlinarith [abs_nonneg (M F F'), mul_le_mul_of_nonneg_right h2 (abs_nonneg (M F F'))]
  have hrow : ∀ F ∈ 𝓕, ∑ F' ∈ 𝓕, |M F F'| ≤ k + #𝓕 - 1 := by
    intro F hF
    rw [← add_sum_erase _ _ hF]
    have hMFF : M F F = k := by
      simp only [hM, b_mul_self hb]; rw [sum_ind, h𝓕 F hF]
    have hrest : ∑ F' ∈ 𝓕.erase F, |M F F'| ≤ #(𝓕.erase F) :=
      (sum_le_sum fun F' hF' => abs_gram_le_one hb (Ne.symm (ne_of_mem_erase hF'))).trans
        (by simp)
    have hcard : ((#(𝓕.erase F) : ℕ) : ℝ) + 1 = #𝓕 := by exact_mod_cast card_erase_add_one hF
    rw [hMFF, abs_of_nonneg (Nat.cast_nonneg _)]
    linarith
  have hbound : ∑ G, w G ^ 2 ≤ (k + #𝓕 - 1) * X := by
    rw [hw2]
    calc ∑ F ∈ 𝓕, ∑ F' ∈ 𝓕, u F * u F' * M F F'
        ≤ ∑ F ∈ 𝓕, ∑ F' ∈ 𝓕, ((u F ^ 2 / 2) * |M F F'| + (u F' ^ 2 / 2) * |M F' F|) :=
          sum_le_sum fun F _ => sum_le_sum fun F' _ => hpt F F'
      _ = ∑ F ∈ 𝓕, u F ^ 2 * ∑ F' ∈ 𝓕, |M F F'| := by
          simp only [sum_add_distrib]
          rw [sum_comm (f := fun F F' => u F' ^ 2 / 2 * |M F' F|), ← sum_add_distrib]
          refine sum_congr rfl fun F _ => ?_
          rw [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun F' _ => by ring
      _ ≤ ∑ F ∈ 𝓕, u F ^ 2 * (k + #𝓕 - 1) :=
          sum_le_sum fun F hF => mul_le_mul_of_nonneg_left (hrow F hF) (sq_nonneg _)
      _ = (k + #𝓕 - 1) * X := by rw [hX, ← sum_mul, mul_comm]
  have hc : (0 : ℝ) ≤ k + #𝓕 - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (0 : ℝ) ≤ #𝓕 := Nat.cast_nonneg _
    linarith
  nlinarith [hCS, hbound]

end General

/-! ### Eigenvalues and spectral projections -/

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A sum of eigenvalues over a set `S` of indices is `tr (P A)` for a symmetric idempotent
`P` of trace `#S` (the spectral projection). -/
lemma exists_proj {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (S : Finset ι) :
    ∃ P : Matrix ι ι ℝ, Pᵀ = P ∧ P * P = P ∧ P.trace = #S ∧
      (P * A).trace = ∑ j ∈ S, hA.eigenvalues j := by
  obtain ⟨hUU, -, hA'⟩ := Brouwer.spectral_real hA
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  set ev := hA.eigenvalues
  set d : ι → ℝ := fun j => if j ∈ S then (1 : ℝ) else 0 with hd
  obtain ⟨hPs, hPi, hPt⟩ := Brouwer.proj_of_orthogonal hUU S
  refine ⟨U * diagonal d * Uᵀ, hPs, hPi, hPt, ?_⟩
  conv_lhs => rw [hA']
  have : U * diagonal d * Uᵀ * (U * diagonal ev * Uᵀ) = U * (diagonal d * diagonal ev) * Uᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hUU, Matrix.one_mul]
  rw [this, trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, diagonal_mul_diagonal,
    trace_diagonal]
  simp only [hd, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]

lemma eigenvalues_equiv {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (j : Fin (Fintype.card ι)) :
    hA.eigenvalues ((Fintype.equivOfCardEq (Fintype.card_fin _)) j) = hA.eigenvalues₀ j := by
  simp only [Matrix.IsHermitian.eigenvalues]
  rw [Equiv.symm_apply_apply]

/-- A trace bound valid for all rank-`t` projections bounds `λ₁ + ⋯ + λ_t`. -/
lemma sum_eigenvalues₀_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (t : ℕ)
    (ht : t ≤ Fintype.card ι) (c : ℝ)
    (h : ∀ P : Matrix ι ι ℝ, Pᵀ = P → P * P = P → P.trace = t → (P * A).trace ≤ c) :
    ∑ i : Fin t, hA.eigenvalues₀ (Fin.castLE ht i) ≤ c := by
  set e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let f : Fin t ↪ ι := ⟨fun i => e (Fin.castLE ht i),
    fun a b hab => Fin.castLE_injective ht (e.injective hab)⟩
  obtain ⟨P, hPs, hPi, hPt, hPA⟩ := exists_proj hA (univ.map f)
  rw [card_map, card_univ, Fintype.card_fin] at hPt
  have := h P hPs hPi hPt
  rw [hPA, sum_map] at this
  have hev : ∀ i : Fin t, hA.eigenvalues (f i) = hA.eigenvalues₀ (Fin.castLE ht i) :=
    fun i => eigenvalues_equiv hA _
  simpa only [hev] using this

/-- Each eigenvalue is a Rayleigh quotient `vᵀ A v` of a unit vector. -/
lemma eigenvalues₀_eq_quad {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (j : Fin (Fintype.card ι)) :
    ∃ v : ι → ℝ, ∑ i, v i ^ 2 = 1 ∧ hA.eigenvalues₀ j = ∑ G, ∑ G', v G * A G G' * v G' := by
  obtain ⟨hUU, -, hA'⟩ := Brouwer.spectral_real hA
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  set ev := hA.eigenvalues
  set m := (Fintype.equivOfCardEq (Fintype.card_fin _)) j
  have hUL : Uᵀ * A = diagonal ev * Uᵀ := by
    conv_lhs => rw [hA']
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hD : Uᵀ * A * U = diagonal ev := by rw [hUL, Matrix.mul_assoc, hUU, Matrix.mul_one]
  have hm := congrFun (congrFun hD m) m
  rw [diagonal_apply_eq] at hm
  simp only [Matrix.mul_apply, transpose_apply] at hm
  refine ⟨fun G => U G m, ?_, ?_⟩
  · have := congrFun (congrFun hUU m) m
    simpa [Matrix.mul_apply, sq] using this
  · rw [← eigenvalues_equiv hA j]
    change ev m = _
    rw [← hm]
    simp only [sum_mul]
    exact sum_comm

end Spectral

/-! ### The simplicial boundary and the main theorems -/

section Boundary

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Signed boundary coefficient: `bdry F (F.erase x) = (-1) ^ #{y ∈ F | y < x}` and
`bdry F G = 0` unless `G` is a codimension-one face of `F`. -/
noncomputable def bdry (F G : Finset V) : ℝ :=
  if IsCofacet G F then (-1) ^ (∑ x ∈ F \ G, #(F.filter (· < x))) else 0

lemma bdry_erase {F : Finset V} {x : V} (hx : x ∈ F) :
    bdry F (F.erase x) = (-1) ^ #(F.filter (· < x)) := by
  have hc : IsCofacet (F.erase x) F := ⟨erase_subset x F, card_erase_add_one hx⟩
  rw [bdry, if_pos hc, sdiff_erase_self hx, sum_singleton]

lemma bdry_eq_zero {F G : Finset V} (h : ¬ ∃ x ∈ F, G = F.erase x) : bdry F G = 0 := by
  rw [bdry, if_neg]
  rintro ⟨hsub, hcard⟩
  apply h
  obtain ⟨x, hx⟩ : (F \ G).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
    intro hFG; have := card_le_card hFG; omega
  have hxF := (mem_sdiff.1 hx).1
  refine ⟨x, hxF, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro y hy
    rw [mem_erase] at hy
    by_contra hyG
    have h2 : ({x, y} : Finset V) ⊆ F \ G := by
      intro z hz; rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact mem_sdiff.2 ⟨hy.2, hyG⟩
    have h3 := card_le_card h2
    rw [card_pair (Ne.symm hy.1), card_sdiff_of_subset hsub] at h3
    omega
  · rw [card_erase_of_mem hxF]; omega

lemma bdry_isBoundaryLike : IsBoundaryLike (bdry : Finset V → Finset V → ℝ) := by
  intro F G
  unfold bdry ind
  split_ifs
  · rw [pow_right_comm, neg_one_sq, one_pow]
  · simp

/-- The `(k-1)`-th up-Laplacian `∂∂ᵀ = ∑_{F ∈ 𝓕} b_F b_Fᵀ` of the complex with facets `𝓕`,
indexed by all subsets of `V`. -/
noncomputable def laplacian (𝓕 : Finset (Finset V)) : Matrix (Finset V) (Finset V) ℝ :=
  lap bdry 𝓕

lemma laplacian_apply (𝓕 : Finset (Finset V)) (G G' : Finset V) :
    laplacian 𝓕 G G' = ∑ F ∈ 𝓕, bdry F G * bdry F G' := rfl

lemma laplacian_eq_sum (𝓕 : Finset (Finset V)) :
    laplacian 𝓕 = ∑ F ∈ 𝓕, vecMulVec (bdry F) (bdry F) := lap_eq_sum

lemma laplacian_isHermitian (𝓕 : Finset (Finset V)) : (laplacian 𝓕).IsHermitian :=
  lap_isHermitian

variable (𝓕 : Finset (Finset V)) (k : ℕ) (h𝓕 : ∀ F ∈ 𝓕, F.card = k)
include h𝓕

/-- **Theorem 3A.1 (degree-split bound).** For a family `𝓕` of `k`-sets with `f = #𝓕` and
every `t ≤ #(Finset V)`, the `t` largest eigenvalues of the Laplacian satisfy
`λ₁ + ⋯ + λ_t ≤ f + t(t-1)/2 + √(k(k-1) t f)`. -/
theorem degree_split_bound (t : ℕ) (ht : t ≤ Fintype.card (Finset V)) :
    ∑ i : Fin t, (laplacian_isHermitian 𝓕).eigenvalues₀ (Fin.castLE ht i) ≤
      #𝓕 + (t : ℝ) * (t - 1) / 2 + √((k : ℝ) * (k - 1) * t * #𝓕) :=
  sum_eigenvalues₀_le _ t ht _ fun _ hPs hPi hPt =>
    trace_mul_lap_le bdry_isBoundaryLike h𝓕 hPs hPi hPt

omit h𝓕 in
/-- AM–GM step: for `k ≥ 3`, `f + √(k(k-1) t f) ≤ (k-1) f + k(k-1) t / (4(k-2))`. -/
lemma amgm_step {k : ℕ} (hk : 3 ≤ k) (t : ℕ) (f : ℝ) (hf : 0 ≤ f) :
    f + √((k : ℝ) * (k - 1) * t * f) ≤ (k - 1) * f + k * (k - 1) * t / (4 * (k - 2)) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  set y : ℝ := k * (k - 1) * t / (4 * (k - 2)) with hy
  have hy0 : 0 ≤ y := by
    rw [hy]; apply div_nonneg _ (by linarith)
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ k * (k - 1) := by nlinarith
    positivity
  have h4 : 4 * ((k : ℝ) - 2) ≠ 0 := by linarith
  have hyk : (k : ℝ) * (k - 1) * t = 4 * (k - 2) * y := by
    rw [hy, mul_comm (4 * ((k : ℝ) - 2)), div_mul_cancel₀ _ h4]
  have hx0 : 0 ≤ ((k : ℝ) - 2) * f := mul_nonneg (by linarith) hf
  have : √((k : ℝ) * (k - 1) * t * f) ≤ (k - 2) * f + y := by
    calc √((k : ℝ) * (k - 1) * t * f) ≤ √(((k - 2) * f + y) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [hyk]
          nlinarith [sq_nonneg (((k : ℝ) - 2) * f - y)]
      _ = (k - 2) * f + y := Real.sqrt_sq (by linarith)
  linarith

/-- **Corollary 3A.2 (uniform bound).** For `k ≥ 3` and `t ≤ #(Finset V)`,
`λ₁ + ⋯ + λ_t - (k-1) f ≤ t(t-1)/2 + k(k-1) t / (4(k-2))`. -/
theorem uniform_bound (hk : 3 ≤ k) (t : ℕ) (ht : t ≤ Fintype.card (Finset V)) :
    ∑ i : Fin t, (laplacian_isHermitian 𝓕).eigenvalues₀ (Fin.castLE ht i) - (k - 1) * #𝓕 ≤
      (t : ℝ) * (t - 1) / 2 + k * (k - 1) * t / (4 * (k - 2)) := by
  have h1 := degree_split_bound 𝓕 k h𝓕 t ht
  have h2 := amgm_step hk t (#𝓕 : ℝ) (Nat.cast_nonneg _)
  linarith

/-- **`t = 1`.** The largest eigenvalue satisfies `λ₁ ≤ f + k - 1`. -/
theorem lambda_one_le (hk : 1 ≤ k) (hn : 0 < Fintype.card (Finset V)) :
    (laplacian_isHermitian 𝓕).eigenvalues₀ ⟨0, hn⟩ ≤ #𝓕 + k - 1 := by
  obtain ⟨v, hv, heq⟩ := eigenvalues₀_eq_quad (laplacian_isHermitian 𝓕) ⟨0, hn⟩
  rw [heq]
  have := quad_le bdry_isBoundaryLike hk h𝓕 v hv
  unfold laplacian
  linarith

omit h𝓕 in
/-- The binomial inequality `C(t,2) + k(k-1)t/(4(k-2)) ≤ C(t+k-1, k)` for `k ≥ 3`, `t ≥ 2`,
in the form `(m+1) m t ≤ 4 (m-1) (C(t+m, m+1) - t(t-1)/2)` with `m = k - 1`. -/
lemma binom_aux (m : ℕ) (hm : 2 ≤ m) (t : ℕ) (ht : 2 ≤ t) :
    ((m : ℝ) + 1) * m * t ≤
      4 * ((m : ℝ) - 1) * (((t + m).choose (m + 1) : ℝ) - t * (t - 1) / 2) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  induction t, ht using Nat.le_induction with
  | base =>
    rw [show 2 + m = (m + 1) + 1 by omega, Nat.choose_succ_self_right]
    push_cast
    nlinarith
  | succ t ht ih =>
    rw [show t + 1 + m = (t + m) + 1 by omega, Nat.choose_succ_succ']
    have hX1 : (t + 2).choose 2 ≤ (t + m).choose m := by
      rw [← @Nat.choose_symm_add t 2, ← @Nat.choose_symm_add t m]
      exact Nat.choose_le_choose t (by omega)
    have hX2 : (m + 2).choose 2 ≤ (t + m).choose m := by
      rw [← @Nat.choose_symm_add m 2, show t + m = m + t by omega]
      exact Nat.choose_le_choose m (by omega)
    have hX1' : ((t : ℝ) + 2) * (t + 1) / 2 ≤ ((t + m).choose m : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).2 hX1
      rw [Nat.cast_choose_two] at this; push_cast at this; linarith
    have hX2' : ((m : ℝ) + 2) * (m + 1) / 2 ≤ ((t + m).choose m : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).2 hX2
      rw [Nat.cast_choose_two] at this; push_cast at this; linarith
    have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
    push_cast
    have e1 := mul_le_mul_of_nonneg_left hX1' (by linarith : (0 : ℝ) ≤ 4 * ((m : ℝ) - 1))
    have e2 := mul_le_mul_of_nonneg_left hX2' (by linarith : (0 : ℝ) ≤ 4 * ((m : ℝ) - 1))
    have e3 : (0 : ℝ) ≤ ((m : ℝ) - 1) * ((t : ℝ) ^ 2 - t + 2) := by
      apply mul_nonneg (by linarith); nlinarith
    have e4 : (0 : ℝ) ≤ ((m : ℝ) + 1) * ((m : ℝ) ^ 2 - 2) := by
      apply mul_nonneg (by linarith); nlinarith
    nlinarith

omit h𝓕 in
lemma binom_ineq {k : ℕ} (hk : 3 ≤ k) {t : ℕ} (ht : 2 ≤ t) :
    (t : ℝ) * (t - 1) / 2 + k * (k - 1) * t / (4 * (k - 2)) ≤ ((t + k - 1).choose k : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h := binom_aux m (by omega) t ht
  rw [show t + (m + 1) - 1 = t + m by omega]
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  push_cast
  have hpos : (0 : ℝ) < 4 * ((m : ℝ) + 1 - 2) := by linarith
  have : ((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) * t / (4 * ((m : ℝ) + 1 - 2)) ≤
      ((t + m).choose (m + 1) : ℝ) - t * (t - 1) / 2 := by
    rw [div_le_iff₀ hpos]
    have e : ((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) * t = ((m : ℝ) + 1) * m * t := by ring
    rw [e]; nlinarith [h]
  linarith

/-- **Theorem 3A.3 (Abebe's conjecture).** For a family `𝓕` of `k`-sets with `k ≥ 3` and
`f = #𝓕`, and every `1 ≤ t ≤ #(Finset V)`, the `t` largest eigenvalues of the Laplacian
`∂∂ᵀ = ∑_{F ∈ 𝓕} b_F b_Fᵀ` satisfy `λ₁ + ⋯ + λ_t ≤ (k-1) f + C(t+k-1, k)`. -/
theorem abebe (hk : 3 ≤ k) (t : ℕ) (ht1 : 1 ≤ t) (ht : t ≤ Fintype.card (Finset V)) :
    ∑ i : Fin t, (laplacian_isHermitian 𝓕).eigenvalues₀ (Fin.castLE ht i) ≤
      (k - 1) * #𝓕 + ((t + k - 1).choose k : ℝ) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  rcases Nat.lt_or_ge t 2 with ht1' | ht2
  · obtain rfl : t = 1 := by omega
    rw [Fin.sum_univ_one, show 1 + k - 1 = k by omega, Nat.choose_self, Nat.cast_one]
    have hl := lambda_one_le 𝓕 k h𝓕 (by omega) ht
    have : Fin.castLE ht (0 : Fin 1) = ⟨0, ht⟩ := rfl
    rw [this]
    rcases Nat.eq_zero_or_pos #𝓕 with h0 | hpos
    · -- no facets: the Laplacian is zero
      have hz : laplacian 𝓕 = 0 := by
        rw [card_eq_zero] at h0; ext G G'; simp [laplacian_apply, h0]
      obtain ⟨v, -, heq⟩ := eigenvalues₀_eq_quad (laplacian_isHermitian 𝓕) ⟨0, ht⟩
      rw [heq, hz]; simp [h0]
    · have : (1 : ℝ) ≤ #𝓕 := by exact_mod_cast hpos
      nlinarith
  · have h1 := degree_split_bound 𝓕 k h𝓕 t ht
    have h2 := amgm_step hk t (#𝓕 : ℝ) (Nat.cast_nonneg _)
    have h3 := binom_ineq hk ht2
    linarith

end Boundary

end Simplicial
