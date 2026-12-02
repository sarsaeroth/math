import ConjB

/-!
# The table `T(k)`: Conjecture B for `t ≤ T(k)`, `3 ≤ k ≤ 15`

Paper `paper_simplicial/simplicial_brouwer.tex`, Table `tab:T` and the paragraph after the proof of
(d); note 10 §4–§5.

Ingredients (all proved here):
* `cone_or_sparse` (note 10 Prop 4.4): `S_t ≤ t + (k-1) d_v + k (f - d_v)` for every vertex `v`,
  so B holds at `t` as soon as some vertex misses at most `KK_k(t)` facets.
* `ridgeDeg_le_vdeg`: `d_G ≤ d_v` for `v ∈ G`.
* `peel` (note 10 Lemma 5.2, book peeling): for a ridge `G₀` of degree `d₀`, with `R` the facets not
  containing `G₀`, `2e(X) ≤ d₀(d₀-1) + 4 #R + 2e(R)`; `two_adjPairs_le_deg`: `2e ≤ (d-1) k f` if
  all ridge degrees are `≤ d`.
* `Ed n k f d` (the recursion `E(f,d)` of note 10, truncated at depth `n`) and `twoE_le_Ed`:
  `2e ≤ Ed n k f d` whenever all ridge degrees are `≤ d`.
* `plain_tail`: the Gram inequality with `2e ≤ f(f-1)` holds for all `f ≥ f₁` once it holds at `f₁`
  with nonnegative slope (it is a quadratic in `f` with positive leading coefficient).
* `B_of_table`: Conjecture B at `(k,t)` from finitely many explicit integer inequalities, which are
  checked by `decide` / `norm_num` in the lemmas `B_k_t` (no `native_decide`).

Results.
* `B_k_t` for the 41 pairs `k < t ≤ T'(k)` (note 10 Table §5), `4 ≤ k ≤ 15`.
* `B_table_analytic`: Conjecture B for `t ≤ T'(k)` (`T' = 3,5,6,7,9,11,12,14,15,17,18,20,21`).
* `B_table`: Conjecture B for `t ≤ T(k)` (`T = 4,7,8,9,10,11,12,14,15,17,18,20,21`), assuming
  `EnumerationB k t` for the eight computer-assisted pairs of Theorem B(d)
  `(3,4),(4,6),(4,7),(5,7),(5,8),(6,8),(6,9),(7,10)` (certificate files `CertB*.lean`).
-/

open Finset Matrix
open scoped FinsetFamily

namespace Simplicial

open Cascade

variable {V : Type} [Fintype V] [LinearOrder V]

/-! ### Cone-or-sparse -/

theorem cone_or_sparse {𝓕 : Finset (Finset V)} {k : ℕ} (h𝓕 : ∀ F ∈ 𝓕, #F = k) (hk : 1 ≤ k)
    (v : V) (t : ℕ) (ht : t ≤ Fintype.card (Finset V)) :
    St 𝓕 t ht ≤ t + ((k : ℝ) - 1) * #(𝓕.filter (v ∈ ·)) + k * #(𝓕.filter (fun F => v ∉ F)) := by
  set A := 𝓕.filter (v ∈ ·)
  set B := 𝓕.filter (fun F => v ∉ F)
  have hL : laplacian 𝓕 = laplacian A + laplacian B := by
    rw [laplacian_eq_sum, laplacian_eq_sum, laplacian_eq_sum]
    exact (sum_filter_add_sum_filter_not 𝓕 (v ∈ ·) _).symm
  have hA : ∀ F ∈ A, #F = k := fun F hF => h𝓕 F (mem_filter.1 hF).1
  have hB : ∀ F ∈ B, #F = k := fun F hF => h𝓕 F (mem_filter.1 hF).1
  have hcA := cone_bound hA hk v (fun F hF => (mem_filter.1 hF).2) t ht
  have hcB := St_le_trace hB hk t ht
  unfold St at hcA hcB ⊢
  refine sum_eigenvalues₀_le _ t ht _ fun R hRs hRi hRt => ?_
  rw [hL, Matrix.mul_add, trace_add]
  have h1 := trace_mul_le_topSum0 (laplacian_isHermitian A) R (qf_proj_nonneg hRs hRi)
    (qf_proj_le hRs hRi) t ht hRt
  have h2 := trace_mul_le_topSum0 (laplacian_isHermitian B) R (qf_proj_nonneg hRs hRi)
    (qf_proj_le hRs hRi) t ht hRt
  linarith

lemma ridgeDeg_le_vdeg (𝓕 : Finset (Finset V)) {G : Finset V} {v : V} (hv : v ∈ G) :
    ridgeDeg 𝓕 G ≤ #(𝓕.filter (v ∈ ·)) :=
  card_le_card fun F hF => by
    rw [mem_filter] at hF ⊢; exact ⟨hF.1, hF.2.1 hv⟩

/-! ### Book peeling -/

lemma two_mul_choose_two' (a : ℕ) : 2 * a.choose 2 = a * (a - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd

lemma choose_two_add' (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Nat.choose_succ_succ', Nat.choose_one_right, ih, Nat.choose_succ_succ' b,
      Nat.choose_one_right]
    ring

/-- `2e ≤ (d-1) k f` when all ridge degrees are `≤ d`. -/
lemma two_adjPairs_le_deg {X : Finset (Finset V)} {k d : ℕ} (hX : ∀ F ∈ X, #F = k)
    (hd : ∀ G, ridgeDeg X G ≤ d) : 2 * adjPairs X ≤ (d - 1) * k * #X := by
  rw [adjPairs, mul_sum, mul_assoc, ← sum_ridgeDeg_nat hX, mul_sum]
  refine sum_le_sum fun G _ => ?_
  rw [two_mul_choose_two', mul_comm]
  exact Nat.mul_le_mul_right _ (by have := hd G; omega)

lemma two_adjPairs_le_nat (X : Finset (Finset V)) : 2 * adjPairs X ≤ #X * (#X - 1) := by
  have h := two_adjPairs_le X
  rcases Nat.eq_zero_or_pos #X with h0 | hpos
  · rw [h0] at h ⊢
    simp at h
    have h' : (adjPairs X : ℝ) ≤ 0 := by linarith
    have : adjPairs X ≤ 0 := by exact_mod_cast h'
    omega
  · have : ((#X * (#X - 1) : ℕ) : ℝ) = #X * ((#X : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hpos]; simp
    rw [← this] at h
    exact_mod_cast h

lemma ridgeDeg_split (X : Finset (Finset V)) (p : Finset V → Prop) [DecidablePred p]
    (G : Finset V) :
    ridgeDeg X G = ridgeDeg (X.filter p) G + ridgeDeg (X.filter (fun F => ¬ p F)) G := by
  unfold ridgeDeg
  rw [filter_filter, filter_filter, ← card_filter_add_card_filter_not (p := p)
    (s := X.filter (IsCofacet G ·))]
  congr 2 <;> ext F <;> simp only [mem_filter] <;> tauto

lemma ridgeDeg_filter_le (X : Finset (Finset V)) (p : Finset V → Prop) [DecidablePred p]
    (G : Finset V) : ridgeDeg (X.filter p) G ≤ ridgeDeg X G :=
  card_le_card (filter_subset_filter _ (filter_subset _ _))

/-- A facet not containing `G₀` shares a `(k-1)`-face with at most two facets containing `G₀`;
stated as: at most two `(k-1)`-faces of `F'` lie in some facet containing `G₀`. -/
lemma book_neighbors {X : Finset (Finset V)} {k : ℕ} (hX : ∀ F ∈ X, #F = k) {G₀ F' : Finset V}
    (hF' : F' ∈ X) (hG₀F' : ¬ IsCofacet G₀ F') :
    #(univ.filter fun G => IsCofacet G F' ∧ ∃ F ∈ X, IsCofacet G₀ F ∧ IsCofacet G F) ≤ 2 := by
  set S := univ.filter fun G => IsCofacet G F' ∧ ∃ F ∈ X, IsCofacet G₀ F ∧ IsCofacet G F
  rcases S.eq_empty_or_nonempty with hS | ⟨G1, hG1⟩
  · rw [hS]; simp
  -- structure of an element of `S`
  have key : ∀ G ∈ S, ∃ x ∈ F' \ G₀, ∃ y ∈ G₀, y ∉ F' ∧ G = insert x (G₀.erase y) := by
    intro G hG
    simp only [S, mem_filter, mem_univ, true_and] at hG
    obtain ⟨hGF', F, hFX, hG₀F, hGF⟩ := hG
    have hne : G ≠ G₀ := fun h => hG₀F' (h ▸ hGF')
    have hFU := cofacet_union hGF hG₀F hne
    obtain ⟨x, hxG, hxG₀⟩ : ∃ x ∈ G, x ∉ G₀ := by
      by_contra h; push_neg at h
      exact hne (eq_of_subset_of_card_le (show G ⊆ G₀ from h)
        (by have := hGF.2; have := hG₀F.2; omega))
    have hFx : F = insert x G₀ := by
      refine (eq_of_subset_of_card_le (insert_subset (hGF.1 hxG) hG₀F.1) ?_).symm
      rw [card_insert_of_notMem hxG₀]; have := hG₀F.2; omega
    obtain ⟨y, hyF, hyG⟩ : ∃ y ∈ F, y ∉ G := by
      by_contra h; push_neg at h
      have := card_le_card h; have := hGF.2; omega
    have hyx : y ≠ x := fun h => hyG (h ▸ hxG)
    have hyG₀ : y ∈ G₀ := by
      rw [hFx, mem_insert] at hyF; exact hyF.resolve_left hyx
    have hGeq : G = insert x (G₀.erase y) := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        have hzF := hGF.1 hz
        rw [hFx, mem_insert] at hzF
        rcases hzF with rfl | hz0
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_erase.2 ⟨fun h => hyG (h ▸ hz), hz0⟩)
      · rw [card_insert_of_notMem (fun h => hxG₀ (mem_of_mem_erase h)),
          card_erase_of_mem hyG₀]
        have h1 : G.card + 1 = F.card := hGF.2
        have h2 : G₀.card + 1 = F.card := hG₀F.2
        have h3 : 0 < G₀.card := card_pos.2 ⟨y, hyG₀⟩
        omega
    have hyF' : y ∉ F' := by
      intro hy
      have hsub : F ⊆ F' := by
        intro z hz
        rw [hFx, mem_insert] at hz
        rcases hz with rfl | hz0
        · exact hGF'.1 hxG
        · by_cases hzy : z = y
          · exact hzy ▸ hy
          · exact hGF'.1 (hGeq ▸ mem_insert_of_mem (mem_erase.2 ⟨hzy, hz0⟩))
      have hFF' : F = F' := eq_of_subset_of_card_le hsub (by rw [hX F hFX, hX F' hF'])
      exact hG₀F' (hFF' ▸ hG₀F)
    exact ⟨x, mem_sdiff.2 ⟨hGF'.1 hxG, hxG₀⟩, y, hyG₀, hyF', hGeq⟩
  obtain ⟨x1, hx1, y1, hy1, hy1F', hG1eq⟩ := key G1 hG1
  -- `F' ∩ G₀ = G₀ \ {y1}`, so `#(F' \ G₀) = 2`
  have hinter : F' ∩ G₀ = G₀.erase y1 := by
    ext z
    simp only [mem_inter, mem_erase]
    constructor
    · rintro ⟨hz1, hz2⟩; exact ⟨fun h => hy1F' (h ▸ hz1), hz2⟩
    · rintro ⟨hz1, hz2⟩
      have hG1F' : G1 ⊆ F' := by
        simp only [S, mem_filter, mem_univ, true_and] at hG1; exact hG1.1.1
      exact ⟨hG1F' (hG1eq ▸ mem_insert_of_mem (mem_erase.2 ⟨hz1, hz2⟩)), hz2⟩
  have hG₀card : #G₀ + 1 = k := by
    simp only [S, mem_filter, mem_univ, true_and] at hG1
    obtain ⟨-, F, hFX, hG₀F, -⟩ := hG1
    rw [← hX F hFX]; exact hG₀F.2
  have hsd : #(F' \ G₀) ≤ 2 := by
    have h1 := card_sdiff_add_card_inter F' G₀
    rw [hinter, card_erase_of_mem hy1, hX F' hF'] at h1
    omega
  -- every `G ∈ S` is determined by its element outside `G₀`
  have hsub : S ⊆ (F' \ G₀).image fun x => insert x (G₀.erase y1) := by
    intro G hG
    obtain ⟨x, hx, y, hy, hyF', hGeq⟩ := key G hG
    have hyy : y = y1 := by
      by_contra hne
      have : y ∈ F' ∩ G₀ := by rw [hinter]; exact mem_erase.2 ⟨hne, hy⟩
      exact hyF' (mem_inter.1 this).1
    exact mem_image.2 ⟨x, hx, by rw [hGeq, hyy]⟩
  exact (card_le_card hsub).trans (card_image_le.trans hsd)

/-- **Book peeling** (note 10 Lemma 5.2): `2e(X) ≤ d₀(d₀-1) + 4 #R + 2e(R)` where `d₀ = d_{G₀}` and
`R` are the facets not containing `G₀`. -/
theorem peel {X : Finset (Finset V)} {k : ℕ} (hX : ∀ F ∈ X, #F = k) (G₀ : Finset V) :
    2 * adjPairs X ≤ ridgeDeg X G₀ * (ridgeDeg X G₀ - 1) +
      4 * #(X.filter fun F => ¬ IsCofacet G₀ F) +
      2 * adjPairs (X.filter fun F => ¬ IsCofacet G₀ F) := by
  set B := X.filter (IsCofacet G₀ ·) with hB
  set R := X.filter fun F => ¬ IsCofacet G₀ F with hR
  have hsplit : ∀ G, ridgeDeg X G = ridgeDeg B G + ridgeDeg R G :=
    fun G => ridgeDeg_split X (IsCofacet G₀ ·) G
  -- `d_G(B) ≤ 1` for `G ≠ G₀`, and `d_{G₀}(B) = d₀`
  have hB1 : ∀ G, G ≠ G₀ → ridgeDeg B G ≤ 1 := by
    intro G hne
    unfold ridgeDeg
    rw [card_le_one]
    intro F1 h1 F2 h2
    simp only [hB, mem_filter] at h1 h2
    rw [cofacet_union h1.2 h1.1.2 hne, cofacet_union h2.2 h2.1.2 hne]
  have hB0 : ridgeDeg B G₀ = ridgeDeg X G₀ := by
    unfold ridgeDeg; rw [hB, filter_filter]; congr 1; ext F; simp
  have hR0 : ridgeDeg R G₀ = 0 := by
    unfold ridgeDeg; rw [card_eq_zero, hR, filter_filter, filter_eq_empty_iff]
    intro F _ h; exact h.1 h.2
  have hadjB : adjPairs B = (ridgeDeg X G₀).choose 2 := by
    rw [adjPairs, sum_eq_single G₀, hB0]
    · intro G _ hne
      exact Nat.choose_eq_zero_of_lt (by have := hB1 G hne; omega)
    · simp
  -- the cross term
  have hcross : ∑ G, ridgeDeg B G * ridgeDeg R G ≤ 2 * #R := by
    have e1 : ∀ G, ridgeDeg B G * ridgeDeg R G =
        ∑ F' ∈ R, if IsCofacet G F' then ridgeDeg B G else 0 := by
      intro G
      have : ridgeDeg R G = ∑ F' ∈ R, if IsCofacet G F' then 1 else 0 := card_filter _ _
      rw [this, mul_sum]
      exact sum_congr rfl fun F' _ => by split_ifs <;> simp
    simp only [e1]
    rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun F' hF' => ?_
    have hF'X := (mem_filter.1 hF').1
    have hG₀F' := (mem_filter.1 hF').2
    calc ∑ G, (if IsCofacet G F' then ridgeDeg B G else 0)
        ≤ ∑ G, (if IsCofacet G F' ∧ ∃ F ∈ X, IsCofacet G₀ F ∧ IsCofacet G F then 1 else 0) := by
          refine sum_le_sum fun G _ => ?_
          split_ifs with h1 h2 h2
          · exact hB1 G (fun h => hG₀F' (h ▸ h1))
          · -- no facet of the book contains `G`
            have : ridgeDeg B G = 0 := by
              unfold ridgeDeg
              rw [card_eq_zero, filter_eq_empty_iff]
              intro F hF hGF
              simp only [hB, mem_filter] at hF
              exact h2 ⟨h1, F, hF.1, hF.2, hGF⟩
            omega
          · exact Nat.zero_le _
          · exact le_rfl
      _ = #(univ.filter fun G => IsCofacet G F' ∧ ∃ F ∈ X, IsCofacet G₀ F ∧ IsCofacet G F) := by
          rw [card_filter]
      _ ≤ 2 := book_neighbors hX hF'X hG₀F'
  have hX' : adjPairs X = adjPairs B + adjPairs R + ∑ G, ridgeDeg B G * ridgeDeg R G := by
    simp only [adjPairs, hsplit, choose_two_add', sum_add_distrib]
  rw [hX', hadjB]
  have := two_mul_choose_two' (ridgeDeg X G₀)
  omega

/-! ### The recursion `E(f, d)` -/

/-- `E(f,d)` of note 10 Lemma 5.2, truncated at depth `n`. -/
def Ed : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, k, f, d => min (f * (f - 1)) ((d - 1) * k * f)
  | n + 1, k, f, d => min (f * (f - 1)) ((List.range' 2 (min d f - 1)).foldr
      (fun d' m => max m (min ((d' - 1) * k * f) (d' * (d' - 1) + 4 * (f - d') + Ed n k (f - d') d')))
      0)

lemma le_foldr_max (F : ℕ → ℕ) : ∀ (l : List ℕ), ∀ x ∈ l, F x ≤ l.foldr (fun d' m => max m (F d')) 0
  | [], x, hx => by simp at hx
  | a :: l, x, hx => by
    rw [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_right _ _
    · exact (le_foldr_max F l x hx).trans (le_max_left _ _)

/-- `2e ≤ E(f, d)` whenever every ridge degree is at most `d`. -/
theorem twoE_le_Ed {k : ℕ} (hk : 2 ≤ k) : ∀ (n : ℕ) (X : Finset (Finset V)) (d : ℕ),
    (∀ F ∈ X, #F = k) → (∀ G, ridgeDeg X G ≤ d) → 2 * adjPairs X ≤ Ed n k (#X) d
  | 0, X, d, hX, hd => le_min (two_adjPairs_le_nat X) (two_adjPairs_le_deg hX hd)
  | n + 1, X, d, hX, hd => by
    refine le_min (two_adjPairs_le_nat X) ?_
    obtain ⟨G₀, -, hmax⟩ := exists_max_image (univ : Finset (Finset V)) (ridgeDeg X) univ_nonempty
    set d₀ := ridgeDeg X G₀ with hd₀
    rcases Nat.lt_or_ge d₀ 2 with hlt | hge
    · have : adjPairs X = 0 := sum_eq_zero fun G _ =>
        Nat.choose_eq_zero_of_lt (by have := hmax G (mem_univ _); omega)
      rw [this]; exact Nat.zero_le _
    set R := X.filter fun F => ¬ IsCofacet G₀ F with hR
    have hRk : ∀ F ∈ R, #F = k := fun F hF => hX F (mem_filter.1 hF).1
    have hRd : ∀ G, ridgeDeg R G ≤ d₀ :=
      fun G => (ridgeDeg_filter_le X _ G).trans (hmax G (mem_univ _))
    have hcardR : #R + d₀ = #X := by
      rw [hd₀, ridgeDeg, add_comm]
      exact card_filter_add_card_filter_not _
    have hd₀d : d₀ ≤ d := hd G₀
    have hd₀f : d₀ ≤ #X := by omega
    have hmem : d₀ ∈ List.range' 2 (min d #X - 1) := by
      rw [List.mem_range'_1]; constructor <;> omega
    refine le_trans ?_ (le_foldr_max _ _ d₀ hmem)
    refine le_min (two_adjPairs_le_deg hX fun G => hmax G (mem_univ _)) ?_
    have hp := peel hX G₀
    have ih := twoE_le_Ed hk n R d₀ hRk hRd
    rw [show #X - d₀ = #R by omega]
    rw [← hd₀, ← hR] at hp
    omega

/-! ### The Gram inequality for large `f` -/

lemma plain_tail {a c t f1 : ℝ} (hA : t < a ^ 2) (h0 : t * (f1 - t) * (f1 - 1) ≤ (a * f1 + c) ^ 2)
    (h1 : 0 ≤ 2 * (a ^ 2 - t) * f1 + 2 * a * c + t * (t + 1)) {f : ℝ} (hf : f1 ≤ f) :
    t * (f - t) * (f - 1) ≤ (a * f + c) ^ 2 := by
  have key : (a * f + c) ^ 2 - t * (f - t) * (f - 1) =
      ((a * f1 + c) ^ 2 - t * (f1 - t) * (f1 - 1)) +
        (2 * (a ^ 2 - t) * f1 + 2 * a * c + t * (t + 1)) * (f - f1) +
        (a ^ 2 - t) * (f - f1) ^ 2 := by ring
  have hz : 0 ≤ f - f1 := by linarith
  have := mul_nonneg h1 hz
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ a ^ 2 - t) (sq_nonneg (f - f1))
  linarith

/-! ### Conjecture B from a finite table of inequalities -/

/-- **Conjecture B at `(k, t)` from explicit inequalities.** `g = g_k(t)`, `K = KK_k(t)`;
`hwin`: for `g < f < f₁` the Gram bound with `2e ≤ E(f, f-K-1)` (depth `n`) is `≤ g`;
`hA`, `h0`, `h1`: for `f ≥ f₁` the Gram bound with `2e ≤ f(f-1)` is `≤ g`. -/
theorem B_of_table (k t g K n f1 : ℕ) (hk : 2 ≤ k) (hg : Cascade.g k t = g) (hgK : g = t + K)
    (hwin : ∀ f ∈ Finset.Ico (g + 1) f1,
      t * (f - t) * Ed n k f (f - K - 1) ≤ f * ((k - 1) * f + g - k * t) ^ 2)
    (hA : t < (k - 1) ^ 2)
    (h0 : (t : ℤ) * (f1 - t) * (f1 - 1) ≤ ((k - 1) * f1 + g - k * t) ^ 2)
    (h1 : (0 : ℤ) ≤ 2 * ((k - 1) ^ 2 - t) * f1 + 2 * (k - 1) * (g - k * t) + t * (t + 1)) :
    ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
      (∀ F ∈ 𝓕, #F = k) → BAt 𝓕 k t := by
  intro V _ _ 𝓕 h𝓕
  by_cases hfg : #𝓕 ≤ g
  · exact B_of_card_le h𝓕 (by omega) t (hg ▸ hfg)
  push_neg at hfg
  intro ht
  rw [hg]
  set f := #𝓕 with hfdef
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  by_cases hv : ∃ v, f ≤ K + #(𝓕.filter (v ∈ ·))
  · obtain ⟨v, hv⟩ := hv
    have h := cone_or_sparse h𝓕 (by omega) v t ht
    have hsum := card_filter_add_card_filter_not (s := 𝓕) (p := (v ∈ ·))
    have e1 : ((#(𝓕.filter (v ∈ ·)) : ℕ) : ℝ) + #(𝓕.filter (fun F => v ∉ F)) = f := by
      exact_mod_cast hsum
    have e2 : ((#(𝓕.filter (fun F => v ∉ F)) : ℕ) : ℝ) ≤ K := by
      have : #(𝓕.filter (fun F => v ∉ F)) ≤ K := by omega
      exact_mod_cast this
    have e3 : (g : ℝ) = t + K := by exact_mod_cast hgK
    rw [← hfdef] at *
    nlinarith
  push_neg at hv
  -- every ridge degree is at most `f - K - 1`
  have hdeg : ∀ G, ridgeDeg 𝓕 G ≤ f - K - 1 := by
    intro G
    rcases Nat.eq_zero_or_pos (ridgeDeg 𝓕 G) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    obtain ⟨F, hF⟩ := card_pos.1 hpos
    rw [mem_filter] at hF
    obtain ⟨v, hvG⟩ : G.Nonempty := by
      rw [← card_pos]; have := hF.2.2; have := h𝓕 F hF.1; omega
    have := ridgeDeg_le_vdeg 𝓕 hvG
    have := hv v
    omega
  have hgt : t ≤ g := by omega
  have htf : t < f := by omega
  have h1g := gram_bound h𝓕 t ht htf.le
  -- `R = (k-1) f + g - k t ≥ 0`
  set Rr : ℝ := ((k : ℝ) - 1) * f + g - k * t with hRr
  have hRr0 : 0 ≤ Rr := by
    have : ((k * t : ℕ) : ℝ) ≤ (((k - 1) * f + g : ℕ) : ℝ) := by
      have : k * t ≤ (k - 1) * f + g := by
        have := Nat.mul_le_mul_left (k - 1) (show t + 1 ≤ f by omega)
        have : (k - 1) * (t + 1) + t = k * t + (k - 1) := by
          obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; ring
        omega
      exact_mod_cast this
    push_cast at this; rw [hk1] at this; rw [hRr]; linarith
  have hf0 : (0 : ℝ) < f := by
    have : 0 < f := by omega
    exact_mod_cast this
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hft : (t : ℝ) < f := by exact_mod_cast htf
  -- the argument of the square root is at most `Rr²`
  have harg : (t : ℝ) * (f - t) / f * (2 * adjPairs 𝓕) ≤ Rr ^ 2 := by
    rcases Nat.lt_or_ge f f1 with hff | hff
    · -- window: book peeling
      have hE := twoE_le_Ed hk n 𝓕 (f - K - 1) h𝓕 hdeg
      have hw := hwin f (Finset.mem_Ico.2 ⟨hfg, hff⟩)
      have hR' : ((((k - 1) * f + g - k * t : ℕ)) : ℝ) = Rr := by
        rw [Nat.cast_sub (by
          have : k * t ≤ (k - 1) * f + g := by
            have := Nat.mul_le_mul_left (k - 1) (show t + 1 ≤ f by omega)
            have : (k - 1) * (t + 1) + t = k * t + (k - 1) := by
              obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
              simp only [Nat.add_sub_cancel]; ring
            omega
          exact this)]
        push_cast; rw [hk1]
      have hw' : (t : ℝ) * (f - t) * (Ed n k f (f - K - 1) : ℝ) ≤ f * Rr ^ 2 := by
        have := (Nat.cast_le (α := ℝ)).2 hw
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hR',
          Nat.cast_sub htf.le] at this
        exact this
      have hE' : (2 * adjPairs 𝓕 : ℝ) ≤ Ed n k f (f - K - 1) := by exact_mod_cast hE
      have hx0 : (0 : ℝ) ≤ t * (f - t) := mul_nonneg ht0 (by linarith)
      rw [div_mul_eq_mul_div, div_le_iff₀ hf0]
      calc (t : ℝ) * (f - t) * (2 * adjPairs 𝓕) ≤ t * (f - t) * Ed n k f (f - K - 1) :=
            mul_le_mul_of_nonneg_left hE' hx0
        _ ≤ f * Rr ^ 2 := hw'
        _ = Rr ^ 2 * f := mul_comm _ _
    · -- tail: plain Gram bound
      have h2e := two_adjPairs_le 𝓕
      have hA' : (t : ℝ) < ((k : ℝ) - 1) ^ 2 := by
        have := (Nat.cast_lt (α := ℝ)).2 hA
        push_cast at this; rwa [hk1] at this
      have h0' : (t : ℝ) * (f1 - t) * (f1 - 1) ≤ (((k : ℝ) - 1) * f1 + (g - k * t)) ^ 2 := by
        have := (Int.cast_le (R := ℝ)).2 h0
        push_cast at this; linarith
      have h1' : (0 : ℝ) ≤ 2 * (((k : ℝ) - 1) ^ 2 - t) * f1 + 2 * ((k : ℝ) - 1) * (g - k * t) +
          t * (t + 1) := by
        have := (Int.cast_le (R := ℝ)).2 h1
        push_cast at this; linarith
      have hff' : (f1 : ℝ) ≤ f := by exact_mod_cast hff
      have htail := plain_tail hA' h0' h1' hff'
      have hx0 : (0 : ℝ) ≤ t * (f - t) / f := div_nonneg (mul_nonneg ht0 (by linarith)) hf0.le
      calc (t : ℝ) * (f - t) / f * (2 * adjPairs 𝓕) ≤ t * (f - t) / f * (f * (f - 1)) :=
            mul_le_mul_of_nonneg_left h2e hx0
        _ = t * (f - t) * (f - 1) := by field_simp
        _ ≤ (((k : ℝ) - 1) * f + (g - k * t)) ^ 2 := htail
        _ = Rr ^ 2 := by rw [hRr]; ring
  have hsq : √((t : ℝ) * (f - t) / f * (2 * adjPairs 𝓕)) ≤ Rr :=
    sqrt_le_of_le_sq hRr0 harg
  rw [hRr] at hsq
  linarith

/-- The hypothesis for the computer-assisted entries (Theorem B(d)): Conjecture B at `(k, t)`
for every complex, as established by the exhaustive enumeration of ridge-connected families
(certificate files `CertB34.lean`, `CertB46.lean`, … of the enumeration agent). -/
def EnumerationB (k t : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)), (∀ F ∈ 𝓕, #F = k) → BAt 𝓕 k t

/-! ### The analytic entries -/

/-- Conjecture B at `(k, t) = (4, 5)` (`g = 6`, window `f ∈ [7, 9)`, peeling depth 1). -/
theorem B_4_5 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 4) → BAt 𝓕 4 5 :=
  B_of_table 4 5 6 1 1 9 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (5, 6)` (`g = 7`, window `f ∈ [8, 9)`, peeling depth 1). -/
theorem B_5_6 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 5) → BAt 𝓕 5 6 :=
  B_of_table 5 6 7 1 1 9 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (6, 7)` (`g = 8`, window `f ∈ [9, 9)`, peeling depth 0). -/
theorem B_6_7 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 6) → BAt 𝓕 6 7 :=
  B_of_table 6 7 8 1 0 9 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (7, 8)` (`g = 9`, window `f ∈ [10, 10)`, peeling depth 0). -/
theorem B_7_8 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 7) → BAt 𝓕 7 8 :=
  B_of_table 7 8 9 1 0 10 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (7, 9)` (`g = 10`, window `f ∈ [11, 12)`, peeling depth 1). -/
theorem B_7_9 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 7) → BAt 𝓕 7 9 :=
  B_of_table 7 9 10 1 1 12 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (8, 9)` (`g = 10`, window `f ∈ [11, 11)`, peeling depth 0). -/
theorem B_8_9 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 8) → BAt 𝓕 8 9 :=
  B_of_table 8 9 10 1 0 11 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (8, 10)` (`g = 11`, window `f ∈ [12, 12)`, peeling depth 0). -/
theorem B_8_10 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 8) → BAt 𝓕 8 10 :=
  B_of_table 8 10 11 1 0 12 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (8, 11)` (`g = 12`, window `f ∈ [13, 14)`, peeling depth 2). -/
theorem B_8_11 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 8) → BAt 𝓕 8 11 :=
  B_of_table 8 11 12 1 2 14 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (9, 10)` (`g = 11`, window `f ∈ [12, 12)`, peeling depth 0). -/
theorem B_9_10 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 9) → BAt 𝓕 9 10 :=
  B_of_table 9 10 11 1 0 12 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (9, 11)` (`g = 12`, window `f ∈ [13, 13)`, peeling depth 0). -/
theorem B_9_11 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 9) → BAt 𝓕 9 11 :=
  B_of_table 9 11 12 1 0 13 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (9, 12)` (`g = 13`, window `f ∈ [14, 15)`, peeling depth 1). -/
theorem B_9_12 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 9) → BAt 𝓕 9 12 :=
  B_of_table 9 12 13 1 1 15 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (10, 11)` (`g = 12`, window `f ∈ [13, 13)`, peeling depth 0). -/
theorem B_10_11 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 10) → BAt 𝓕 10 11 :=
  B_of_table 10 11 12 1 0 13 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (10, 12)` (`g = 13`, window `f ∈ [14, 14)`, peeling depth 0). -/
theorem B_10_12 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 10) → BAt 𝓕 10 12 :=
  B_of_table 10 12 13 1 0 14 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (10, 13)` (`g = 14`, window `f ∈ [15, 16)`, peeling depth 1). -/
theorem B_10_13 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 10) → BAt 𝓕 10 13 :=
  B_of_table 10 13 14 1 1 16 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (10, 14)` (`g = 15`, window `f ∈ [16, 17)`, peeling depth 2). -/
theorem B_10_14 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 10) → BAt 𝓕 10 14 :=
  B_of_table 10 14 15 1 2 17 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (11, 12)` (`g = 13`, window `f ∈ [14, 14)`, peeling depth 0). -/
theorem B_11_12 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 11) → BAt 𝓕 11 12 :=
  B_of_table 11 12 13 1 0 14 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (11, 13)` (`g = 14`, window `f ∈ [15, 15)`, peeling depth 0). -/
theorem B_11_13 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 11) → BAt 𝓕 11 13 :=
  B_of_table 11 13 14 1 0 15 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (11, 14)` (`g = 15`, window `f ∈ [16, 16)`, peeling depth 0). -/
theorem B_11_14 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 11) → BAt 𝓕 11 14 :=
  B_of_table 11 14 15 1 0 16 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (11, 15)` (`g = 16`, window `f ∈ [17, 18)`, peeling depth 1). -/
theorem B_11_15 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 11) → BAt 𝓕 11 15 :=
  B_of_table 11 15 16 1 1 18 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (12, 13)` (`g = 14`, window `f ∈ [15, 15)`, peeling depth 0). -/
theorem B_12_13 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 12) → BAt 𝓕 12 13 :=
  B_of_table 12 13 14 1 0 15 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (12, 14)` (`g = 15`, window `f ∈ [16, 16)`, peeling depth 0). -/
theorem B_12_14 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 12) → BAt 𝓕 12 14 :=
  B_of_table 12 14 15 1 0 16 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (12, 15)` (`g = 16`, window `f ∈ [17, 17)`, peeling depth 0). -/
theorem B_12_15 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 12) → BAt 𝓕 12 15 :=
  B_of_table 12 15 16 1 0 17 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (12, 16)` (`g = 17`, window `f ∈ [18, 19)`, peeling depth 1). -/
theorem B_12_16 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 12) → BAt 𝓕 12 16 :=
  B_of_table 12 16 17 1 1 19 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (12, 17)` (`g = 18`, window `f ∈ [19, 20)`, peeling depth 2). -/
theorem B_12_17 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 12) → BAt 𝓕 12 17 :=
  B_of_table 12 17 18 1 2 20 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (13, 14)` (`g = 15`, window `f ∈ [16, 16)`, peeling depth 0). -/
theorem B_13_14 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 13) → BAt 𝓕 13 14 :=
  B_of_table 13 14 15 1 0 16 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (13, 15)` (`g = 16`, window `f ∈ [17, 17)`, peeling depth 0). -/
theorem B_13_15 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 13) → BAt 𝓕 13 15 :=
  B_of_table 13 15 16 1 0 17 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (13, 16)` (`g = 17`, window `f ∈ [18, 18)`, peeling depth 0). -/
theorem B_13_16 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 13) → BAt 𝓕 13 16 :=
  B_of_table 13 16 17 1 0 18 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (13, 17)` (`g = 18`, window `f ∈ [19, 19)`, peeling depth 0). -/
theorem B_13_17 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 13) → BAt 𝓕 13 17 :=
  B_of_table 13 17 18 1 0 19 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (13, 18)` (`g = 19`, window `f ∈ [20, 21)`, peeling depth 1). -/
theorem B_13_18 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 13) → BAt 𝓕 13 18 :=
  B_of_table 13 18 19 1 1 21 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (14, 15)` (`g = 16`, window `f ∈ [17, 17)`, peeling depth 0). -/
theorem B_14_15 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 14) → BAt 𝓕 14 15 :=
  B_of_table 14 15 16 1 0 17 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (14, 16)` (`g = 17`, window `f ∈ [18, 18)`, peeling depth 0). -/
theorem B_14_16 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 14) → BAt 𝓕 14 16 :=
  B_of_table 14 16 17 1 0 18 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (14, 17)` (`g = 18`, window `f ∈ [19, 19)`, peeling depth 0). -/
theorem B_14_17 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 14) → BAt 𝓕 14 17 :=
  B_of_table 14 17 18 1 0 19 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (14, 18)` (`g = 19`, window `f ∈ [20, 20)`, peeling depth 0). -/
theorem B_14_18 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 14) → BAt 𝓕 14 18 :=
  B_of_table 14 18 19 1 0 20 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (14, 19)` (`g = 20`, window `f ∈ [21, 22)`, peeling depth 1). -/
theorem B_14_19 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 14) → BAt 𝓕 14 19 :=
  B_of_table 14 19 20 1 1 22 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (14, 20)` (`g = 21`, window `f ∈ [22, 23)`, peeling depth 2). -/
theorem B_14_20 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 14) → BAt 𝓕 14 20 :=
  B_of_table 14 20 21 1 2 23 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (15, 16)` (`g = 17`, window `f ∈ [18, 18)`, peeling depth 0). -/
theorem B_15_16 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 15) → BAt 𝓕 15 16 :=
  B_of_table 15 16 17 1 0 18 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (15, 17)` (`g = 18`, window `f ∈ [19, 19)`, peeling depth 0). -/
theorem B_15_17 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 15) → BAt 𝓕 15 17 :=
  B_of_table 15 17 18 1 0 19 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (15, 18)` (`g = 19`, window `f ∈ [20, 20)`, peeling depth 0). -/
theorem B_15_18 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 15) → BAt 𝓕 15 18 :=
  B_of_table 15 18 19 1 0 20 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (15, 19)` (`g = 20`, window `f ∈ [21, 21)`, peeling depth 0). -/
theorem B_15_19 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 15) → BAt 𝓕 15 19 :=
  B_of_table 15 19 20 1 0 21 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (15, 20)` (`g = 21`, window `f ∈ [22, 22)`, peeling depth 0). -/
theorem B_15_20 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 15) → BAt 𝓕 15 20 :=
  B_of_table 15 20 21 1 0 22 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-- Conjecture B at `(k, t) = (15, 21)` (`g = 22`, window `f ∈ [23, 24)`, peeling depth 2). -/
theorem B_15_21 : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
    (∀ F ∈ 𝓕, #F = 15) → BAt 𝓕 15 21 :=
  B_of_table 15 21 22 1 2 24 (by norm_num) (by decide) rfl (by decide) (by norm_num)
    (by norm_num) (by norm_num)

/-! ### The table -/

/-- `T'(k)` (note 10 §5): the analytic range. -/
def Tan : ℕ → ℕ
  | 3 => 3
  | 4 => 5
  | 5 => 6
  | 6 => 7
  | 7 => 9
  | 8 => 11
  | 9 => 12
  | 10 => 14
  | 11 => 15
  | 12 => 17
  | 13 => 18
  | 14 => 20
  | 15 => 21
  | _ => 0

/-- `T(k)` (paper, Table `tab:T`). -/
def Ttab : ℕ → ℕ
  | 3 => 4
  | 4 => 7
  | 5 => 8
  | 6 => 9
  | 7 => 10
  | 8 => 11
  | 9 => 12
  | 10 => 14
  | 11 => 15
  | 12 => 17
  | 13 => 18
  | 14 => 20
  | 15 => 21
  | _ => 0

/-- **Conjecture B for `t ≤ T'(k)`, `3 ≤ k ≤ 15`** (no hypotheses). -/
theorem B_table_analytic {k t : ℕ} (hk3 : 3 ≤ k) (hk : k ≤ 15) (ht : t ≤ Tan k) :
    ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
      (∀ F ∈ 𝓕, #F = k) → BAt 𝓕 k t := by
  intro V _ _ 𝓕 h𝓕
  rcases le_or_gt t k with htk | htk
  · exact B_le_k h𝓕 hk3 htk
  interval_cases k <;> simp only [Tan] at ht <;> interval_cases t <;>
    first | exact B_4_5 V 𝓕 h𝓕 | exact B_5_6 V 𝓕 h𝓕 | exact B_6_7 V 𝓕 h𝓕 | exact B_7_8 V 𝓕 h𝓕 | exact B_7_9 V 𝓕 h𝓕 | exact B_8_9 V 𝓕 h𝓕 | exact B_8_10 V 𝓕 h𝓕 | exact B_8_11 V 𝓕 h𝓕 | exact B_9_10 V 𝓕 h𝓕 | exact B_9_11 V 𝓕 h𝓕 | exact B_9_12 V 𝓕 h𝓕 | exact B_10_11 V 𝓕 h𝓕 | exact B_10_12 V 𝓕 h𝓕 | exact B_10_13 V 𝓕 h𝓕 | exact B_10_14 V 𝓕 h𝓕 | exact B_11_12 V 𝓕 h𝓕 | exact B_11_13 V 𝓕 h𝓕 | exact B_11_14 V 𝓕 h𝓕 | exact B_11_15 V 𝓕 h𝓕 | exact B_12_13 V 𝓕 h𝓕 | exact B_12_14 V 𝓕 h𝓕 | exact B_12_15 V 𝓕 h𝓕 | exact B_12_16 V 𝓕 h𝓕 | exact B_12_17 V 𝓕 h𝓕 | exact B_13_14 V 𝓕 h𝓕 | exact B_13_15 V 𝓕 h𝓕 | exact B_13_16 V 𝓕 h𝓕 | exact B_13_17 V 𝓕 h𝓕 | exact B_13_18 V 𝓕 h𝓕 | exact B_14_15 V 𝓕 h𝓕 | exact B_14_16 V 𝓕 h𝓕 | exact B_14_17 V 𝓕 h𝓕 | exact B_14_18 V 𝓕 h𝓕 | exact B_14_19 V 𝓕 h𝓕 | exact B_14_20 V 𝓕 h𝓕 | exact B_15_16 V 𝓕 h𝓕 | exact B_15_17 V 𝓕 h𝓕 | exact B_15_18 V 𝓕 h𝓕 | exact B_15_19 V 𝓕 h𝓕 | exact B_15_20 V 𝓕 h𝓕 | exact B_15_21 V 𝓕 h𝓕

/-- **Table `tab:T`: Conjecture B for `t ≤ T(k)`, `3 ≤ k ≤ 15`**, assuming the eight
computer-assisted cases of Theorem B(d) (`EnumerationB`). -/
theorem B_table (henum : EnumerationB 3 4 ∧ EnumerationB 4 6 ∧ EnumerationB 4 7 ∧
      EnumerationB 5 7 ∧ EnumerationB 5 8 ∧ EnumerationB 6 8 ∧ EnumerationB 6 9 ∧
      EnumerationB 7 10)
    {k t : ℕ} (hk3 : 3 ≤ k) (hk : k ≤ 15) (ht : t ≤ Ttab k) :
    ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
      (∀ F ∈ 𝓕, #F = k) → BAt 𝓕 k t := by
  obtain ⟨e34, e46, e47, e57, e58, e68, e69, e710⟩ := henum
  intro V _ _ 𝓕 h𝓕
  rcases le_or_gt t k with htk | htk
  · exact B_le_k h𝓕 hk3 htk
  interval_cases k <;> simp only [Ttab] at ht <;> interval_cases t <;>
    first | exact e34 V 𝓕 h𝓕 | exact e46 V 𝓕 h𝓕 | exact e47 V 𝓕 h𝓕 | exact e57 V 𝓕 h𝓕 | exact e58 V 𝓕 h𝓕 | exact e68 V 𝓕 h𝓕 | exact e69 V 𝓕 h𝓕 | exact e710 V 𝓕 h𝓕 | exact B_4_5 V 𝓕 h𝓕 | exact B_5_6 V 𝓕 h𝓕 | exact B_6_7 V 𝓕 h𝓕 | exact B_7_8 V 𝓕 h𝓕 | exact B_7_9 V 𝓕 h𝓕 | exact B_8_9 V 𝓕 h𝓕 | exact B_8_10 V 𝓕 h𝓕 | exact B_8_11 V 𝓕 h𝓕 | exact B_9_10 V 𝓕 h𝓕 | exact B_9_11 V 𝓕 h𝓕 | exact B_9_12 V 𝓕 h𝓕 | exact B_10_11 V 𝓕 h𝓕 | exact B_10_12 V 𝓕 h𝓕 | exact B_10_13 V 𝓕 h𝓕 | exact B_10_14 V 𝓕 h𝓕 | exact B_11_12 V 𝓕 h𝓕 | exact B_11_13 V 𝓕 h𝓕 | exact B_11_14 V 𝓕 h𝓕 | exact B_11_15 V 𝓕 h𝓕 | exact B_12_13 V 𝓕 h𝓕 | exact B_12_14 V 𝓕 h𝓕 | exact B_12_15 V 𝓕 h𝓕 | exact B_12_16 V 𝓕 h𝓕 | exact B_12_17 V 𝓕 h𝓕 | exact B_13_14 V 𝓕 h𝓕 | exact B_13_15 V 𝓕 h𝓕 | exact B_13_16 V 𝓕 h𝓕 | exact B_13_17 V 𝓕 h𝓕 | exact B_13_18 V 𝓕 h𝓕 | exact B_14_15 V 𝓕 h𝓕 | exact B_14_16 V 𝓕 h𝓕 | exact B_14_17 V 𝓕 h𝓕 | exact B_14_18 V 𝓕 h𝓕 | exact B_14_19 V 𝓕 h𝓕 | exact B_14_20 V 𝓕 h𝓕 | exact B_15_16 V 𝓕 h𝓕 | exact B_15_17 V 𝓕 h𝓕 | exact B_15_18 V 𝓕 h𝓕 | exact B_15_19 V 𝓕 h𝓕 | exact B_15_20 V 𝓕 h𝓕 | exact B_15_21 V 𝓕 h𝓕

end Simplicial
