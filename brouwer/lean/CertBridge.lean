import CertMain
import CertMB47
import CertMB69
import CertMB710
import ConjBTable
import Lew

/-!
# Bridge: from the kernel-checked enumerations to `EnumerationB` and `LewSmallCheck`

* `E2s_eq_two_adjPairs`: `E2s X = 2 e(X)` for families of `k`-sets.
* `rc_or_split`: a nonempty family of `k`-sets is ridge-connected (`RC`) or splits into two
  nonempty parts without a common `(k-1)`-face (this is all of "listable through shared ridges ⇔
  connected" that is needed).
* `St_union_gen`: `S_t(X ∪ X') ≤ c f + φ(t)` from the same bounds for `X`, `X'` at all `a ≤ t`,
  for any superadditive `φ` (generalizes `B_union`; gives unions for Lew's inequality).
* `lew_small_of_rc`, `lewSmallCheck_3_5`, `lewSmallCheck_4_7`.
* `B_of_E`, `B_of_enum`: Conjecture B at `(k,t)` from certificates for the ridge-connected
  families in the window with many adjacent pairs, the Gram bound with the actual `e` below the
  threshold, book peeling and the plain tail.
-/

open Finset Matrix
open scoped FinsetFamily

namespace Simplicial

open Cert

variable {V : Type} [Fintype V] [LinearOrder V]

/-! ### `E2s = 2e` -/

lemma gramF_sq_of_ne {F F' : Finset V} (hc : #F = #F') (hne : F ≠ F') :
    ((gramF F F' : ℤ) : ℝ) ^ 2 = if #(F \ F') = 1 then 1 else 0 := by
  unfold gramF
  have h0 : #(F \ F') ≠ 0 := by
    intro h0
    apply hne
    have hsub : F ⊆ F' := by rw [← sdiff_eq_empty_iff_subset, ← card_eq_zero]; exact h0
    exact eq_of_subset_of_card_le hsub hc.ge
  rw [if_neg h0]
  split_ifs with h1
  · push_cast; rw [← pow_mul, mul_comm, pow_mul]; simp
  · simp

theorem E2s_eq_two_adjPairs {X : Finset (Finset V)} {k : ℕ} (hX : ∀ F ∈ X, #F = k) :
    E2s X = 2 * adjPairs X := by
  have h : (E2s X : ℝ) = 2 * (adjPairs X : ℝ) := by
    rw [← offdiag_gram_sq]
    unfold E2s adjS
    push_cast
    refine sum_congr rfl fun F hF => ?_
    rw [natCast_card_filter, ← sum_erase_add _ _ hF, if_neg (by simp), add_zero]
    refine sum_congr rfl fun F' hF' => ?_
    have hF'X := mem_of_mem_erase hF'
    rw [gram_of_mem hF hF'X, sum_bdry_mul F F' ((hX F hF).trans (hX F' hF'X).symm),
      gramF_sq_of_ne ((hX F hF).trans (hX F' hF'X).symm) (ne_of_mem_erase hF').symm]
  exact_mod_cast h

/-! ### Ridge-connected or split -/

theorem rc_or_split {X : Finset (Finset V)} {k : ℕ} (hX : ∀ F ∈ X, #F = k) (hne : X.Nonempty) :
    RC k X ∨ ∃ X₁ X₂ : Finset (Finset V), X₁ ∪ X₂ = X ∧ #X₁ < #X ∧ #X₂ < #X ∧
      (∀ F ∈ X₁, #F = k) ∧ (∀ F ∈ X₂, #F = k) ∧ ∀ G ∈ ∂ X₁, G ∉ ∂ X₂ := by
  classical
  obtain ⟨F₀, hF₀⟩ := hne
  set S := X.powerset.filter (fun Y => RC k Y) with hS
  have hSne : S.Nonempty := ⟨{F₀}, mem_filter.2 ⟨by simpa using hF₀, RC.single F₀ (hX F₀ hF₀)⟩⟩
  obtain ⟨Y, hY, hmax⟩ := exists_max_image S card hSne
  obtain ⟨hYX, hYrc⟩ := mem_filter.1 hY
  rw [mem_powerset] at hYX
  by_cases hYeq : Y = X
  · exact Or.inl (hYeq ▸ hYrc)
  right
  have hnoadj : ∀ F' ∈ X \ Y, ∀ F ∈ Y, #(F' \ F) ≠ 1 := by
    intro F' hF' F hF h1
    have hF'Y := (mem_sdiff.1 hF').2
    have hrc := RC.step Y F' hYrc hF'Y (hX F' (mem_sdiff.1 hF').1) ⟨F, hF, h1⟩
    have hmem : insert F' Y ∈ S := mem_filter.2 ⟨mem_powerset.2 (insert_subset
      (mem_sdiff.1 hF').1 hYX), hrc⟩
    have := hmax _ hmem
    rw [card_insert_of_notMem hF'Y] at this
    omega
  have hYne : Y.Nonempty := hYrc.nonempty
  have hssub : Y ⊂ X := ssubset_of_subset_of_ne hYX hYeq
  have hdne : (X \ Y).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
    exact fun h => hYeq (subset_antisymm hYX h)
  refine ⟨Y, X \ Y, union_sdiff_of_subset hYX, card_lt_card hssub, ?_, fun F hF => hX F (hYX hF),
    fun F hF => hX F (mem_sdiff.1 hF).1, ?_⟩
  · apply card_lt_card
    refine ssubset_of_subset_of_ne sdiff_subset fun h => ?_
    obtain ⟨F, hF⟩ := hYne
    have : F ∈ X \ Y := by rw [h]; exact hYX hF
    exact (mem_sdiff.1 this).2 hF
  · intro G hG hG'
    rw [mem_shadow_iff] at hG hG'
    obtain ⟨F, hF, a, ha, rfl⟩ := hG
    obtain ⟨F', hF', b, hb, hFF⟩ := hG'
    have hne : F' ≠ F := fun h => (mem_sdiff.1 hF').2 (h ▸ hF)
    have hsub : F' \ F ⊆ {b} := by
      intro y hy
      rw [mem_sdiff] at hy
      rw [mem_singleton]
      by_contra hyb
      have : y ∈ F'.erase b := mem_erase.2 ⟨hyb, hy.1⟩
      rw [hFF] at this
      exact hy.2 (mem_of_mem_erase this)
    have hc : #F' = #F := (hX F' (mem_sdiff.1 hF').1).trans (hX F (hYX hF)).symm
    have h1 : #(F' \ F) ≠ 0 := by
      intro h0
      apply hne
      have : F' ⊆ F := by rw [← sdiff_eq_empty_iff_subset, ← card_eq_zero]; exact h0
      exact eq_of_subset_of_card_le this hc.ge
    have h2 := card_le_card hsub
    rw [card_singleton] at h2
    exact hnoadj F' hF' F hF (by omega)

/-! ### Unions -/

theorem St_union_gen {k : ℕ} (hk : 1 ≤ k) (c : ℝ) (φ : ℕ → ℝ) (hφ : ∀ a b, φ a + φ b ≤ φ (a + b))
    {X X' : Finset (Finset V)} (hX : ∀ F ∈ X, #F = k)
    (hdisj : ∀ G ∈ ∂ X, G ∉ ∂ X') (t : ℕ)
    (hBX : ∀ a ≤ t, ∀ ha : a ≤ Fintype.card (Finset V), St X a ha ≤ c * #X + φ a)
    (hBX' : ∀ a ≤ t, ∀ ha : a ≤ Fintype.card (Finset V), St X' a ha ≤ c * #X' + φ a) :
    ∀ ht : t ≤ Fintype.card (Finset V), St (X ∪ X') t ht ≤ c * #(X ∪ X') + φ t := by
  intro ht
  have hXX : Disjoint X X' := by
    rw [disjoint_left]
    intro F hF hF'
    obtain ⟨x, hx⟩ : F.Nonempty := by rw [← card_pos, hX F hF]; omega
    exact hdisj _ (erase_mem_shadow hF hx) (erase_mem_shadow hF' hx)
  have hL : laplacian (X ∪ X') = laplacian X + laplacian X' := by
    rw [laplacian_eq_sum, laplacian_eq_sum, laplacian_eq_sum, sum_union hXX]
  set E : Matrix (Finset V) (Finset V) ℝ := diagonal fun G => if G ∈ ∂ X then 1 else 0 with hE
  set E' : Matrix (Finset V) (Finset V) ℝ :=
    diagonal fun G => if G ∉ ∂ X then 1 else 0 with hE'
  obtain ⟨hEs, hEi⟩ := diag01_props (ι := Finset V) (· ∈ ∂ X)
  obtain ⟨hE's, hE'i⟩ := diag01_props (ι := Finset V) (· ∉ ∂ X)
  have hEE' : E + E' = 1 := by
    ext G G'
    rw [hE, hE', Matrix.add_apply, diagonal_apply, diagonal_apply]
    by_cases h1 : G = G'
    · subst h1; rw [one_apply_eq]; by_cases h2 : G ∈ ∂ X <;> simp [h2]
    · rw [one_apply_ne h1]; simp [h1]
  have hLX : E * laplacian X * E = laplacian X :=
    diag01_conj (· ∈ ∂ X) _ fun G G' h => laplacian_support X h
  have hLX' : E' * laplacian X' * E' = laplacian X' :=
    diag01_conj (· ∉ ∂ X) _ fun G G' h => by
      obtain ⟨h1, h2⟩ := laplacian_support X' h
      exact ⟨fun h => hdisj G h h1, fun h => hdisj G' h h2⟩
  have hcard : ((#(X ∪ X') : ℕ) : ℝ) = #X + #X' := by
    rw [card_union_of_disjoint hXX]; push_cast; rfl
  unfold St
  refine sum_eigenvalues₀_le (laplacian_isHermitian (X ∪ X')) t ht _ fun R hRs hRi hRt => ?_
  rw [hL, Matrix.mul_add, trace_add, hcard]
  have hK1 : (R * laplacian X).trace = (E * R * E * laplacian X).trace := by
    conv_lhs => rw [← hLX]
    rw [show R * (E * laplacian X * E) = (R * E * laplacian X) * E by
        simp only [Matrix.mul_assoc], trace_mul_comm,
      show E * (R * E * laplacian X) = E * R * E * laplacian X by simp only [Matrix.mul_assoc]]
  have hK2 : (R * laplacian X').trace = (E' * R * E' * laplacian X').trace := by
    conv_lhs => rw [← hLX']
    rw [show R * (E' * laplacian X' * E') = (R * E' * laplacian X') * E' by
        simp only [Matrix.mul_assoc], trace_mul_comm,
      show E' * (R * E' * laplacian X') = E' * R * E' * laplacian X' by
        simp only [Matrix.mul_assoc]]
  rw [hK1, hK2]
  obtain ⟨hK10, hK11, hα0⟩ := conj_proj_contraction hEs hEi hRs hRi
  obtain ⟨hK20, hK21, hβ0⟩ := conj_proj_contraction hE's hE'i hRs hRi
  have hsumtr : (E * R * E).trace + (E' * R * E').trace = t := by
    have h1 : (E * R * E).trace = (E * R).trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hEi]
    have h2 : (E' * R * E').trace = (E' * R).trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hE'i]
    rw [h1, h2, ← trace_add, ← Matrix.add_mul, hEE', Matrix.one_mul, hRt]
  set α := (E * R * E).trace with hα
  set u := ⌊α⌋₊ with hu
  have hu1 : (u : ℝ) ≤ α := Nat.floor_le hα0
  have hu2 : α < u + 1 := Nat.lt_floor_add_one α
  have hαt : α ≤ t := by linarith
  have hut : u ≤ t := by exact_mod_cast hu1.trans hαt
  have hgsup : ∀ a b, a + b = t → φ a + φ b ≤ φ t := fun a b hab => hab ▸ hφ a b
  set f : ℝ := (#X : ℝ)
  set f' : ℝ := (#X' : ℝ)
  rcases eq_or_lt_of_le hu1 with hs | hs
  · -- `α = u` is an integer
    have hK2t : (E' * R * E').trace = ((t - u : ℕ) : ℝ) := by
      rw [Nat.cast_sub hut]; linarith
    have hK1t : (E * R * E).trace = u := hs.symm
    have h1 := trace_mul_le_topSum0 (laplacian_isHermitian X) _ hK10 hK11 u (hut.trans ht) hK1t
    have h2 := trace_mul_le_topSum0 (laplacian_isHermitian X') _ hK20 hK21 (t - u)
      ((Nat.sub_le t u).trans ht) hK2t
    have b1 := hBX u hut (hut.trans ht)
    have b2 := hBX' (t - u) (Nat.sub_le t u) ((Nat.sub_le t u).trans ht)
    have hg := hgsup u (t - u) (by omega)
    unfold St at b1 b2
    linarith
  · -- fractional case `u < α < u + 1`
    set s := α - u with hsdef
    have hs0 : 0 < s := by linarith
    have hs1 : s < 1 := by linarith
    have hut' : u < t := by
      have : (u : ℝ) < t := lt_of_lt_of_le hs hαt
      exact_mod_cast this
    have hu_lt : u < Fintype.card (Finset V) := lt_of_lt_of_le hut' ht
    set u' := t - u - 1 with hu'
    have hu'_lt : u' < Fintype.card (Finset V) := by omega
    have hK1t : (E * R * E).trace = u + s := by rw [hsdef]; ring
    have hK2t : (E' * R * E').trace = u' + (1 - s) := by
      have : ((t - u - 1 : ℕ) : ℝ) = t - u - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hut]; ring
      rw [hu', this]; linarith
    have h1 := trace_mul_le_frac (laplacian_isHermitian X) _ hK10 hK11 u hu_lt s hK1t
    have h2 := trace_mul_le_frac (laplacian_isHermitian X') _ hK20 hK21 u' hu'_lt (1 - s) hK2t
    have b1 := hBX u hut hu_lt.le
    have b1' := hBX (u + 1) (by omega) hu_lt
    have b2 := hBX' u' (by omega) hu'_lt.le
    have b2' := hBX' (u' + 1) (by omega) hu'_lt
    unfold St at b1 b1' b2 b2'
    rw [topSum_succ] at b1' b2'
    have hg1 := hgsup u (u' + 1) (by omega)
    have hg2 := hgsup (u + 1) u' (by omega)
    set S1 := ∑ i : Fin u, (laplacian_isHermitian X).eigenvalues₀ (Fin.castLE hu_lt.le i)
    set l1 := (laplacian_isHermitian X).eigenvalues₀ ⟨u, hu_lt⟩
    set S2 := ∑ i : Fin u', (laplacian_isHermitian X').eigenvalues₀ (Fin.castLE hu'_lt.le i)
    set l2 := (laplacian_isHermitian X').eigenvalues₀ ⟨u', hu'_lt⟩
    have p1 := mul_le_mul_of_nonneg_left b1 (by linarith : (0 : ℝ) ≤ 1 - s)
    have p2 := mul_le_mul_of_nonneg_left b1' hs0.le
    have p3 := mul_le_mul_of_nonneg_left b2 hs0.le
    have p4 := mul_le_mul_of_nonneg_left b2' (by linarith : (0 : ℝ) ≤ 1 - s)
    have p5 := mul_le_mul_of_nonneg_left hg1 (by linarith : (0 : ℝ) ≤ 1 - s)
    have p6 := mul_le_mul_of_nonneg_left hg2 hs0.le
    nlinarith



/-! ### Lew at `t = 2` from the ridge-connected case -/

theorem lew_small_of_rc {k fmax : ℕ} (hk : 1 ≤ k)
    (hcert : ∀ (V : Type) [Fintype V] [LinearOrder V] (X : Finset (Finset V)), RC k X →
      #X ≤ fmax → LewAt X k 2) :
    ∀ (V : Type) [Fintype V] [LinearOrder V] (Y : Finset (Finset V)), (∀ F ∈ Y, #F = k) →
      #Y ≤ fmax → LewAt Y k 2 := by
  intro V _ _ Y
  suffices H : ∀ N, ∀ Y : Finset (Finset V), #Y = N → (∀ F ∈ Y, #F = k) → #Y ≤ fmax →
      LewAt Y k 2 from H _ Y rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro Y hN hY hf
  rcases Y.eq_empty_or_nonempty with h0 | hne
  · exact lew_of_card_le hY hk (by rw [h0]; simp)
  rcases rc_or_split hY hne with hrc | ⟨X₁, X₂, hU, h1, h2, hX₁, hX₂, hdisj⟩
  · exact hcert V Y hrc hf
  have hφ : ∀ a b, ((a.choose 2 : ℕ) : ℝ) + ((k : ℝ) - 1) * a + (((b.choose 2 : ℕ) : ℝ) +
      ((k : ℝ) - 1) * b) ≤ (((a + b).choose 2 : ℕ) : ℝ) + ((k : ℝ) - 1) * (a + b : ℕ) := by
    intro a b
    rw [choose_two_add']
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  have hpart : ∀ Z : Finset (Finset V), (∀ F ∈ Z, #F = k) → #Z < N → ∀ a ≤ 2,
      ∀ ha : a ≤ Fintype.card (Finset V),
        St Z a ha ≤ 1 * #Z + ((((a.choose 2 : ℕ) : ℝ)) + ((k : ℝ) - 1) * a) := by
    intro Z hZ hZN a ha hu
    have hL : LewAt Z k a := by
      interval_cases a
      · exact lew_zero
      · exact lew_one hZ hk
      · exact ih #Z hZN Z rfl hZ (by omega)
    have := hL hu
    linarith
  intro hu
  have hb := St_union_gen hk 1 (fun u => ((u.choose 2 : ℕ) : ℝ) + ((k : ℝ) - 1) * u) hφ hX₁ hdisj 2
    (hpart X₁ hX₁ (by omega)) (hpart X₂ hX₂ (by omega)) hu
  rw [hU] at hb
  linarith

/-! ### Conjecture B from the certificates -/

/-- The analytic part of `B_of_table`, with the bound on `2e` left as a hypothesis. -/
theorem B_of_E (k t g K : ℕ) (hk : 2 ≤ k) (hg : Cascade.g k t = g) (hgK : g = t + K)
    {𝓕 : Finset (Finset V)} (h𝓕 : ∀ F ∈ 𝓕, #F = k)
    (hbnd : g + 1 ≤ #𝓕 → (∀ G, ridgeDeg 𝓕 G ≤ #𝓕 - K - 1) →
      (t : ℝ) * (#𝓕 - t) * (2 * adjPairs 𝓕) ≤ #𝓕 * (((k : ℝ) - 1) * #𝓕 + g - k * t) ^ 2) :
    BAt 𝓕 k t := by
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

  have harg : (t : ℝ) * (f - t) / f * (2 * adjPairs 𝓕) ≤ Rr ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hf0]
    have := hbnd (by omega) hdeg
    rw [hRr]; linarith
  have hsq : √((t : ℝ) * (f - t) / f * (2 * adjPairs 𝓕)) ≤ Rr :=
    sqrt_le_of_le_sq hRr0 harg
  rw [hRr] at hsq
  linarith

/-- the largest `2e` that the Gram bound has to handle at `f` -/
def Emax (n k K : ℕ) (enum : ℕ → Bool) (emin : ℕ → ℕ) (f : ℕ) : ℕ :=
  if enum f then min (min (Ed n k f (f - K - 1)) (f * (f - 1))) (2 * (emin f - 1))
  else min (Ed n k f (f - K - 1)) (f * (f - 1))

theorem B_of_enum (k t g K n f1 : ℕ) (hk : 2 ≤ k) (hg : Cascade.g k t = g) (hgK : g = t + K)
    (enum : ℕ → Bool) (emin : ℕ → ℕ)
    (hlow : ∀ a < t, ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
      (∀ F ∈ 𝓕, #F = k) → BAt 𝓕 k a)
    (hcert : ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)), RC k 𝓕 →
      enum #𝓕 = true → 2 * emin #𝓕 ≤ E2s 𝓕 → BAt 𝓕 k t)
    (hwin : ∀ f ∈ Finset.Ico (g + 1) f1,
      t * (f - t) * Emax n k K enum emin f ≤ f * ((k - 1) * f + g - k * t) ^ 2)
    (htail : ∀ f : ℕ, f1 ≤ f → ∀ E : ℕ, E ≤ Ed n k f (f - K - 1) → E ≤ f * (f - 1) →
      (t : ℝ) * (f - t) * E ≤ f * (((k : ℝ) - 1) * f + g - k * t) ^ 2) :
    ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
      (∀ F ∈ 𝓕, #F = k) → BAt 𝓕 k t := by
  intro V _ _ 𝓕
  suffices H : ∀ N, ∀ 𝓕 : Finset (Finset V), #𝓕 = N → (∀ F ∈ 𝓕, #F = k) → BAt 𝓕 k t from
    H _ 𝓕 rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro 𝓕 hN h𝓕
  by_cases hc : enum #𝓕 = true ∧ 2 * emin #𝓕 ≤ E2s 𝓕
  · rcases 𝓕.eq_empty_or_nonempty with h0 | hne
    · exact B_of_card_le h𝓕 (by omega) t (by rw [h0]; simp)
    rcases rc_or_split h𝓕 hne with hrc | ⟨X₁, X₂, hU, h1, h2, hX₁, hX₂, hdisj⟩
    · exact hcert V 𝓕 hrc hc.1 hc.2
    rw [← hU]
    have hB : ∀ Z : Finset (Finset V), (∀ F ∈ Z, #F = k) → #Z < N → ∀ a ≤ t, BAt Z k a := by
      intro Z hZ hZN a ha
      rcases lt_or_eq_of_le ha with hlt | rfl
      · exact hlow a hlt V Z hZ
      · exact ih #Z hZN Z rfl hZ
    exact B_union hk hX₁ hdisj t (hB X₁ hX₁ (by omega)) (hB X₂ hX₂ (by omega))
  · refine B_of_E k t g K hk hg hgK h𝓕 (fun hgf hdeg => ?_)
    have hE1 := twoE_le_Ed hk n 𝓕 _ h𝓕 hdeg
    have hE2 := two_adjPairs_le_nat 𝓕
    have hE3 : enum #𝓕 = true → adjPairs 𝓕 < emin #𝓕 := by
      intro he
      have h2e := E2s_eq_two_adjPairs h𝓕
      by_contra hlt
      exact hc ⟨he, by omega⟩
    rcases Nat.lt_or_ge #𝓕 f1 with hff | hff
    · have hw := hwin #𝓕 (Finset.mem_Ico.2 ⟨hgf, hff⟩)
      have hEm : 2 * adjPairs 𝓕 ≤ Emax n k K enum emin #𝓕 := by
        unfold Emax
        split_ifs with he
        · have := hE3 he
          exact le_min (le_min hE1 hE2) (by omega)
        · exact le_min hE1 hE2
      have hw2 : t * (#𝓕 - t) * (2 * adjPairs 𝓕) ≤ #𝓕 * ((k - 1) * #𝓕 + g - k * t) ^ 2 :=
        le_trans (Nat.mul_le_mul_left _ hEm) hw
      have htf : t < #𝓕 := by omega
      have hkt : k * t ≤ (k - 1) * #𝓕 + g := by
        have := Nat.mul_le_mul_left (k - 1) (show t + 1 ≤ #𝓕 by omega)
        have : (k - 1) * (t + 1) + t = k * t + (k - 1) := by
          obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; ring
        omega
      have := (Nat.cast_le (α := ℝ)).2 hw2
      push_cast [Nat.cast_sub htf.le, Nat.cast_sub hkt, Nat.cast_sub (show 1 ≤ k by omega)] at this
      linarith
    · have := htail #𝓕 hff (2 * adjPairs 𝓕) hE1 hE2
      push_cast at this
      linarith

/-- the plain tail of `B_of_table` in the form needed by `B_of_enum` -/
theorem tail_plain (k t g K n f1 : ℕ) (hk : 2 ≤ k) (ht1 : t ≤ f1) (hA : t < (k - 1) ^ 2)
    (h0 : (t : ℤ) * (f1 - t) * (f1 - 1) ≤ ((k - 1) * f1 + g - k * t) ^ 2)
    (h1 : (0 : ℤ) ≤ 2 * ((k - 1) ^ 2 - t) * f1 + 2 * (k - 1) * (g - k * t) + t * (t + 1)) :
    ∀ f : ℕ, f1 ≤ f → ∀ E : ℕ, E ≤ Ed n k f (f - K - 1) → E ≤ f * (f - 1) →
      (t : ℝ) * (f - t) * E ≤ f * (((k : ℝ) - 1) * f + g - k * t) ^ 2 := by
  intro f hf E _ hE2
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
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
  have hff' : (f1 : ℝ) ≤ f := by exact_mod_cast hf
  have htail := plain_tail hA' h0' h1' hff'
  have htf' : t ≤ f := by omega
  have htf : (t : ℝ) ≤ f := by exact_mod_cast htf'
  have hE' : (E : ℝ) ≤ f * (f - 1) := by
    rcases Nat.eq_zero_or_pos f with h | h
    · subst h; simp at hE2; subst hE2; simp
    · have : ((f * (f - 1) : ℕ) : ℝ) = f * ((f : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub h]; simp
      rw [← this]; exact_mod_cast hE2
  have hx0 : (0 : ℝ) ≤ t * (f - t) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  calc (t : ℝ) * (f - t) * E ≤ t * (f - t) * (f * (f - 1)) := mul_le_mul_of_nonneg_left hE' hx0
    _ = f * (t * (f - t) * (f - 1)) := by ring
    _ ≤ f * (((k : ℝ) - 1) * f + (g - k * t)) ^ 2 :=
        mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _)
    _ = f * (((k : ℝ) - 1) * f + g - k * t) ^ 2 := by ring

lemma foldr_max_le' (F : ℕ → ℕ) (B : ℕ) :
    ∀ l : List ℕ, (∀ x ∈ l, F x ≤ B) → l.foldr (fun d' m => max m (F d')) 0 ≤ B
  | [], _ => Nat.zero_le _
  | a :: l, h => by
    simp only [List.foldr]
    exact max_le (foldr_max_le' F B l fun x hx => h x (List.mem_cons_of_mem _ hx))
      (h a List.mem_cons_self)

/-- For `k = 3` and `f ≥ 9`, book peeling gives `2e ≤ f (f - 3)` (note 11, proof of Thm 3.2). -/
lemma Ed_34 (f : ℕ) (hf : 9 ≤ f) : Ed 1 3 f (f - 1 - 1) ≤ f * (f - 3) := by
  simp only [Ed]
  refine (min_le_right _ _).trans (foldr_max_le' _ _ _ fun d' hd' => ?_)
  rw [List.mem_range'] at hd'
  have h2 : 2 ≤ d' := by omega
  have h3 : d' + 2 ≤ f := by omega
  by_cases hc : 3 * (d' - 1) ≤ f - 3
  · refine (min_le_left _ _).trans ?_
    calc (d' - 1) * 3 * f = 3 * (d' - 1) * f := by ring
      _ ≤ (f - 3) * f := Nat.mul_le_mul_right _ hc
      _ = f * (f - 3) := by ring
  · refine (min_le_right _ _).trans ?_
    have hE0 : Ed 0 3 (f - d') d' ≤ (f - d') * (f - d' - 1) := min_le_left _ _
    refine (Nat.add_le_add_left hE0 _).trans ?_
    obtain ⟨m, rfl⟩ : ∃ m, f = d' + m := ⟨f - d', by omega⟩
    simp only [Nat.add_sub_cancel_left]
    have hm : 2 ≤ m := by omega
    have h2d : m < 2 * d' := by omega
    zify [show 1 ≤ d' by omega, show 1 ≤ m by omega, show 3 ≤ d' + m by omega]
    rcases Nat.lt_or_ge d' 4 with hd4 | hd4
    · omega
    · have h4 : (4 : ℤ) ≤ d' := by exact_mod_cast hd4
      have hm2 : (2 : ℤ) ≤ m := by exact_mod_cast hm
      have h9 : (9 : ℤ) ≤ d' + m := by exact_mod_cast (show 9 ≤ d' + m by omega)
      nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 hm2)]

theorem tail_34 : ∀ f : ℕ, 9 ≤ f → ∀ E : ℕ, E ≤ Ed 1 3 f (f - 1 - 1) → E ≤ f * (f - 1) →
    ((4 : ℕ) : ℝ) * (f - (4 : ℕ)) * E ≤ f * ((((3 : ℕ) : ℝ) - 1) * f + (5 : ℕ) - (3 : ℕ) * (4 : ℕ)) ^ 2 := by
  intro f hf E hE _
  have hb := hE.trans (Ed_34 f hf)
  have hb' : (E : ℝ) ≤ f * ((f : ℝ) - 3) := by
    have : ((f * (f - 3) : ℕ) : ℝ) = f * ((f : ℝ) - 3) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; simp
    rw [← this]; exact_mod_cast hb
  have hf' : (9 : ℝ) ≤ f := by exact_mod_cast hf
  push_cast
  have hx0 : (0 : ℝ) ≤ 4 * (f - 4) := by linarith
  calc (4 : ℝ) * (f - 4) * E ≤ 4 * (f - 4) * (f * (f - 3)) := mul_le_mul_of_nonneg_left hb' hx0
    _ ≤ f * ((3 - 1) * f + 5 - 3 * 4) ^ 2 := by nlinarith

/-! ### The eight computer-assisted cases of Theorem B(d) -/

def enumB34 (f : ℕ) : Bool := Nat.beq f 6 || Nat.beq f 7 || Nat.beq f 8
def eminB34 (f : ℕ) : ℕ := if f = 6 then 10 else if f = 7 then 15 else 21
theorem enumB_3_4 : EnumerationB 3 4 :=
  B_of_enum 3 4 5 1 1 9 (by norm_num) (by decide) rfl enumB34 eminB34
  (fun a ha V _ _ 𝓕 h𝓕 => by
    rcases Nat.lt_or_ge a (3 + 1) with h | h
    · exact B_le_k h𝓕 (by norm_num) (by omega)
    · omega
  )
  (fun V _ _ 𝓕 hrc he hE => by
    intro ht
    have hf : #𝓕 = 6 ∨ #𝓕 = 7 ∨ #𝓕 = 8 := by
      simp only [enumB34, Bool.or_eq_true, Nat.beq_eq] at he; omega
    have hc := Cert.cert_B34 𝓕 hrc (by
      rcases hf with h | h | h
      · exact Or.inl ⟨h, by simpa [h, eminB34] using hE⟩
      · exact Or.inr (Or.inl ⟨h, by simpa [h, eminB34] using hE⟩)
      · exact Or.inr (Or.inr (⟨h, by simpa [h, eminB34] using hE⟩))) ht
    have hg : Cascade.g 3 4 = 5 := by decide
    simp only [St, hg]; push_cast; push_cast at hc; linarith)
  (by decide +kernel)
  tail_34

def enumB46 (f : ℕ) : Bool := Nat.beq f 8 || Nat.beq f 9 || Nat.beq f 10
def eminB46 (f : ℕ) : ℕ := if f = 8 then 17 else if f = 9 then 26 else 36
theorem enumB_4_6 : EnumerationB 4 6 :=
  B_of_enum 4 6 7 1 1 14 (by norm_num) (by decide) rfl enumB46 eminB46
  (fun a ha V _ _ 𝓕 h𝓕 => by
    rcases Nat.lt_or_ge a (4 + 1) with h | h
    · exact B_le_k h𝓕 (by norm_num) (by omega)
    · interval_cases a <;> first | exact B_4_5 V 𝓕 h𝓕
  )
  (fun V _ _ 𝓕 hrc he hE => by
    intro ht
    have hf : #𝓕 = 8 ∨ #𝓕 = 9 ∨ #𝓕 = 10 := by
      simp only [enumB46, Bool.or_eq_true, Nat.beq_eq] at he; omega
    have hc := Cert.cert_B46 𝓕 hrc (by
      rcases hf with h | h | h
      · exact Or.inl ⟨h, by simpa [h, eminB46] using hE⟩
      · exact Or.inr (Or.inl ⟨h, by simpa [h, eminB46] using hE⟩)
      · exact Or.inr (Or.inr (⟨h, by simpa [h, eminB46] using hE⟩))) ht
    have hg : Cascade.g 4 6 = 7 := by decide
    simp only [St, hg]; push_cast; push_cast at hc; linarith)
  (by decide +kernel)
  (tail_plain 4 6 7 1 1 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

def enumB47 (f : ℕ) : Bool := Nat.beq f 10 || Nat.beq f 11 || Nat.beq f 12
def eminB47 (f : ℕ) : ℕ := if f = 10 then 29 else if f = 11 then 39 else 50
theorem enumB_4_7 : EnumerationB 4 7 :=
  B_of_enum 4 7 9 2 1 22 (by norm_num) (by decide) rfl enumB47 eminB47
  (fun a ha V _ _ 𝓕 h𝓕 => by
    rcases Nat.lt_or_ge a (4 + 1) with h | h
    · exact B_le_k h𝓕 (by norm_num) (by omega)
    · interval_cases a <;> first | exact B_4_5 V 𝓕 h𝓕 | exact enumB_4_6 V 𝓕 h𝓕
  )
  (fun V _ _ 𝓕 hrc he hE => by
    intro ht
    have hf : #𝓕 = 10 ∨ #𝓕 = 11 ∨ #𝓕 = 12 := by
      simp only [enumB47, Bool.or_eq_true, Nat.beq_eq] at he; omega
    have hc := Cert.certM_B47 𝓕 hrc (by
      rcases hf with h | h | h
      · exact Or.inl ⟨h, by simpa [h, eminB47] using hE⟩
      · exact Or.inr (Or.inl ⟨h, by simpa [h, eminB47] using hE⟩)
      · exact Or.inr (Or.inr (⟨h, by simpa [h, eminB47] using hE⟩))) ht
    have hg : Cascade.g 4 7 = 9 := by decide
    simp only [St, hg]; push_cast; push_cast at hc; linarith)
  (by decide +kernel)
  (tail_plain 4 7 9 2 1 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

def enumB57 (f : ℕ) : Bool := Nat.beq f 9
def eminB57 (f : ℕ) : ℕ := 27
theorem enumB_5_7 : EnumerationB 5 7 :=
  B_of_enum 5 7 8 1 1 11 (by norm_num) (by decide) rfl enumB57 eminB57
  (fun a ha V _ _ 𝓕 h𝓕 => by
    rcases Nat.lt_or_ge a (5 + 1) with h | h
    · exact B_le_k h𝓕 (by norm_num) (by omega)
    · interval_cases a <;> first | exact B_5_6 V 𝓕 h𝓕
  )
  (fun V _ _ 𝓕 hrc he hE => by
    intro ht
    have hf : #𝓕 = 9 := by
      simp only [enumB57, Bool.or_eq_true, Nat.beq_eq] at he; omega
    have hc := Cert.cert_B57 𝓕 hrc (by
      have h := hf
      exact ⟨h, by simpa [h, eminB57] using hE⟩) ht
    have hg : Cascade.g 5 7 = 8 := by decide
    simp only [St, hg]; push_cast; push_cast at hc; linarith)
  (by decide +kernel)
  (tail_plain 5 7 8 1 1 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

def enumB68 (f : ℕ) : Bool := Nat.beq f 10
def eminB68 (f : ℕ) : ℕ := 38
theorem enumB_6_8 : EnumerationB 6 8 :=
  B_of_enum 6 8 9 1 1 11 (by norm_num) (by decide) rfl enumB68 eminB68
  (fun a ha V _ _ 𝓕 h𝓕 => by
    rcases Nat.lt_or_ge a (6 + 1) with h | h
    · exact B_le_k h𝓕 (by norm_num) (by omega)
    · interval_cases a <;> first | exact B_6_7 V 𝓕 h𝓕
  )
  (fun V _ _ 𝓕 hrc he hE => by
    intro ht
    have hf : #𝓕 = 10 := by
      simp only [enumB68, Bool.or_eq_true, Nat.beq_eq] at he; omega
    have hc := Cert.cert_B68 𝓕 hrc (by
      have h := hf
      exact ⟨h, by simpa [h, eminB68] using hE⟩) ht
    have hg : Cascade.g 6 8 = 9 := by decide
    simp only [St, hg]; push_cast; push_cast at hc; linarith)
  (by decide +kernel)
  (tail_plain 6 8 9 1 1 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

def enumB69 (f : ℕ) : Bool := Nat.beq f 11 || Nat.beq f 12
def eminB69 (f : ℕ) : ℕ := if f = 11 then 37 else 57
theorem enumB_6_9 : EnumerationB 6 9 :=
  B_of_enum 6 9 10 1 1 13 (by norm_num) (by decide) rfl enumB69 eminB69
  (fun a ha V _ _ 𝓕 h𝓕 => by
    rcases Nat.lt_or_ge a (6 + 1) with h | h
    · exact B_le_k h𝓕 (by norm_num) (by omega)
    · interval_cases a <;> first | exact B_6_7 V 𝓕 h𝓕 | exact enumB_6_8 V 𝓕 h𝓕
  )
  (fun V _ _ 𝓕 hrc he hE => by
    intro ht
    have hf : #𝓕 = 11 ∨ #𝓕 = 12 := by
      simp only [enumB69, Bool.or_eq_true, Nat.beq_eq] at he; omega
    have hc := Cert.certM_B69 𝓕 hrc (by
      rcases hf with h | h
      · exact Or.inl ⟨h, by simpa [h, eminB69] using hE⟩
      · exact Or.inr (⟨h, by simpa [h, eminB69] using hE⟩)) ht
    have hg : Cascade.g 6 9 = 10 := by decide
    simp only [St, hg]; push_cast; push_cast at hc; linarith)
  (by decide +kernel)
  (tail_plain 6 9 10 1 1 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

def enumB710 (f : ℕ) : Bool := Nat.beq f 12
def eminB710 (f : ℕ) : ℕ := 51
theorem enumB_7_10 : EnumerationB 7 10 :=
  B_of_enum 7 10 11 1 1 13 (by norm_num) (by decide) rfl enumB710 eminB710
  (fun a ha V _ _ 𝓕 h𝓕 => by
    rcases Nat.lt_or_ge a (7 + 1) with h | h
    · exact B_le_k h𝓕 (by norm_num) (by omega)
    · interval_cases a <;> first | exact B_7_8 V 𝓕 h𝓕 | exact B_7_9 V 𝓕 h𝓕
  )
  (fun V _ _ 𝓕 hrc he hE => by
    intro ht
    have hf : #𝓕 = 12 := by
      simp only [enumB710, Bool.or_eq_true, Nat.beq_eq] at he; omega
    have hc := Cert.certM_B710 𝓕 hrc (by
      have h := hf
      exact ⟨h, by simpa [h, eminB710] using hE⟩) ht
    have hg : Cascade.g 7 10 = 11 := by decide
    simp only [St, hg]; push_cast; push_cast at hc; linarith)
  (by decide +kernel)
  (tail_plain 7 10 11 1 1 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- **Table `tab:T`**: Conjecture B for `t ≤ T(k)`, `3 ≤ k ≤ 15`, given the `(5,8)` enumeration
(discharged in `CertFinal.lean` by `B_table_full_uncond`). -/
theorem B_table_full {k t : ℕ} (h58 : EnumerationB 5 8) (hk3 : 3 ≤ k) (hk : k ≤ 15)
    (ht : t ≤ Ttab k) :
    ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
      (∀ F ∈ 𝓕, #F = k) → BAt 𝓕 k t :=
  B_table ⟨enumB_3_4, enumB_4_6, enumB_4_7, enumB_5_7, h58, enumB_6_8, enumB_6_9, enumB_7_10⟩
    hk3 hk ht

/-! ### Lew's conjecture, small cases and Theorem `thm:lewcases` (i) -/

theorem lewSmallCheck_3_5 : LewSmallCheck 3 5 := by
  intro V _ _ Y hY _ _ hf
  refine lew_small_of_rc (k := 3) (fmax := 5) (by norm_num) (fun V _ _ X hX hXf => ?_) V Y hY hf
  intro hu
  have := Cert.cert_L3 X hX hXf hu
  show St X 2 hu ≤ _
  unfold St
  norm_num at this ⊢
  linarith

theorem lewSmallCheck_4_7 : LewSmallCheck 4 7 := by
  intro V _ _ Y hY _ _ hf
  refine lew_small_of_rc (k := 4) (fmax := 7) (by norm_num) (fun V _ _ X hX hXf => ?_) V Y hY hf
  intro hu
  have := Cert.cert_L4 X hX hXf hu
  show St X 2 hu ≤ _
  unfold St
  norm_num at this ⊢
  linarith

/-- **Theorem `thm:lewcases` (i), dimension 2, unconditional.** -/
theorem lew_dim2_full {𝓕 : Finset (Finset V)} (h𝓕 : ∀ F ∈ 𝓕, #F = 3)
    (he : 2 * adjPairs 𝓕 ≤ 3 * #𝓕) (t : ℕ) : LewAt 𝓕 3 t :=
  lew_dim2 lewSmallCheck_3_5 h𝓕 he t

/-- **Theorem `thm:lewcases` (i), dimension 3, unconditional.** -/
theorem lew_dim3_full {𝓕 : Finset (Finset V)} (h𝓕 : ∀ F ∈ 𝓕, #F = 4)
    (he : 2 * adjPairs 𝓕 ≤ 4 * #𝓕) (t : ℕ) : LewAt 𝓕 4 t :=
  lew_dim3 lewSmallCheck_4_7 h𝓕 he t

end Simplicial

#print axioms Simplicial.lewSmallCheck_3_5
#print axioms Simplicial.lewSmallCheck_4_7
#print axioms Simplicial.lew_dim2_full
#print axioms Simplicial.lew_dim3_full
#print axioms Simplicial.enumB_3_4
#print axioms Simplicial.enumB_4_6
#print axioms Simplicial.enumB_4_7
#print axioms Simplicial.enumB_5_7
#print axioms Simplicial.enumB_6_8
#print axioms Simplicial.enumB_6_9
#print axioms Simplicial.enumB_7_10
#print axioms Simplicial.B_table_full
