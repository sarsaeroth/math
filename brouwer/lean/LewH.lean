import GraphEqSpec
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Lew's Conjecture 7.1 is false (Proposition `prop:lew`)

Write `ε_k(G) = λ₁ + ⋯ + λ_k - m` (`eps`). Lew conjectured `ε_k(G) ≤ ex(k+1; H)` for every
`H`-free graph `G` (`LewConj k H`), where `ex(N; H)` is Mathlib's `extremalNumber N H`: the
largest number of edges of an `H`-free simple graph on `N` vertices (`H`-free = no subgraph
copy, `SimpleGraph.Free`). Here `G` ranges over simple graphs on arbitrary finite types.

* `lewConj_of_le`: if `k + 2 ≤ |V(H)|`, Lew's inequality holds (it is Brouwer's).
* `hub_main`: for every `H` with `δ(H) ≥ 2`, every `H`-free `F` on `k` vertices and `D ≥ 1`,
  the graph `F` with `D` pendant leaves at each vertex is `H`-free and has
  `ε_k ≥ k + e(F) (D - 1)/(D + 1)`.
* `lew_construction`: the same with `F` extremal, i.e. `ε_k ≥ k + ex(k; H) (D - 1)/(D + 1)`.
* `ex_succ_le`: if `|V(H)| ≤ k + 1` and `H` has an edge, `ex(k+1; H) + 1 ≤ ex(k; H) + k`.
* `lew_false`: if `δ(H) ≥ 2` and `|V(H)| ≤ k + 1`, there is an `H`-free graph with
  `ε_k > ex(k+1; H)`; `not_lewConj`: Lew's conjecture fails at `(k, H)`.
* `eps_P4`, `ex_three_K3`, `K3_free_P4`, `lew_P4`: the smallest instance, `H = K₃`, `k = 2`,
  `G = P₄`: `ε₂(P₄) = 1 + √2 > 2 = ex(3; K₃)`.
-/

open Finset Matrix SimpleGraph

namespace Brouwer.LewH

open Brouwer.Weighted

section Generic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `ε_k(G) = λ₁ + ⋯ + λ_k - m` (Laplacian eigenvalues in decreasing order). -/
noncomputable def eps (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hk : k ≤ Fintype.card V) : ℝ :=
  ∑ i : Fin k, (G.isHermitian_lapMatrix ℝ).eigenvalues₀ (Fin.castLE hk i) - #G.edgeFinset

lemma quad_lap (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = (∑ i, ∑ j, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2 := by
  rw [← Matrix.toLinearMap₂'_apply', SimpleGraph.lapMatrix_toLinearMap₂']

lemma lap_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrix ℝ *ᵥ (1 : V → ℝ) = 0 :=
  SimpleGraph.lapMatrix_mulVec_one_eq_zero (G := G) (R := ℝ)

lemma sum_adj_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∑ w, (if G.Adj v w then (1 : ℝ) else 0) = G.degree v := by
  rw [sum_boole, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]

end Generic

/-- **Lew's Conjecture 7.1** at `(k, H)`: `ε_k(G) ≤ ex(k+1; H)` for every `H`-free graph `G`
(on any finite vertex type with at least `k` vertices). -/
def LewConj (k : ℕ) {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hk : k ≤ Fintype.card V), H.Free G → eps G k hk ≤ extremalNumber (k + 1) H

/-! ### Small `k`: Lew's inequality is Brouwer's -/

/-- **Proposition `prop:lew`, first part**: if `k ≤ |V(H)| - 2`, then `ex(k+1; H) = C(k+1, 2)`
and Lew's inequality is Brouwer's inequality (here for every graph `G`). -/
theorem lewConj_of_le {W : Type*} [Fintype W] (H : SimpleGraph W) {k : ℕ}
    (hkW : k + 2 ≤ Fintype.card W) : LewConj k H := by
  intro V _ _ G _ hk _
  have hfree : H.Free (⊤ : SimpleGraph (Fin (k + 1))) := by
    rintro ⟨f⟩
    have := Fintype.card_le_of_injective f.toHom f.injective
    simp only [Fintype.card_fin] at this
    omega
  have h1 := card_edgeFinset_le_extremalNumber hfree
  rw [Fintype.card_fin, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at h1
  have h1' : (((k + 1).choose 2 : ℕ) : ℝ) ≤ extremalNumber (k + 1) H := by exact_mod_cast h1
  have hc : (((k + 1).choose 2 : ℕ) : ℝ) = (k : ℝ) * (k + 1) / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  have hB := Brouwer.brouwer G k hk
  unfold eps
  linarith

/-! ### The hub construction -/

section Hub

variable {k : ℕ} (F : SimpleGraph (Fin k)) (D : ℕ)

/-- `F` with `D` pendant leaves at every vertex: `(h, 0)` is the hub `h`, `(h, j+1)` its
leaves. -/
def hubGraph : SimpleGraph (Fin k × Fin (D + 1)) where
  Adj a b := (a.2 = 0 ∧ b.2 = 0 ∧ F.Adj a.1 b.1) ∨
    (a.1 = b.1 ∧ ((a.2 = 0 ∧ b.2 ≠ 0) ∨ (a.2 ≠ 0 ∧ b.2 = 0)))
  symm := ⟨fun a b h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, (⟨h2, h3⟩ | ⟨h2, h3⟩)⟩
    · exact Or.inl ⟨h2, h1, F.adj_symm h3⟩
    · exact Or.inr ⟨h1.symm, Or.inr ⟨h3, h2⟩⟩
    · exact Or.inr ⟨h1.symm, Or.inl ⟨h3, h2⟩⟩⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨-, -, h3⟩ | ⟨-, (⟨h2, h3⟩ | ⟨h2, h3⟩)⟩
    · exact F.irrefl h3
    · exact h3 h2
    · exact h2 h3⟩

instance [DecidableRel F.Adj] : DecidableRel (hubGraph F D).Adj := fun a b =>
  inferInstanceAs (Decidable ((a.2 = 0 ∧ b.2 = 0 ∧ F.Adj a.1 b.1) ∨
    (a.1 = b.1 ∧ ((a.2 = 0 ∧ b.2 ≠ 0) ∨ (a.2 ≠ 0 ∧ b.2 = 0)))))

variable {F D}

lemma adj00 (h h' : Fin k) : (hubGraph F D).Adj (h, 0) (h', 0) ↔ F.Adj h h' := by
  simp [hubGraph]

lemma adj0s (h h' : Fin k) (j : Fin D) : (hubGraph F D).Adj (h, 0) (h', j.succ) ↔ h = h' := by
  simp [hubGraph, Fin.succ_ne_zero]

lemma adjs0 (h h' : Fin k) (j : Fin D) : (hubGraph F D).Adj (h, j.succ) (h', 0) ↔ h = h' := by
  simp [hubGraph, Fin.succ_ne_zero]

lemma adjss (h h' : Fin k) (i j : Fin D) : ¬ (hubGraph F D).Adj (h, i.succ) (h', j.succ) := by
  simp [hubGraph, Fin.succ_ne_zero]

/-- Sums over adjacent pairs of the hub graph. -/
lemma hub_sum [DecidableRel F.Adj] (g : Fin k × Fin (D + 1) → Fin k × Fin (D + 1) → ℝ) :
    ∑ a, ∑ b, (if (hubGraph F D).Adj a b then g a b else 0) =
      ∑ h, ∑ h', (if F.Adj h h' then g (h, 0) (h', 0) else 0) +
        ∑ h, ∑ j : Fin D, (g (h, 0) (h, j.succ) + g (h, j.succ) (h, 0)) := by
  simp only [Fintype.sum_prod_type_right, Fin.sum_univ_succ, adj00, adj0s, adjs0, adjss,
    if_false, sum_const_zero, add_zero, sum_ite_eq, mem_univ, if_true, sum_add_distrib]
  rw [Finset.sum_comm (f := fun j h => g (h, Fin.succ j) (h, 0))]
  ring

/-- The `H`-freeness of the hub graph (`δ(H) ≥ 2`: copies of `H` avoid the leaves). -/
lemma hub_free [DecidableRel F.Adj] {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hδ : ∀ w, 2 ≤ H.degree w) (hF : H.Free F) :
    H.Free (hubGraph F D) := by
  rintro ⟨f⟩
  have hub : ∀ w, (f w).2 = 0 := by
    intro w
    by_contra hne
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1
      (by rw [card_neighborFinset_eq_degree]; have := hδ w; omega :
        1 < #(H.neighborFinset w))
    rw [mem_neighborFinset] at ha hb
    have key : ∀ x, (hubGraph F D).Adj (f w) x → x = ((f w).1, 0) := by
      intro x hx
      rcases hx with ⟨h0, -⟩ | ⟨h1, (⟨h0, -⟩ | ⟨-, h2⟩)⟩
      · exact absurd h0 hne
      · exact absurd h0 hne
      · exact Prod.ext h1.symm h2
    have h1 := key _ (f.toHom.map_adj ha)
    have h2 := key _ (f.toHom.map_adj hb)
    exact hab (f.injective (h1.trans h2.symm))
  apply hF
  refine ⟨⟨⟨fun w => (f w).1, fun {a b} hab => ?_⟩, fun a b hab => ?_⟩⟩
  · rcases f.toHom.map_adj hab with ⟨-, -, h⟩ | ⟨-, (⟨-, h⟩ | ⟨h, -⟩)⟩
    · exact h
    · exact absurd (hub b) h
    · exact absurd (hub a) h
  · apply f.injective
    exact Prod.ext hab (by rw [Copy.toHom_apply, Copy.toHom_apply, hub a, hub b])

variable (D) in
/-- The test vector `x_h = e_{(h,0)} - (1/D) 𝟙_{leaves of h}`. -/
noncomputable def xv (h : Fin k) : Fin k × Fin (D + 1) → ℝ :=
  fun a => if a.1 = h then (if a.2 = 0 then 1 else -(1 / (D : ℝ))) else 0

lemma xv_zero (h h1 : Fin k) : xv D h (h1, 0) = if h1 = h then 1 else 0 := by
  simp [xv]

lemma xv_succ (h h1 : Fin k) (j : Fin D) :
    xv D h (h1, j.succ) = if h1 = h then -(1 / (D : ℝ)) else 0 := by
  simp [xv, Fin.succ_ne_zero]

lemma xv_orth (h h' : Fin k) (hne : h ≠ h') : xv D h ⬝ᵥ xv D h' = 0 := by
  refine sum_eq_zero fun a _ => ?_
  by_cases h1 : a.1 = h
  · have h2 : a.1 ≠ h' := fun h2 => hne (h1.symm.trans h2)
    simp [xv, h2]
  · simp [xv, h1]

lemma xv_norm (hD : 1 ≤ D) (h : Fin k) : xv D h ⬝ᵥ xv D h = ((D : ℝ) + 1) / D := by
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  rw [dotProduct, Fintype.sum_prod_type_right, Fin.sum_univ_succ]
  simp only [xv_zero, xv_succ]
  have pt1 : ∀ h1 : Fin k, (if h1 = h then (1 : ℝ) else 0) * (if h1 = h then 1 else 0) =
      if h1 = h then 1 else 0 := fun h1 => by split_ifs <;> simp
  have pt2 : ∀ h1 : Fin k, (if h1 = h then -(1 / (D : ℝ)) else 0) *
      (if h1 = h then -(1 / (D : ℝ)) else 0) = if h1 = h then 1 / (D : ℝ) ^ 2 else 0 :=
    fun h1 => by split_ifs <;> ring
  simp only [pt1, pt2, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  try ring

lemma xv_quad [DecidableRel F.Adj] (hD : 1 ≤ D) (h : Fin k) :
    xv D h ⬝ᵥ ((hubGraph F D).lapMatrix ℝ *ᵥ xv D h) =
      F.degree h + D * (1 + 1 / (D : ℝ)) ^ 2 := by
  rw [quad_lap, hub_sum]
  simp only [xv_zero, xv_succ]
  have hdeg := sum_adj_eq_degree F h
  have b1 : ∑ h1, ∑ h2, (if F.Adj h1 h2 then
      ((if h1 = h then (1 : ℝ) else 0) - (if h2 = h then 1 else 0)) ^ 2 else 0) =
      2 * (F.degree h : ℝ) := by
    have pt : ∀ h1 h2, (if F.Adj h1 h2 then
        ((if h1 = h then (1 : ℝ) else 0) - (if h2 = h then 1 else 0)) ^ 2 else 0) =
        (if h1 = h then (if F.Adj h h2 then 1 else 0) else 0) +
          (if h2 = h then (if F.Adj h1 h then 1 else 0) else 0) := by
      intro h1 h2
      by_cases e1 : h1 = h <;> by_cases e2 : h2 = h
      · subst e1; subst e2; simp [F.irrefl]
      · subst e1; simp [e2]
      · subst e2; simp [e1]
      · simp [e1, e2]
    simp only [pt, sum_add_distrib]
    have eA : ∑ h1, ∑ h2, (if h1 = h then (if F.Adj h h2 then (1 : ℝ) else 0) else 0) =
        ∑ h2, (if F.Adj h h2 then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]; simp
    have eB : ∑ h1, ∑ h2, (if h2 = h then (if F.Adj h1 h then (1 : ℝ) else 0) else 0) =
        ∑ h1, (if F.Adj h1 h then (1 : ℝ) else 0) := by
      simp
    have eC : ∑ h1, (if F.Adj h1 h then (1 : ℝ) else 0) = F.degree h := by
      rw [← hdeg]
      refine sum_congr rfl fun h1 _ => ?_
      by_cases hh : F.Adj h1 h
      · rw [if_pos hh, if_pos (F.adj_symm hh)]
      · rw [if_neg hh, if_neg (fun h' => hh (F.adj_symm h'))]
    rw [eA, eB, eC, hdeg]
    ring
  have b2 : ∑ h1 : Fin k, ∑ j : Fin D,
      (((if h1 = h then (1 : ℝ) else 0) - (if h1 = h then -(1 / (D : ℝ)) else 0)) ^ 2 +
        ((if h1 = h then -(1 / (D : ℝ)) else 0) - (if h1 = h then 1 else 0)) ^ 2) =
      2 * (D * (1 + 1 / (D : ℝ)) ^ 2) := by
    have pt2 : ∀ h1 : Fin k, ∑ j : Fin D,
        (((if h1 = h then (1 : ℝ) else 0) - (if h1 = h then -(1 / (D : ℝ)) else 0)) ^ 2 +
          ((if h1 = h then -(1 / (D : ℝ)) else 0) - (if h1 = h then 1 else 0)) ^ 2) =
        if h1 = h then 2 * (D * (1 + 1 / (D : ℝ)) ^ 2) else 0 := by
      intro h1
      by_cases e : h1 = h
      · simp only [e, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      · simp [e]
    rw [sum_congr rfl fun h1 _ => pt2 h1, sum_ite_eq', if_pos (mem_univ _)]
  rw [b1, b2]
  ring

/-- **The hub construction** (proof of Proposition `prop:lew`): for `δ(H) ≥ 2`, an `H`-free
`F` on `k` vertices and `D ≥ 1`, the hub graph is `H`-free and
`ε_k ≥ k + e(F) (D - 1)/(D + 1)`. -/
theorem hub_main {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hδ : ∀ w, 2 ≤ H.degree w) (k D : ℕ) (hD : 1 ≤ D) (F : SimpleGraph (Fin k))
    [DecidableRel F.Adj] (hF : H.Free F) :
    H.Free (hubGraph F D) ∧ ∃ hk : k ≤ Fintype.card (Fin k × Fin (D + 1)),
      (k : ℝ) + #F.edgeFinset * (((D : ℝ) - 1) / ((D : ℝ) + 1)) ≤ eps (hubGraph F D) k hk := by
  have hk : k ≤ Fintype.card (Fin k × Fin (D + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith
  refine ⟨hub_free hδ hF, hk, ?_⟩
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  have hD1 : (D : ℝ) + 1 ≠ 0 := by positivity
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  -- Ky Fan with the hub vectors
  have hKF := sum_eig_ge_of_orth ((hubGraph F D).isHermitian_lapMatrix ℝ) (u := xv D)
    (fun a b hab => xv_orth a b hab)
    (fun a => by rw [xv_norm hD]; positivity) (t := k) le_rfl hk
  rw [lowSet_of_le le_rfl] at hKF
  have hterm : ∀ h : Fin k,
      xv D h ⬝ᵥ ((hubGraph F D).lapMatrix ℝ *ᵥ xv D h) / (xv D h ⬝ᵥ xv D h) =
        (D + 1) + F.degree h * (D / (D + 1)) := by
    intro h
    rw [xv_quad hD, xv_norm hD]
    field_simp
    ring
  simp only [hterm, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_mul] at hKF
  have hF2 : ∑ h, (F.degree h : ℝ) = 2 * #F.edgeFinset := by
    have := F.sum_degrees_eq_twice_card_edges
    exact_mod_cast this
  -- the number of edges
  have hm : (#(hubGraph F D).edgeFinset : ℝ) = k * D + #F.edgeFinset := by
    have h2 := (hubGraph F D).sum_degrees_eq_twice_card_edges
    have h3 : ∑ v, ((hubGraph F D).degree v : ℝ) = 2 * #(hubGraph F D).edgeFinset := by
      exact_mod_cast h2
    have h4 : ∑ v, ((hubGraph F D).degree v : ℝ) =
        ∑ a, ∑ b, (if (hubGraph F D).Adj a b then (1 : ℝ) else 0) :=
      sum_congr rfl fun a _ => (sum_adj_eq_degree (hubGraph F D) a).symm
    rw [h4, hub_sum] at h3
    simp only [sum_adj_eq_degree, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      hF2] at h3
    push_cast at h3
    linarith
  unfold eps
  rw [hm]
  rw [hF2] at hKF
  have key : (D : ℝ) / (D + 1) * (2 * #F.edgeFinset) - #F.edgeFinset =
      #F.edgeFinset * ((D - 1) / (D + 1)) := by
    field_simp
    ring
  nlinarith [key, hKF]

end Hub

/-! ### `ex(k+1; H) ≤ ex(k; H) + k - 1` -/

/-- If `|V(H)| ≤ k + 1` and `H` has an edge, then `ex(k+1; H) + 1 ≤ ex(k; H) + k`. -/
theorem ex_succ_le {W : Type*} [Fintype W] (H : SimpleGraph W) (hH : H ≠ ⊥) (k : ℕ)
    (hW : Fintype.card W ≤ k + 1) : extremalNumber (k + 1) H + 1 ≤ extremalNumber k H + k := by
  obtain ⟨G, _, hG⟩ := exists_isExtremal_free (V := Fin (k + 1)) hH
  have hcard := card_edgeFinset_of_isExtremal_free hG
  rw [Fintype.card_fin] at hcard
  by_cases hall : ∀ v, k ≤ G.degree v
  · exfalso
    have hadj : ∀ u v, u ≠ v → G.Adj u v := by
      intro u v huv
      have h1 : G.neighborFinset u ⊆ univ.erase u := by
        intro x hx
        rw [mem_neighborFinset] at hx
        exact mem_erase.2 ⟨(G.ne_of_adj hx).symm, mem_univ _⟩
      have h2 : #(univ.erase u) ≤ #(G.neighborFinset u) := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
          card_neighborFinset_eq_degree]
        have := hall u
        omega
      have heq := eq_of_subset_of_card_le h1 h2
      have hv : v ∈ G.neighborFinset u := by
        rw [heq]; exact mem_erase.2 ⟨Ne.symm huv, mem_univ _⟩
      rw [mem_neighborFinset] at hv
      exact hv
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_fin]; exact hW : Fintype.card W ≤ Fintype.card (Fin (k + 1)))
    exact hG.prop ⟨⟨⟨e, fun {a b} hab => hadj _ _ (e.injective.ne (H.ne_of_adj hab))⟩,
      e.injective⟩⟩
  · push_neg at hall
    obtain ⟨v, hv⟩ := hall
    have h1 := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hG.prop v
    rw [card_edgeFinset_deleteIncidenceSet, Fintype.card_fin, Nat.add_sub_cancel] at h1
    omega

/-! ### Lew's conjecture fails -/

/-- **Proposition `prop:lew`, the construction**: if `δ(H) ≥ 2`, then for every `k` and
`D ≥ 1` there is an `H`-free graph (on `k (D+1)` vertices) with
`ε_k ≥ k + ex(k; H) (D - 1)/(D + 1)`. -/
theorem lew_construction {W : Type*} [Fintype W] [Nonempty W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (hδ : ∀ w, 2 ≤ H.degree w) (k D : ℕ) (hD : 1 ≤ D) :
    ∃ (G : SimpleGraph (Fin k × Fin (D + 1))) (_ : DecidableRel G.Adj)
      (hk : k ≤ Fintype.card (Fin k × Fin (D + 1))), H.Free G ∧
      (k : ℝ) + extremalNumber k H * (((D : ℝ) - 1) / ((D : ℝ) + 1)) ≤ eps G k hk := by
  have hH : H ≠ ⊥ := by
    obtain ⟨w⟩ := ‹Nonempty W›
    obtain ⟨a, ha⟩ : (H.neighborFinset w).Nonempty := by
      rw [← card_pos, card_neighborFinset_eq_degree]; have := hδ w; omega
    rw [mem_neighborFinset] at ha
    intro hbot
    rw [hbot] at ha
    exact ha
  obtain ⟨F, _, hFext⟩ := exists_isExtremal_free (V := Fin k) hH
  have hFe : #F.edgeFinset = extremalNumber k H := by
    have := card_edgeFinset_of_isExtremal_free hFext
    rwa [Fintype.card_fin] at this
  obtain ⟨hfree, hk, hbound⟩ := hub_main H hδ k D hD F hFext.prop
  rw [hFe] at hbound
  exact ⟨hubGraph F D, inferInstance, hk, hfree, hbound⟩

/-- **Proposition `prop:lew`**: if `δ(H) ≥ 2` and `k ≥ |V(H)| - 1`, there is an `H`-free graph
`G` with `ε_k(G) > ex(k+1; H)`. -/
theorem lew_false {W : Type*} [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hδ : ∀ w, 2 ≤ H.degree w) (k : ℕ) (hkW : Fintype.card W ≤ k + 1) :
    ∃ (D : ℕ) (G : SimpleGraph (Fin k × Fin (D + 1))) (_ : DecidableRel G.Adj)
      (hk : k ≤ Fintype.card (Fin k × Fin (D + 1))),
      H.Free G ∧ (extremalNumber (k + 1) H : ℝ) < eps G k hk := by
  have hH : H ≠ ⊥ := by
    obtain ⟨w⟩ := ‹Nonempty W›
    obtain ⟨a, ha⟩ : (H.neighborFinset w).Nonempty := by
      rw [← card_pos, card_neighborFinset_eq_degree]; have := hδ w; omega
    rw [mem_neighborFinset] at ha
    intro hbot
    rw [hbot] at ha
    exact ha
  obtain ⟨F, _, hFext⟩ := exists_isExtremal_free (V := Fin k) hH
  have hFe : #F.edgeFinset = extremalNumber k H := by
    have := card_edgeFinset_of_isExtremal_free hFext
    rwa [Fintype.card_fin] at this
  obtain ⟨hfree, hk, hbound⟩ :=
    hub_main H hδ k (2 * extremalNumber k H + 1) (by omega) F hFext.prop
  refine ⟨2 * extremalNumber k H + 1, hubGraph F (2 * extremalNumber k H + 1), inferInstance,
    hk, hfree, ?_⟩
  have hstep := ex_succ_le H hH k hkW
  have hstep' : (extremalNumber (k + 1) H : ℝ) + 1 ≤ extremalNumber k H + k := by
    exact_mod_cast hstep
  rw [hFe] at hbound
  push_cast at hbound
  set e : ℝ := (extremalNumber k H : ℝ)
  have he0 : 0 ≤ e := Nat.cast_nonneg _
  have h1 : e + 1 ≠ 0 := by positivity
  have h2 : 2 * e + 1 + 1 ≠ 0 := by positivity
  have hfrac : (2 * e + 1 - 1) / (2 * e + 1 + 1) = e / (e + 1) := by
    rw [div_eq_div_iff h2 h1]; ring
  rw [hfrac] at hbound
  have hgap : e - 1 < e * (e / (e + 1)) := by
    have : e * (e / (e + 1)) - (e - 1) = 1 / (e + 1) := by
      field_simp
      ring
    have : (0 : ℝ) < 1 / (e + 1) := by positivity
    linarith
  linarith

/-- **Lew's Conjecture 7.1 fails** at `(k, H)` whenever `δ(H) ≥ 2` and `k ≥ |V(H)| - 1`. -/
theorem not_lewConj {W : Type*} [Fintype W] [Nonempty W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (hδ : ∀ w, 2 ≤ H.degree w) (k : ℕ) (hkW : Fintype.card W ≤ k + 1) :
    ¬ LewConj k H := by
  intro hL
  obtain ⟨D, G, _, hk, hfree, hlt⟩ := lew_false H hδ k hkW
  exact absurd (hL _ G hk hfree) (not_le.2 hlt)

/-! ### The smallest instance: `P₄`, `H = K₃`, `k = 2` -/

/-- The path `0 - 1 - 2 - 3`. -/
def P4 : SimpleGraph (Fin 4) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by rcases h with h | h <;> omega⟩

instance : DecidableRel P4.Adj := fun i j =>
  inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

lemma P4_quad (x : Fin 4 → ℝ) :
    x ⬝ᵥ (P4.lapMatrix ℝ *ᵥ x) = (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 3) ^ 2 := by
  rw [quad_lap]
  simp (config := { decide := true }) [Fin.sum_univ_four]
  try ring

lemma P4_edges : #P4.edgeFinset = 3 := by
  have h := P4.sum_degrees_eq_twice_card_edges
  have hd : ∑ v, P4.degree v = 6 := by
    simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    decide
  omega

/-- `P₄` is triangle-free. -/
lemma K3_free_P4 : (⊤ : SimpleGraph (Fin 3)).Free P4 := by
  rintro ⟨f⟩
  have h01 : (f 0).val + 1 = (f 1).val ∨ (f 1).val + 1 = (f 0).val :=
    f.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by simp)
  have h12 : (f 1).val + 1 = (f 2).val ∨ (f 2).val + 1 = (f 1).val :=
    f.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by simp)
  have h02 : (f 0).val + 1 = (f 2).val ∨ (f 2).val + 1 = (f 0).val :=
    f.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 0 2 by simp)
  omega

/-- `ex(3; K₃) = 2`. -/
lemma ex_three_K3 : extremalNumber 3 (⊤ : SimpleGraph (Fin 3)) = 2 := by
  rw [extremalNumber_top, show Fintype.card (Fin 3) - 1 = 2 from rfl]
  have h := (turanGraph 3 2).sum_degrees_eq_twice_card_edges
  have hd : ∑ v, (turanGraph 3 2).degree v = 4 := by
    simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    decide
  omega

lemma h24 : 2 ≤ Fintype.card (Fin 4) := by simp

/-- Eigenvectors of `L(P₄)` for `2 + √2` and `2`. -/
noncomputable def uP4 : Fin 2 → Fin 4 → ℝ :=
  ![![1, -(1 + Real.sqrt 2), 1 + Real.sqrt 2, -1], ![1, -1, -1, 1]]

/-- The eigenvalues `2 + √2`, `2`. -/
noncomputable def μP4 : Fin 2 → ℝ := ![2 + Real.sqrt 2, 2]

/-- `ε₂(P₄) = 1 + √2`. -/
theorem eps_P4 : eps P4 2 h24 = 1 + Real.sqrt 2 := by
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hr2 : Real.sqrt 2 < 2 := by nlinarith
  have hn0 : uP4 0 ⬝ᵥ uP4 0 = 8 + 4 * Real.sqrt 2 := by
    simp [uP4, dotProduct, Fin.sum_univ_four]
    linear_combination (2 : ℝ) * hr
  have hn1 : uP4 1 ⬝ᵥ uP4 1 = 4 := by
    simp [uP4, dotProduct, Fin.sum_univ_four]
    norm_num
  have horth : ∀ a b, a ≠ b → uP4 a ⬝ᵥ uP4 b = 0 := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · simp [uP4, dotProduct, Fin.sum_univ_four] <;> ring
    · simp [uP4, dotProduct, Fin.sum_univ_four] <;> ring
    · exact absurd rfl hab
  have hpos : ∀ a, 0 < uP4 a ⬝ᵥ uP4 a := by
    intro a
    fin_cases a
    · show 0 < uP4 0 ⬝ᵥ uP4 0
      rw [hn0]; positivity
    · show 0 < uP4 1 ⬝ᵥ uP4 1
      rw [hn1]; norm_num
  have hq0 : uP4 0 ⬝ᵥ (P4.lapMatrix ℝ *ᵥ uP4 0) = (2 + Real.sqrt 2) * (uP4 0 ⬝ᵥ uP4 0) := by
    rw [P4_quad, hn0]
    simp [uP4]
    linear_combination (2 : ℝ) * hr
  have hq1 : uP4 1 ⬝ᵥ (P4.lapMatrix ℝ *ᵥ uP4 1) = 2 * (uP4 1 ⬝ᵥ uP4 1) := by
    rw [P4_quad, hn1]
    simp [uP4]
    norm_num
  -- lower bound
  have hlow := sum_eig_ge_of_orth (P4.isHermitian_lapMatrix ℝ) horth (fun a => (hpos a).ne')
    (t := 2) le_rfl h24
  rw [lowSet_of_le le_rfl, Fin.sum_univ_two, hq0, hq1, mul_div_assoc, div_self (hpos 0).ne',
    mul_div_assoc, div_self (hpos 1).ne'] at hlow
  -- upper bound
  have hμ0 : μP4 0 = 2 + Real.sqrt 2 := rfl
  have hμ1 : μP4 1 = 2 := rfl
  have hanti : Antitone μP4 := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · show μP4 1 ≤ μP4 0
      rw [hμ0, hμ1]; linarith
    · exact absurd hab (by decide)
    · exact le_rfl
  have hμc : ∀ a, 2 - Real.sqrt 2 ≤ μP4 a := by
    intro a
    fin_cases a
    · show 2 - Real.sqrt 2 ≤ μP4 0
      rw [hμ0]; linarith
    · show 2 - Real.sqrt 2 ≤ μP4 1
      rw [hμ1]; linarith
  have hq : ∀ y : Fin 4 → ℝ, y ⬝ᵥ (P4.lapMatrix ℝ *ᵥ y) ≤
      ∑ a, μP4 a * beta uP4 a y + (2 - Real.sqrt 2) * (y ⬝ᵥ y - ∑ a, beta uP4 a y) := by
    intro y
    have hd0 : uP4 0 ⬝ᵥ y =
        y 0 - (1 + Real.sqrt 2) * y 1 + (1 + Real.sqrt 2) * y 2 - y 3 := by
      simp [uP4, dotProduct, Fin.sum_univ_four]; ring
    have hd1 : uP4 1 ⬝ᵥ y = y 0 - y 1 - y 2 + y 3 := by
      simp [uP4, dotProduct, Fin.sum_univ_four]; ring
    have hb0 : beta uP4 0 y =
        (y 0 - (1 + Real.sqrt 2) * y 1 + (1 + Real.sqrt 2) * y 2 - y 3) ^ 2 *
          (2 - Real.sqrt 2) / 8 := by
      unfold beta
      rw [hn0, hd0, div_eq_div_iff (by positivity) (by norm_num)]
      linear_combination
        (4 * (y 0 - (1 + Real.sqrt 2) * y 1 + (1 + Real.sqrt 2) * y 2 - y 3) ^ 2) * hr
    have hb1 : beta uP4 1 y = (y 0 - y 1 - y 2 + y 3) ^ 2 / 4 := by
      unfold beta
      rw [hn1, hd1]
    have hyy : y ⬝ᵥ y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_four, sq]
    rw [P4_quad, Fin.sum_univ_two, Fin.sum_univ_two, hb0, hb1, hyy, hμ0, hμ1]
    have key : (2 + Real.sqrt 2) * ((y 0 - (1 + Real.sqrt 2) * y 1 + (1 + Real.sqrt 2) * y 2 -
          y 3) ^ 2 * (2 - Real.sqrt 2) / 8) +
        2 * ((y 0 - y 1 - y 2 + y 3) ^ 2 / 4) +
        (2 - Real.sqrt 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 -
          ((y 0 - (1 + Real.sqrt 2) * y 1 + (1 + Real.sqrt 2) * y 2 - y 3) ^ 2 *
            (2 - Real.sqrt 2) / 8 + (y 0 - y 1 - y 2 + y 3) ^ 2 / 4)) -
        ((y 0 - y 1) ^ 2 + (y 1 - y 2) ^ 2 + (y 2 - y 3) ^ 2) =
        (2 - Real.sqrt 2) * (y 0 + y 1 + y 2 + y 3) ^ 2 / 4 := by
      linear_combination (-(Real.sqrt 2 ^ 2 * y 1 ^ 2 - 2 * Real.sqrt 2 ^ 2 * y 1 * y 2 +
        Real.sqrt 2 ^ 2 * y 2 ^ 2 - 2 * Real.sqrt 2 * y 0 * y 1 + 2 * Real.sqrt 2 * y 0 * y 2 +
        2 * Real.sqrt 2 * y 1 * y 3 - 2 * Real.sqrt 2 * y 2 * y 3 + y 0 ^ 2 + 2 * y 0 * y 1 -
        2 * y 0 * y 2 - 2 * y 0 * y 3 - y 1 ^ 2 + 2 * y 1 * y 2 - 2 * y 1 * y 3 - y 2 ^ 2 +
        2 * y 2 * y 3 + y 3 ^ 2) / 4) * hr
    have hnn : 0 ≤ (2 - Real.sqrt 2) * (y 0 + y 1 + y 2 + y 3) ^ 2 / 4 :=
      div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by norm_num)
    linarith
  have hup := sum_eig_le_of_quad (P4.isHermitian_lapMatrix ℝ) (lap_one P4) horth hpos μP4
    hanti (2 - Real.sqrt 2) (by linarith) hμc hq 2 h24
  rw [lowSet_of_le le_rfl] at hup
  simp only [Fin.sum_univ_two, hμ0, hμ1, Nat.cast_ofNat] at hup hlow
  unfold eps
  rw [P4_edges]
  simp only [Fin.sum_univ_two]
  push_cast
  apply le_antisymm <;> linarith

/-- **The smallest counterexample to Lew's Conjecture 7.1**: `P₄` is `K₃`-free and
`ε₂(P₄) = 1 + √2 > 2 = ex(3; K₃)`. -/
theorem lew_P4 : (⊤ : SimpleGraph (Fin 3)).Free P4 ∧ eps P4 2 h24 = 1 + Real.sqrt 2 ∧
    extremalNumber 3 (⊤ : SimpleGraph (Fin 3)) = 2 ∧
    (extremalNumber (2 + 1) (⊤ : SimpleGraph (Fin 3)) : ℝ) < eps P4 2 h24 := by
  refine ⟨K3_free_P4, eps_P4, ex_three_K3, ?_⟩
  rw [eps_P4, show 2 + 1 = 3 from rfl, ex_three_K3]
  have : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  push_cast
  linarith

/-- Lew's Conjecture 7.1 fails for `H = K₃`, `k = 2`. -/
theorem not_lewConj_K3 : ¬ LewConj 2 (⊤ : SimpleGraph (Fin 3)) := by
  intro hL
  have := hL (Fin 4) P4 h24 K3_free_P4
  have h := lew_P4.2.2.2
  linarith

end Brouwer.LewH
