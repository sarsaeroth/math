import Equality
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Chain graphs are the threshold graphs (Lemma `lem:chain`(a))

Formalization of Lemma `lem:chain`(a) of `brower/paper/riccati_brouwer.tex`: the graphs `Γ` of
`k`-chains (`IsChain`, from `Equality.lean`) are exactly the threshold graphs on `V` with clique
number `k + 1`.

**Definition of threshold graph used.** The constructive one: a graph is threshold if it is
obtained from the empty graph by successively adding a vertex that is either isolated or
dominating (adjacent to every vertex present). `Built U G` says that the graph `G` (a relation
on `V` whose edges lie in `U`) is built in this way on the vertex set `U`; a graph `Γ` on `V` is
threshold (`IsThreshold Γ`) if `Built univ Γ.Adj`. The clique number is Mathlib's
`SimpleGraph.cliqueNum`.

* `isChain_iff_threshold`: for nonempty `V`, `(∃ S, IsChain k S Γ.Adj) ↔ IsThreshold Γ ∧
  Γ.cliqueNum = k + 1`.
-/

open Finset

namespace Brouwer.Weighted

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Built U G`: the graph `G` on the vertex set `U` is obtained from the empty graph by
successively adding an isolated vertex or a dominating vertex. -/
inductive Built : Finset V → (V → V → Prop) → Prop
  | empty : Built ∅ (fun _ _ => False)
  | iso {U : Finset V} {G : V → V → Prop} (x : V) : x ∉ U → Built U G → Built (insert x U) G
  | dom {U : Finset V} {G : V → V → Prop} (x : V) : x ∉ U → Built U G →
      Built (insert x U) (fun a b => star x (insert x U) a b ∨ G a b)

/-- A simple graph on `V` is a **threshold graph** if it is built from the empty graph by
successively adding isolated or dominating vertices. -/
def IsThreshold (Γ : SimpleGraph V) : Prop := Built (univ : Finset V) Γ.Adj

/-- The construction with a counter `j` of the dominating steps made when at least one vertex
was already present. -/
inductive BuiltN : Finset V → (V → V → Prop) → ℕ → Prop
  | empty : BuiltN ∅ (fun _ _ => False) 0
  | iso {U : Finset V} {G : V → V → Prop} {j : ℕ} (x : V) : x ∉ U → BuiltN U G j →
      BuiltN (insert x U) G j
  | dom {U : Finset V} {G : V → V → Prop} {j : ℕ} (x : V) : x ∉ U → U.Nonempty →
      BuiltN U G j → BuiltN (insert x U) (fun a b => star x (insert x U) a b ∨ G a b) (j + 1)

lemma star_singleton (x a b : V) : ¬ star x {x} a b := by
  simp [star]

lemma Built.exists_builtN {U : Finset V} {G : V → V → Prop} (h : Built U G) :
    ∃ j, BuiltN U G j := by
  induction h with
  | empty => exact ⟨0, .empty⟩
  | iso x hx _ ih =>
    obtain ⟨j, hj⟩ := ih
    exact ⟨j, .iso x hx hj⟩
  | @dom U G x hx _ ih =>
    obtain ⟨j, hj⟩ := ih
    rcases U.eq_empty_or_nonempty with rfl | hU
    · refine ⟨j, ?_⟩
      have e : (fun a b => star x (insert x (∅ : Finset V)) a b ∨ G a b) = G := by
        funext a b
        apply propext
        rw [insert_empty]
        exact ⟨fun h => h.resolve_left (star_singleton x a b), Or.inr⟩
      rw [e]
      exact .iso x hx hj
    · exact ⟨j + 1, .dom x hx hU hj⟩

lemma BuiltN.built {U : Finset V} {G : V → V → Prop} {j : ℕ} (h : BuiltN U G j) : Built U G := by
  induction h with
  | empty => exact .empty
  | iso x hx _ ih => exact .iso x hx ih
  | dom x hx _ _ ih => exact .dom x hx ih

lemma BuiltN.zero_of_empty {U : Finset V} {G : V → V → Prop} {j : ℕ} (h : BuiltN U G j)
    (hU : U = ∅) : j = 0 := by
  cases h with
  | empty => rfl
  | iso x _ _ => exact absurd hU (insert_ne_empty _ _)
  | dom x _ _ _ => exact absurd hU (insert_ne_empty _ _)

lemma BuiltN.mem {U : Finset V} {G : V → V → Prop} {j : ℕ} (h : BuiltN U G j) :
    ∀ a b, G a b → a ∈ U ∧ b ∈ U := by
  induction h with
  | empty => intro a b h; exact h.elim
  | iso x _ _ ih =>
    intro a b h
    obtain ⟨ha, hb⟩ := ih a b h
    exact ⟨mem_insert_of_mem ha, mem_insert_of_mem hb⟩
  | dom x _ _ _ ih =>
    intro a b h
    rcases h with (⟨rfl, hb, -⟩ | ⟨rfl, ha, -⟩) | h
    · exact ⟨mem_insert_self _ _, hb⟩
    · exact ⟨ha, mem_insert_self _ _⟩
    · obtain ⟨ha, hb⟩ := ih a b h
      exact ⟨mem_insert_of_mem ha, mem_insert_of_mem hb⟩

/-- Cliques of a threshold construction with `j` dominating steps have at most `j + 1`
vertices. -/
lemma BuiltN.clique_le {U : Finset V} {G : V → V → Prop} {j : ℕ} (h : BuiltN U G j) :
    ∀ s : Finset V, (∀ a ∈ s, ∀ b ∈ s, a ≠ b → G a b) → #s ≤ j + 1 := by
  induction h with
  | empty =>
    intro s hs
    by_contra hc
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < #s)
    exact hs a ha b hb hab
  | iso x _ _ ih => exact ih
  | @dom U G j x _ _ _ ih =>
    intro s hs
    have h1 : #(s.erase x) ≤ j + 1 := by
      refine ih _ fun a ha b hb hab => ?_
      rcases hs a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab with
        (⟨rfl, -⟩ | ⟨rfl, -⟩) | h
      · exact absurd ha (notMem_erase _ _)
      · exact absurd hb (notMem_erase _ _)
      · exact h
    have h2 := pred_card_le_card_erase (s := s) (a := x)
    omega

/-- A threshold construction with `j` dominating steps on a nonempty vertex set has a clique
with `j + 1` vertices. -/
lemma BuiltN.exists_clique {U : Finset V} {G : V → V → Prop} {j : ℕ} (h : BuiltN U G j) :
    U.Nonempty → ∃ s ⊆ U, #s = j + 1 ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G a b := by
  induction h with
  | empty => intro h; exact absurd h (by simp)
  | @iso U G j x _ h ih =>
    intro _
    rcases U.eq_empty_or_nonempty with hU | hU
    · have hj : j = 0 := h.zero_of_empty hU
      refine ⟨{x}, by simp, by simp [hj], fun a ha b hb hab => ?_⟩
      rw [mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    · obtain ⟨s, hs, hcard, hcl⟩ := ih hU
      exact ⟨s, hs.trans (subset_insert _ _), hcard, hcl⟩
  | @dom U G j x hx hU _ ih =>
    intro _
    obtain ⟨s, hs, hcard, hcl⟩ := ih hU
    have hxs : x ∉ s := fun h => hx (hs h)
    refine ⟨insert x s, insert_subset_insert _ hs, by rw [card_insert_of_notMem hxs, hcard],
      fun a ha b hb hab => ?_⟩
    rw [mem_insert] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact Or.inl (Or.inl ⟨rfl, mem_insert_of_mem (hs hb), Ne.symm hab⟩)
    · rcases hb with rfl | hb
      · exact Or.inl (Or.inr ⟨rfl, mem_insert_of_mem (hs ha), hab⟩)
      · exact Or.inr (hcl a ha b hb hab)

/-- Adding isolated vertices. -/
lemma BuiltN.mono {U : Finset V} {G : V → V → Prop} {j : ℕ} (h : BuiltN U G j)
    {U' : Finset V} (hUU' : U ⊆ U') : BuiltN U' G j := by
  have key : ∀ D : Finset V, BuiltN (U ∪ D) G j := by
    intro D
    induction D using Finset.induction_on with
    | empty => simpa using h
    | @insert a D _ ih =>
      by_cases ha : a ∈ U ∪ D
      · have : U ∪ insert a D = U ∪ D := by
          rw [union_insert, insert_eq_of_mem ha]
        rw [this]; exact ih
      · rw [union_insert]
        exact .iso a ha ih
  have := key (U' \ U)
  rwa [union_sdiff_of_subset hUU'] at this

/-- Chain graphs are threshold constructions with `k` dominating steps. -/
lemma IsChain.builtN {k : ℕ} {S : Finset V} {G : V → V → Prop} (hG : IsChain k S G) :
    BuiltN S G k := by
  induction hG with
  | zero S => exact BuiltN.empty.mono (empty_subset S)
  | @succ k S T G v hvS hne hTS _ ih =>
    have h1 : BuiltN (S.erase v) G k := ih.mono hTS
    have h2 := BuiltN.dom v (notMem_erase v S) hne h1
    rwa [insert_erase hvS] at h2

/-- Reading a threshold construction backwards gives a chain. -/
lemma BuiltN.exists_chain {U : Finset V} {G : V → V → Prop} {j : ℕ} (h : BuiltN U G j) :
    ∃ S ⊆ U, IsChain j S G := by
  induction h with
  | empty => exact ⟨∅, subset_refl _, IsChain.zero ∅⟩
  | iso x _ _ ih =>
    obtain ⟨S, hS, hc⟩ := ih
    exact ⟨S, hS.trans (subset_insert _ _), hc⟩
  | @dom U G j x hx hU _ ih =>
    obtain ⟨S, hS, hc⟩ := ih
    refine ⟨insert x U, subset_refl _, IsChain.succ x (mem_insert_self x U) ?_ ?_ hc⟩
    · rw [erase_insert hx]; exact hU
    · rw [erase_insert hx]; exact hS

/-- **Lemma `lem:chain`(a)**: the graphs of `k`-chains are exactly the threshold graphs on `V`
with clique number `k + 1`. -/
theorem isChain_iff_threshold [Nonempty V] (Γ : SimpleGraph V) (k : ℕ) :
    (∃ S : Finset V, IsChain k S Γ.Adj) ↔ IsThreshold Γ ∧ Γ.cliqueNum = k + 1 := by
  have hcl : ∀ {j : ℕ}, BuiltN univ Γ.Adj j → Γ.cliqueNum = j + 1 := by
    intro j hj
    apply le_antisymm
    · obtain ⟨s, hs⟩ := Γ.exists_isNClique_cliqueNum
      rw [← hs.card_eq]
      exact hj.clique_le s fun a ha b hb hab => hs.isClique (mem_coe.2 ha) (mem_coe.2 hb) hab
    · obtain ⟨s, -, hcard, hs⟩ := hj.exists_clique univ_nonempty
      rw [← hcard]
      exact SimpleGraph.IsClique.card_le_cliqueNum
        fun a ha b hb hab => hs a (mem_coe.1 ha) b (mem_coe.1 hb) hab
  constructor
  · rintro ⟨S, hS⟩
    have h := hS.builtN.mono (subset_univ S)
    exact ⟨h.built, hcl h⟩
  · rintro ⟨hT, hω⟩
    obtain ⟨j, hj⟩ := hT.exists_builtN
    have : j = k := by have := hcl hj; omega
    subst this
    obtain ⟨S, -, hS⟩ := hj.exists_chain
    exact ⟨S, hS⟩

end Brouwer.Weighted
