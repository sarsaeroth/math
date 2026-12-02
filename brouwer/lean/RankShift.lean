import RankForm

/-!
# Theorem `thm:rank` modulo one rank inequality for combinatorial shifting

`RankBound k` (Theorem `thm:rank`: `#Y ≤ g_k(rank{b_S : S ∈ Y})` for every family `Y` of
`k`-sets) is reduced here to a single linear-algebra statement about the combinatorial shift
`S_{ij}` (`i < j`), which replaces each `S ∋ j`, `S ∌ i` by `S - j + i` unless that set is
already present:

  `ShiftRankMono`: `rank{b_S : S ∈ S_{ij}(Y)} ≤ rank{b_S : S ∈ Y}`.

* `rankBound_of_shiftRankMono`: `ShiftRankMono → RankBound k` for every `k ≥ 2`. Shifting
  preserves size and uniformity and strictly lowers `∑_{S ∈ Y} wt S` while `Y` is not shifted; a
  shifted family satisfies the bound (`rankBound_shifted`); and `g_k` is monotone.

`ShiftRankMono` itself is **not** proved here (see note 05, "Lean formalization (final round,
shifted)"); it was checked numerically on 20000 random families.
-/

open Finset Matrix

namespace Simplicial

open Cascade

section Shift

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- One set under the shift `S_{ij}`. -/
def shiftStep (i j : V) (Y : Finset (Finset V)) (S : Finset V) : Finset V :=
  if j ∈ S ∧ i ∉ S ∧ insert i (S.erase j) ∉ Y then insert i (S.erase j) else S

/-- The combinatorial shift `S_{ij}(Y)`. -/
def shiftOp (i j : V) (Y : Finset (Finset V)) : Finset (Finset V) := Y.image (shiftStep i j Y)

lemma shiftStep_injOn (i j : V) (Y : Finset (Finset V)) :
    Set.InjOn (shiftStep i j Y) Y := by
  intro S hS S' hS' h
  simp only [mem_coe] at hS hS'
  unfold shiftStep at h
  split_ifs at h with h1 h2 h2
  · have e1 : (insert i (S.erase j)).erase i = S.erase j :=
      erase_insert (fun hm => h1.2.1 (mem_of_mem_erase hm))
    have e2 : (insert i (S'.erase j)).erase i = S'.erase j :=
      erase_insert (fun hm => h2.2.1 (mem_of_mem_erase hm))
    have : S.erase j = S'.erase j := by rw [← e1, ← e2, h]
    rw [← insert_erase h1.1, ← insert_erase h2.1, this]
  · exact absurd (h ▸ hS') h1.2.2
  · exact absurd (h ▸ hS) h2.2.2
  · exact h

lemma card_shiftOp (i j : V) (Y : Finset (Finset V)) : #(shiftOp i j Y) = #Y :=
  card_image_of_injOn (shiftStep_injOn i j Y)

lemma card_shiftStep (i j : V) (Y : Finset (Finset V)) (S : Finset V) :
    #(shiftStep i j Y S) = #S := by
  unfold shiftStep
  split_ifs with h
  · exact card_insert_erase_eq h.1 h.2.1
  · rfl

lemma wt_moved_lt {i j : V} (hij : i < j) {S : Finset V} (hj : j ∈ S) (hi : i ∉ S) :
    wt (insert i (S.erase j)) < wt S := by
  have hjn : j ∉ insert i (S.erase j) := by
    rw [mem_insert, mem_erase]
    rintro (h | ⟨h, _⟩)
    · exact absurd h (ne_of_gt hij)
    · exact h rfl
  have h := wt_upshift (mem_insert_self i (S.erase j)) hjn hij
  have e : insert j ((insert i (S.erase j)).erase i) = S := by
    rw [erase_insert (fun hm => hi (mem_of_mem_erase hm)), insert_erase hj]
  rwa [e] at h

lemma wt_shiftStep_le {i j : V} (hij : i < j) (Y : Finset (Finset V)) (S : Finset V) :
    wt (shiftStep i j Y S) ≤ wt S := by
  unfold shiftStep
  split_ifs with h
  · exact (wt_moved_lt hij h.1 h.2.1).le
  · exact le_rfl

/-- **The missing lemma.** Combinatorial shifting does not increase the rank of the boundary
vectors. -/
def ShiftRankMono : Prop :=
  ∀ (n : ℕ) (Y : Finset (Finset (Fin n))) (i j : Fin n), i < j →
    (bdryMat (shiftOp i j Y)).rank ≤ (bdryMat Y).rank

end Shift

/-- **Theorem `thm:rank` from `ShiftRankMono`.** -/
theorem rankBound_of_shiftRankMono (k : ℕ) (hk : 2 ≤ k) (hmono : ShiftRankMono) :
    RankBound k := by
  intro n
  suffices h : ∀ (w : ℕ) (Y : Finset (Finset (Fin n))), ∑ S ∈ Y, wt S = w →
      (∀ S ∈ Y, #S = k) → #Y ≤ g k (bdryMat Y).rank from fun Y hY => h _ Y rfl hY
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  intro Y hw hYk
  by_cases hsh : IsShifted Y
  · exact rankBound_shifted k hk n Y hsh hYk
  · unfold IsShifted at hsh
    push_neg at hsh
    obtain ⟨S, hS, x, hx, y, hyx, hyS, hnot⟩ := hsh
    have hlt : ∑ T ∈ shiftOp y x Y, wt T < w := by
      rw [shiftOp, sum_image (shiftStep_injOn y x Y), ← hw]
      refine sum_lt_sum (fun T _ => wt_shiftStep_le hyx Y T) ⟨S, hS, ?_⟩
      have hmove : shiftStep y x Y S = insert y (S.erase x) := by
        unfold shiftStep
        rw [if_pos ⟨hx, hyS, hnot⟩]
      rw [hmove]
      exact wt_moved_lt hyx hx hyS
    have hk' : ∀ T ∈ shiftOp y x Y, #T = k := by
      intro T hT
      rw [shiftOp, mem_image] at hT
      obtain ⟨S0, hS0, rfl⟩ := hT
      rw [card_shiftStep, hYk S0 hS0]
    have h1 := ih _ hlt (shiftOp y x Y) rfl hk'
    rw [card_shiftOp] at h1
    exact h1.trans (g_mono hk (hmono n Y y x hyx))

end Simplicial
