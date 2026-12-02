import ShiftRank

/-!
# Sharpness of Theorem `thm:rank`: `g_k(t) = max{|Y| : rank{b_S : S ∈ Y} ≤ t}`

* `rank_nearCone`: if every member of `F` avoiding the least vertex `m` has all its
  `m`-shifts `S - x + m` in `F` (a near-cone), then `rank ∂ = d_m`.
* `rankBound_sharp`: for `k ≥ 2` and every `t` there is a family `Y` of `k`-sets with
  `rank{b_S} = t` and `|Y| = g_k(t)`: the cone over `t` ridges containing the shadow of an extremal
  Kruskal–Katona family `D` (`exists_KK`), together with `D`. With `rankBound` this gives
  `g_k(t) = max{|Y| : rank ≤ t}` (`g_eq_max_rank`).
-/

open Finset Matrix
open scoped FinsetFamily

namespace Simplicial

open Cascade

/-- **Rank of a near-cone.** -/
theorem rank_nearCone {V : Type*} [Fintype V] [LinearOrder V] (F : Finset (Finset V)) (m : V)
    (hm : ∀ v, m ≤ v) (hnc : ∀ S ∈ F, m ∉ S → ∀ x ∈ S, insert m (S.erase x) ∈ F) :
    (bdryMat F).rank = vdeg F m := by
  have hlow : ∀ S ∈ F, ∀ y ∈ S, m ≤ y := fun _ _ y _ => hm y
  rw [← rank_self_mul_transpose, ← laplacian_eq_bdryMat,
    rank_eq_of_charpoly (laplacian_isHermitian F) cone_isHermitian (charpoly_cone hlow hnc),
    rank_cone hnc, vdeg_cone (m := m) m, if_pos rfl]

/-- **Equality in Theorem `thm:rank`.** For `k ≥ 2` and every `t` there is a family of
`k`-sets whose boundary vectors have rank exactly `t` and which has exactly `g_k(t)` members. -/
theorem rankBound_sharp (k : ℕ) (hk : 2 ≤ k) (t : ℕ) :
    ∃ (N : ℕ) (Y : Finset (Finset (Fin N))), (∀ S ∈ Y, #S = k) ∧
      (bdryMat Y).rank = t ∧ #Y = g k t := by
  obtain ⟨n, D, hDk, hDsh, hDcard⟩ := exists_KK hk t
  let e : Fin n ↪ Fin (n + t + k + 1) :=
    ⟨fun x => ⟨x.val + 1, by have := x.isLt; omega⟩, fun a b h => by
      simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩
  let D' := D.map (mapEmbedding e).toEmbedding
  have hD'k : ∀ s ∈ D', #s = k := sized_map e D hDk
  have hD'0 : ∀ s ∈ D', (0 : Fin (n + t + k + 1)) ∉ s := by
    intro s hs h0
    rw [mem_map] at hs
    obtain ⟨s0, -, rfl⟩ := hs
    simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_map] at h0
    obtain ⟨x, -, hx⟩ := h0
    have h1 : (e x).val = x.val + 1 := rfl
    have h2 := congrArg Fin.val hx
    rw [h1] at h2
    simp at h2
  have hD'sh : #(∂ D') ≤ t := (card_shadow_map_emb_le e D).trans hDsh
  let P : Finset (Finset (Fin (n + t + k + 1))) := powersetCard (k - 1) (univ.erase 0)
  have hshP : ∂ D' ⊆ P := by
    intro G hG
    rw [mem_shadow_iff] at hG
    obtain ⟨s, hs, a, ha, rfl⟩ := hG
    rw [mem_powersetCard]
    refine ⟨fun y hy => mem_erase.2 ⟨fun h0 => hD'0 s hs (h0 ▸ mem_of_mem_erase hy),
      mem_univ _⟩, ?_⟩
    rw [card_erase_of_mem ha, hD'k s hs]
  have hPcard : t ≤ #P := by
    show t ≤ #(powersetCard (k - 1) (univ.erase (0 : Fin (n + t + k + 1))))
    rw [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
    have h1 := lt_choose_add (i := k - 1) (by omega) t
    rw [show t + (k - 1) + 1 = t + k by omega] at h1
    have h2 := Nat.choose_le_choose (k - 1) (show t + k ≤ n + t + k by omega)
    omega
  obtain ⟨L, hLsub, hLP, hLcard⟩ := exists_subsuperset_card_eq hshP hD'sh hPcard
  have hL0 : ∀ G ∈ L, (0 : Fin (n + t + k + 1)) ∉ G ∧ #G = k - 1 := by
    intro G hG
    have := mem_powersetCard.1 (hLP hG)
    exact ⟨fun h0 => (mem_erase.1 (this.1 h0)).1 rfl, this.2⟩
  have hinj : Set.InjOn (insert (0 : Fin (n + t + k + 1))) (L : Set (Finset (Fin (n + t + k + 1)))) := by
    intro G1 h1 G2 h2 h
    have e1 := erase_insert (hL0 G1 h1).1
    have e2 := erase_insert (hL0 G2 h2).1
    rw [← e1, ← e2, h]
  let Y := L.image (insert 0) ∪ D'
  have hdisj : Disjoint (L.image (insert (0 : Fin (n + t + k + 1)))) D' := by
    rw [disjoint_left]
    intro S hS hSD
    obtain ⟨G, -, rfl⟩ := mem_image.1 hS
    exact hD'0 _ hSD (mem_insert_self _ _)
  refine ⟨n + t + k + 1, Y, ?_, ?_, ?_⟩
  · intro S hS
    rcases mem_union.1 hS with hS | hS
    · obtain ⟨G, hG, rfl⟩ := mem_image.1 hS
      rw [card_insert_of_notMem (hL0 G hG).1, (hL0 G hG).2]
      omega
    · exact hD'k S hS
  · have hnc : ∀ S ∈ Y, (0 : Fin (n + t + k + 1)) ∉ S → ∀ x ∈ S, insert 0 (S.erase x) ∈ Y := by
      intro S hS h0 x hx
      rcases mem_union.1 hS with hS' | hS'
      · obtain ⟨G, -, rfl⟩ := mem_image.1 hS'
        exact absurd (mem_insert_self _ _) h0
      · exact mem_union.2 (Or.inl (mem_image_of_mem _ (hLsub (erase_mem_shadow hS' hx))))
    rw [rank_nearCone Y 0 (fun v => Fin.zero_le v) hnc]
    have hf : Y.filter (fun S => (0 : Fin (n + t + k + 1)) ∈ S) = L.image (insert 0) := by
      ext S
      simp only [mem_filter, Y, mem_union]
      constructor
      · rintro ⟨hS | hS, h0⟩
        · exact hS
        · exact absurd h0 (hD'0 S hS)
      · intro hS
        obtain ⟨G, -, rfl⟩ := mem_image.1 hS
        exact ⟨Or.inl hS, mem_insert_self _ _⟩
    unfold vdeg
    rw [hf, card_image_of_injOn hinj, hLcard]
  · rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj, hLcard, card_map, hDcard]
    have := self_le_g hk t
    omega

/-- **`g_k(t) = max{|Y| : rank{b_S : S ∈ Y} ≤ t}`** (Theorem `thm:rank`, both halves). -/
theorem g_eq_max_rank (k : ℕ) (hk : 2 ≤ k) (t : ℕ) :
    (∀ (n : ℕ) (Y : Finset (Finset (Fin n))), (∀ S ∈ Y, #S = k) → (bdryMat Y).rank ≤ t →
      #Y ≤ g k t) ∧
    ∃ (N : ℕ) (Y : Finset (Finset (Fin N))), (∀ S ∈ Y, #S = k) ∧ (bdryMat Y).rank ≤ t ∧
      #Y = g k t := by
  refine ⟨fun n Y hYk hr => (rankBound k hk n Y hYk).trans (g_mono hk hr), ?_⟩
  obtain ⟨N, Y, hYk, hr, hc⟩ := rankBound_sharp k hk t
  exact ⟨N, Y, hYk, hr.le, hc⟩

end Simplicial
