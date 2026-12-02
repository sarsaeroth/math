import Lew
import LewShifted

/-!
# Lemma `lem:ell`, second claim

`ell_le` : `ℓ_N(u) ≤ C(u,2) + (k-1) u` for every `u ≤ T = C(N-1, k-1)`.

Proof (paper, proof of Lemma `lem:ell`, made combinatorial). Let `t = T - u`. We build an explicit
shifted family `X` of `k`-subsets of `Fin N` with `#X = g_k(t)` and every vertex degree `≤ t`:
`X = {0} * C ∪ D` on `{0} ∪ {1, …, N-1}`, where `C` is a shifted family of `t` `(k-1)`-sets and
`D` a shifted family of `KK_k(t)` `k`-sets with `∂D ⊆ C` (both colex-type, `exists_seg_fam`),
shifted up by one. The reflected complement `Y = ρ(C([N],k) ∖ X)` is shifted
(`isShifted_compl`), every vertex has degree `T - d_v(X) ≥ u` in it, and the combinatorial Lew
bound for shifted families (`lew_comb_le`, from `LewShifted.lean`) gives
`N u ≤ #Y + C(u,2) + (k-1) u = C(N,k) - g_k(t) + C(u,2) + (k-1) u`.
-/

open Finset
open scoped FinsetFamily

namespace Simplicial

open Cascade

/-! ### Shifted colex-type families -/

lemma isShifted_empty' {N : ℕ} : IsShifted (∅ : Finset (Finset (Fin N))) := by
  intro S hS; simp at hS

lemma isShifted_extend {N : ℕ} {F' : Finset (Finset (Fin N))} {A : Fin N} {m : ℕ}
    (hF' : IsShifted F') (hlt : ∀ s ∈ F', ∀ x ∈ s, x < A) (hsz : ∀ s ∈ F', #s + 1 = m) :
    IsShifted (powersetCard m (Iio A) ∪ F'.image (insert A)) := by
  intro S hS x hx y hyx hyS
  rcases mem_union.1 hS with h | h
  · obtain ⟨hsub, hc⟩ := mem_powersetCard.1 h
    refine mem_union_left _ (mem_powersetCard.2 ⟨?_, ?_⟩)
    · intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact mem_Iio.2 (hyx.trans (mem_Iio.1 (hsub hx)))
      · exact hsub (mem_of_mem_erase hz)
    · rw [card_insert_erase_eq hx hyS, hc]
  · obtain ⟨S', hS', rfl⟩ := mem_image.1 h
    have hAS' : A ∉ S' := fun hA => lt_irrefl _ (hlt S' hS' A hA)
    have hyS' : y ∉ S' := fun h => hyS (mem_insert_of_mem h)
    by_cases hxA : x = A
    · subst hxA
      rw [erase_insert hAS']
      refine mem_union_left _ (mem_powersetCard.2 ⟨?_, ?_⟩)
      · intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact mem_Iio.2 hyx
        · exact mem_Iio.2 (hlt S' hS' z hz)
      · rw [card_insert_of_notMem hyS', hsz S' hS']
    · have hxS' : x ∈ S' := (mem_insert.1 hx).resolve_left hxA
      refine mem_union_right _ (mem_image.2 ⟨insert y (S'.erase x),
        hF' S' hS' x hxS' y hyx hyS', ?_⟩)
      rw [erase_insert_of_ne (Ne.symm hxA), Finset.insert_comm]

/-- Colex-type families: for `t < C(b, i)` there are a shifted family `C` of `t` `i`-sets and a
shifted family `D` of `KK_{i+1}(t)` `(i+1)`-sets with `∂D ⊆ C`, all inside `{0, …, b-1}`. -/
lemma exists_seg_fam (i : ℕ) : ∀ (t N b : ℕ), b ≤ N → t < b.choose i →
    ∃ C D : Finset (Finset (Fin N)), (∀ s ∈ C, #s = i) ∧ (∀ s ∈ D, #s = i + 1) ∧
      (∀ s ∈ C, ∀ x ∈ s, (x : ℕ) < b) ∧ (∀ s ∈ D, ∀ x ∈ s, (x : ℕ) < b) ∧
      #C = t ∧ #D = kkv i t ∧ ∂ D ⊆ C ∧ IsShifted C ∧ IsShifted D := by
  induction i with
  | zero =>
    intro t N b _ htb
    have ht : t = 0 := by rw [Nat.choose_zero_right] at htb; omega
    subst ht
    exact ⟨∅, ∅, by simp, by simp, by simp, by simp, by simp, by simp [kkv], by simp,
      isShifted_empty', isShifted_empty'⟩
  | succ j ih =>
    intro t N b hbN htb
    have hc := choose_top_le (i := j + 1) (by omega) t
    set a0 := top (j + 1) t with ha0
    set r := t - a0.choose (j + 1) with hr
    have ha0b : a0 < b := lt_of_choose hc htb
    obtain ⟨C', D', hC'c, hD'c, hC'b, hD'b, hC'card, hD'card, hsh', hC's, hD's⟩ :=
      ih r N a0 (by omega) (sub_lt_choose j t)
    set A : Fin N := ⟨a0, by omega⟩ with hAdef
    have hAC : ∀ s ∈ C', ∀ x ∈ s, x < A := fun s hs x hx => Fin.lt_def.2 (hC'b s hs x hx)
    have hAD : ∀ s ∈ D', ∀ x ∈ s, x < A := fun s hs x hx => Fin.lt_def.2 (hD'b s hs x hx)
    have hAsC : ∀ s ∈ C', A ∉ s := fun s hs h => lt_irrefl _ (hAC s hs A h)
    have hAsD : ∀ s ∈ D', A ∉ s := fun s hs h => lt_irrefl _ (hAD s hs A h)
    have hinj : ∀ (F : Finset (Finset (Fin N))), (∀ s ∈ F, A ∉ s) →
        Set.InjOn (insert A) (F : Set (Finset (Fin N))) := by
      intro F hF u hu v hv h
      have h' : insert A u = insert A v := h
      rw [← erase_insert (hF u hu), ← erase_insert (hF v hv), h']
    have hdisj : ∀ (m : ℕ) (F : Finset (Finset (Fin N))),
        Disjoint (powersetCard m (Iio A)) (F.image (insert A)) := by
      intro m F
      rw [disjoint_left]
      intro s hs hs'
      obtain ⟨u, -, rfl⟩ := mem_image.1 hs'
      exact lt_irrefl A (mem_Iio.1 ((mem_powersetCard.1 hs).1 (mem_insert_self A u)))
    have hbnd : ∀ (m : ℕ) (F : Finset (Finset (Fin N))), (∀ s ∈ F, ∀ x ∈ s, (x : ℕ) < a0) →
        ∀ s ∈ powersetCard m (Iio A) ∪ F.image (insert A), ∀ x ∈ s, (x : ℕ) < b := by
      intro m F hF s hs x hx
      rcases mem_union.1 hs with hs | hs
      · have h1 : x < A := mem_Iio.1 ((mem_powersetCard.1 hs).1 hx)
        have h2 : (x : ℕ) < a0 := h1
        omega
      · obtain ⟨u, hu, rfl⟩ := mem_image.1 hs
        rcases mem_insert.1 hx with rfl | hx
        · exact ha0b
        · exact (hF u hu x hx).trans ha0b
    refine ⟨powersetCard (j + 1) (Iio A) ∪ C'.image (insert A),
      powersetCard (j + 2) (Iio A) ∪ D'.image (insert A), ?_, ?_, hbnd _ _ hC'b, hbnd _ _ hD'b,
      ?_, ?_, ?_, isShifted_extend hC's hAC (fun s hs => by rw [hC'c s hs]),
      isShifted_extend hD's hAD (fun s hs => by rw [hD'c s hs])⟩
    · intro s hs
      rcases mem_union.1 hs with hs | hs
      · exact (mem_powersetCard.1 hs).2
      · obtain ⟨u, hu, rfl⟩ := mem_image.1 hs
        rw [card_insert_of_notMem (hAsC u hu), hC'c u hu]
    · intro s hs
      rcases mem_union.1 hs with hs | hs
      · exact (mem_powersetCard.1 hs).2
      · obtain ⟨u, hu, rfl⟩ := mem_image.1 hs
        rw [card_insert_of_notMem (hAsD u hu), hD'c u hu]
    · rw [card_union_of_disjoint (hdisj _ _), card_powersetCard, Fin.card_Iio,
        card_image_of_injOn (hinj _ hAsC), hC'card]
      show a0.choose (j + 1) + r = t
      omega
    · rw [card_union_of_disjoint (hdisj _ _), card_powersetCard, Fin.card_Iio,
        card_image_of_injOn (hinj _ hAsD), hD'card, kkv_succ]
    · intro u hu
      rw [mem_shadow_iff] at hu
      obtain ⟨s, hs, x, hx, rfl⟩ := hu
      rcases mem_union.1 hs with hs | hs
      · refine mem_union_left _ (mem_powersetCard.2 ⟨(erase_subset _ _).trans
          (mem_powersetCard.1 hs).1, ?_⟩)
        rw [card_erase_of_mem hx, (mem_powersetCard.1 hs).2]
        omega
      · obtain ⟨s0, hs0, rfl⟩ := mem_image.1 hs
        by_cases hxA : x = A
        · subst hxA
          rw [erase_insert (hAsD s0 hs0)]
          exact mem_union_left _ (mem_powersetCard.2
            ⟨fun y hy => mem_Iio.2 (hAD s0 hs0 y hy), hD'c s0 hs0⟩)
        · rw [erase_insert_of_ne (Ne.symm hxA)]
          have hx0 : x ∈ s0 := (mem_insert.1 hx).resolve_left hxA
          exact mem_union_right _ (mem_image.2 ⟨_, hsh' (erase_mem_shadow hs0 hx0), rfl⟩)

/-! ### The cone `{0} * C ∪ D` shifted up by one -/

section Cone

variable {M : ℕ}

/-- `σ = Fin.succ : Fin M ↪ Fin (M+1)`. -/
def σs (M : ℕ) : Fin M ↪ Fin (M + 1) := ⟨Fin.succ, Fin.succ_injective _⟩

lemma σs_apply (x : Fin M) : σs M x = x.succ := rfl

lemma zero_notMem_map (s : Finset (Fin M)) : (0 : Fin (M + 1)) ∉ s.map (σs M) := by
  simp only [mem_map, σs_apply]
  rintro ⟨x, -, h⟩
  exact Fin.succ_ne_zero x h

/-- The cone family. -/
def coneFam (C D : Finset (Finset (Fin M))) : Finset (Finset (Fin (M + 1))) :=
  (C.map (mapEmbedding (σs M)).toEmbedding).image (insert 0) ∪
    D.map (mapEmbedding (σs M)).toEmbedding

lemma mem_coneFam {C D : Finset (Finset (Fin M))} {S : Finset (Fin (M + 1))} :
    S ∈ coneFam C D ↔ (∃ s ∈ C, S = insert 0 (s.map (σs M))) ∨ (∃ s ∈ D, S = s.map (σs M)) := by
  simp only [coneFam, mem_union, mem_image, mem_map, RelEmbedding.coe_toEmbedding,
    mapEmbedding_apply]
  constructor
  · rintro (⟨_, ⟨s, hs, rfl⟩, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact Or.inl ⟨s, hs, rfl⟩
    · exact Or.inr ⟨s, hs, rfl⟩
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact Or.inl ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    · exact Or.inr ⟨s, hs, rfl⟩

lemma map_insert_erase (s : Finset (Fin M)) (x y : Fin M) :
    insert (σs M y) ((s.map (σs M)).erase (σs M x)) = (insert y (s.erase x)).map (σs M) := by
  rw [← map_erase, map_insert]

lemma isShifted_coneFam {C D : Finset (Finset (Fin M))} (hC : IsShifted C) (hD : IsShifted D)
    (hsh : ∂ D ⊆ C) : IsShifted (coneFam C D) := by
  intro S hS x hx y hyx hyS
  rw [mem_coneFam] at hS ⊢
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨x', rfl⟩
  · exact absurd hyx (Fin.not_lt_zero y)
  rcases hS with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · -- `S = {0} ∪ σ(s)`
    have hx' : x' ∈ s := by
      rcases mem_insert.1 hx with h | h
      · exact absurd h (Fin.succ_ne_zero x')
      · simpa [σs_apply] using h
    rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨y', rfl⟩
    · exact absurd (mem_insert_self _ _) hyS
    have hy' : y' ∉ s := fun h => hyS (mem_insert_of_mem (by simpa [σs_apply] using h))
    have hlt : y' < x' := Fin.succ_lt_succ_iff.1 hyx
    refine Or.inl ⟨_, hC s hs x' hx' y' hlt hy', ?_⟩
    rw [erase_insert_of_ne (Ne.symm (Fin.succ_ne_zero x')), Finset.insert_comm,
      ← σs_apply, ← σs_apply, map_insert_erase]
  · have hx' : x' ∈ s := by simpa [σs_apply] using hx
    rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨y', rfl⟩
    · refine Or.inl ⟨s.erase x', hsh (erase_mem_shadow hs hx'), ?_⟩
      rw [← σs_apply, map_erase]
    · have hy' : y' ∉ s := fun h => hyS (by simpa [σs_apply] using h)
      have hlt : y' < x' := Fin.succ_lt_succ_iff.1 hyx
      refine Or.inr ⟨_, hD s hs x' hx' y' hlt hy', ?_⟩
      rw [← σs_apply, ← σs_apply, map_insert_erase]

lemma card_coneFam {C D : Finset (Finset (Fin M))} :
    #(coneFam C D) = #C + #D := by
  rw [coneFam, card_union_of_disjoint, card_image_of_injOn, card_map, card_map]
  · intro u hu v hv h
    have h' : insert 0 u = insert 0 v := h
    simp only [mem_coe, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply] at hu hv
    obtain ⟨u0, -, rfl⟩ := hu
    obtain ⟨v0, -, rfl⟩ := hv
    rw [← erase_insert (zero_notMem_map u0), ← erase_insert (zero_notMem_map v0), h']
  · rw [disjoint_left]
    intro S h1 h2
    obtain ⟨_, ⟨s, -, rfl⟩, rfl⟩ := by
      simpa only [mem_image, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply] using h1
    obtain ⟨s', -, h⟩ := by
      simpa only [mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply] using h2
    exact zero_notMem_map s' (h ▸ mem_insert_self _ _)

lemma vdeg_coneFam_zero {C D : Finset (Finset (Fin M))} : vdeg (coneFam C D) 0 ≤ #C := by
  unfold vdeg
  calc #((coneFam C D).filter (0 ∈ ·))
      ≤ #((C.map (mapEmbedding (σs M)).toEmbedding).image (insert 0)) := by
        refine card_le_card fun S hS => ?_
        rw [mem_filter] at hS
        rcases mem_union.1 hS.1 with h | h
        · exact h
        · obtain ⟨s, -, rfl⟩ := by
            simpa only [mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply] using h
          exact absurd hS.2 (zero_notMem_map s)
    _ ≤ #C := card_image_le.trans (card_map _).le

end Cone

/-! ### Lemma `lem:ell`, second claim -/

/-- **Lemma `lem:ell`** (second claim): `ℓ_N(u) ≤ C(u,2) + (k-1) u` for every
`u ≤ C(N-1, k-1)` (`2 ≤ k ≤ N`). -/
theorem ell_le {k N u : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N) (huT : u ≤ (N - 1).choose (k - 1)) :
    ell k N u ≤ (u.choose 2 : ℝ) + ((k : ℝ) - 1) * u := by
  rcases Nat.eq_zero_or_pos u with rfl | hu1
  · exact le_of_eq (ell_eq hk hkN (by omega))
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel] at huT
  set T := M.choose (k - 1) with hT
  set t := T - u with ht
  obtain ⟨C, D, hCc, hDc, -, -, hCcard, hDcard, hsh, hCs, hDs⟩ :=
    exists_seg_fam (k - 1) t M M le_rfl (by omega)
  set X := coneFam C D with hX
  have hXs : IsShifted X := isShifted_coneFam hCs hDs hsh
  have hXk : ∀ S ∈ X, #S = k := by
    intro S hS
    rcases mem_coneFam.1 hS with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · rw [card_insert_of_notMem (zero_notMem_map s), card_map, hCc s hs]; omega
    · rw [card_map, hDc s hs]; omega
  have hXcard : #X = g k t := by
    rw [hX, card_coneFam, hCcard, hDcard, g_eq_add hk]
  have hXdeg : ∀ v, vdeg X v ≤ t := by
    intro v
    have h0 : vdeg X 0 ≤ t := hCcard ▸ vdeg_coneFam_zero
    rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
    · exact h0
    · exact (hXs.vdeg_anti (Fin.succ_pos v')).trans h0
  set Ω : Finset (Finset (Fin (M + 1))) := powersetCard k univ with hΩ
  have hXΩ : X ⊆ Ω := fun S hS => mem_powersetCard.2 ⟨subset_univ _, hXk S hS⟩
  set Y := (Ω \ X).image rho with hY
  have hYs : IsShifted Y := isShifted_compl hXs k
  have hYk : ∀ S ∈ Y, #S = k := by
    intro S hS
    rw [mem_image_rho] at hS
    rw [← card_rho, (mem_powersetCard.1 (mem_sdiff.1 hS).1).2]
  have hlew := lew_comb_le (n := M + 1) (N := M + 1 + u + k) (by omega) hk Y hYs hYk u hu1
    (by omega) (by omega)
  have hdegY : ∀ v, min (vdeg Y v) u = u := by
    intro v
    rw [hY, vdeg_image_rho]
    have h1 := vdeg_sdiff hXΩ (Fin.rev v)
    have h3 : vdeg Ω (Fin.rev v) = T := by
      rw [hΩ, vdeg_powersetCard (by omega), Nat.add_sub_cancel]
    have h2 := hXdeg (Fin.rev v)
    exact min_eq_right (by omega)
  simp only [hdegY, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hlew
  have hcY : #Y + #X = (M + 1).choose k := by
    rw [hY, card_image_of_injective _ rho_injective, card_sdiff_add_card_eq_card hXΩ, hΩ,
      card_powersetCard, card_univ, Fintype.card_fin]
  have hmain : (M + 1) * u + g k t ≤ (M + 1).choose k + u.choose 2 + (k - 1) * u := by
    rw [← hXcard]; omega
  unfold ell
  rw [Nat.add_sub_cancel, ← hT, ← ht]
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hm : (((M + 1) * u + g k t : ℕ) : ℝ) ≤
      (((M + 1).choose k + u.choose 2 + (k - 1) * u : ℕ) : ℝ) := by exact_mod_cast hmain
  push_cast at hm
  rw [hk1] at hm
  push_cast
  linarith

end Simplicial
