import CertDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Completeness of the enumeration (soundness of `checkLevel`)

`RC k X`: the family `X` of `k`-sets is ridge-connected, in the form "its facets can be listed so
that each one shares all but one vertex with an earlier one" (equivalent to connectivity of the
facet-adjacency graph; `F, F'` adjacent iff `#(F \ F') = 1`).

`complete`: if the level data pass `checkLevel` (`LevelOK`), then every ridge-connected family
`X ⊆ Finset ℕ` with `#X ≤ fmax` and `E2s X ≥ thr2 #X` (`E2s` = twice the number of adjacent pairs)
is mapped by a permutation of `ℕ` onto a listed class.
-/

namespace Simplicial.Cert

open Finset

/-! ### Basic list lemmas -/

lemma memL_iff {x : ℕ} {l : List ℕ} : memL x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memL]
  | cons y l ih => simp [memL, ih, Nat.beq_eq]

lemma beqL_iff {a b : List ℕ} : beqL a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [beqL]
  | cons x a ih => cases b <;> simp [beqL, ih, Nat.beq_eq]

lemma memF_iff {H : List ℕ} {Y : List (List ℕ)} : memF H Y = true ↔ H ∈ Y := by
  induction Y with
  | nil => simp [memF]
  | cons F Y ih => simp [memF, ih, beqL_iff]

lemma memL_false {x : ℕ} {l : List ℕ} : memL x l = false ↔ x ∉ l := by
  rw [← memL_iff]; simp

lemma beqFam_iff {a b : List (List ℕ)} : beqFam a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [beqFam]
  | cons x a ih => cases b <;> simp [beqFam, ih, beqL_iff]

lemma eraseL_sublist (x : ℕ) : ∀ l : List ℕ, (eraseL x l).Sublist l
  | [] => by simp [eraseL]
  | y :: l => by
    unfold eraseL
    split
    · exact List.sublist_cons_self y l
    · exact (eraseL_sublist x l).cons₂ y

lemma mem_eraseL {x y : ℕ} : ∀ {l : List ℕ}, l.Nodup → (y ∈ eraseL x l ↔ y ≠ x ∧ y ∈ l)
  | [], _ => by simp [eraseL]
  | z :: l, hl => by
    rw [List.nodup_cons] at hl
    unfold eraseL
    split
    · rename_i h
      rw [Nat.beq_eq] at h; subst h
      constructor
      · intro hy; exact ⟨fun h => hl.1 (h ▸ hy), List.mem_cons_of_mem _ hy⟩
      · rintro ⟨hne, hy⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact absurd rfl hne
        · exact hy
    · rename_i h
      rw [Nat.beq_eq] at h
      rw [List.mem_cons, mem_eraseL hl.2, List.mem_cons]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨fun h' => h h'.symm, Or.inl rfl⟩
        · exact ⟨h1, Or.inr h2⟩
      · rintro ⟨h1, rfl | h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩

lemma insL_eq (x : ℕ) : ∀ l : List ℕ, insL x l = l.orderedInsert (· ≤ ·) x
  | [] => rfl
  | y :: l => by
    simp only [insL, List.orderedInsert, Nat.ble_eq]
    split <;> simp_all [insL_eq x l]

lemma insL_perm (x : ℕ) (l : List ℕ) : (insL x l).Perm (x :: l) := by
  rw [insL_eq]; exact List.perm_orderedInsert _ _ _

lemma sortedL_pairwise : ∀ {l : List ℕ}, sortedL l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: l, h => by
    simp only [sortedL, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := sortedL_pairwise h.2
    refine List.Pairwise.cons (fun z hz => ?_) ih
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hz)

lemma maxL_le {l : List ℕ} {v : ℕ} (hv : v ∈ l) : v ≤ maxL l := by
  induction l with
  | nil => simp at hv
  | cons y l ih =>
    simp only [maxL]
    rcases List.mem_cons.1 hv with rfl | hv
    · exact le_max_left _ _
    · exact le_trans (ih hv) (le_max_right _ _)

lemma lt_fresh {Y : List (List ℕ)} {F : List ℕ} (hF : F ∈ Y) {v : ℕ} (hv : v ∈ F) :
    v < fresh Y := by
  unfold fresh
  have := maxL_le hv
  have := maxL_le (List.mem_map_of_mem (f := maxL) hF)
  omega

/-! ### Semantic families -/

/-- the family of vertex sets of a list family -/
def famS (Z : List (List ℕ)) : Finset (Finset ℕ) := (Z.map List.toFinset).toFinset

variable {α : Type*} [DecidableEq α]

/-- number of members of `X` adjacent to `H` (`#(H \ F') = 1`) -/
def adjS (H : Finset α) (X : Finset (Finset α)) : ℕ := #(X.filter (fun F' => #(H \ F') = 1))

/-- twice the number of adjacent pairs -/
def E2s (X : Finset (Finset α)) : ℕ := ∑ F ∈ X, adjS F X

/-- Ridge-connected families of `k`-sets, listed facet by facet. -/
inductive RC (k : ℕ) : Finset (Finset α) → Prop
  | single (F : Finset α) : #F = k → RC k {F}
  | step (X : Finset (Finset α)) (F : Finset α) : RC k X → F ∉ X → #F = k →
      (∃ F' ∈ X, #(F \ F') = 1) → RC k (insert F X)

lemma RC.card_mem {k : ℕ} {X : Finset (Finset α)} (h : RC k X) : ∀ F ∈ X, #F = k := by
  induction h with
  | single F hF => intro G hG; rw [mem_singleton.1 hG]; exact hF
  | step X F _ _ hF _ ih =>
    intro G hG
    rcases mem_insert.1 hG with rfl | hG
    · exact hF
    · exact ih G hG

lemma RC.nonempty {k : ℕ} {X : Finset (Finset α)} (h : RC k X) : X.Nonempty := by
  cases h with
  | single F _ => exact singleton_nonempty F
  | step X F _ _ _ _ => exact insert_nonempty F X

lemma card_sdiff_comm {F F' : Finset α} (h : #F = #F') : #(F \ F') = #(F' \ F) := by
  have h1 := card_sdiff_add_card_inter F F'
  have h2 := card_sdiff_add_card_inter F' F
  rw [inter_comm] at h2
  omega

lemma adjS_insert {F : Finset α} {X : Finset (Finset α)} (hF : F ∉ X) :
    adjS F (insert F X) = adjS F X := by
  unfold adjS
  rw [filter_insert, if_neg (by simp)]

lemma E2s_insert {k : ℕ} {F : Finset α} {X : Finset (Finset α)} (hF : F ∉ X) (hk : #F = k)
    (hX : ∀ G ∈ X, #G = k) : E2s (insert F X) = E2s X + 2 * adjS F X := by
  unfold E2s
  rw [sum_insert hF, adjS_insert hF]
  have : ∀ G ∈ X, adjS G (insert F X) = adjS G X + (if #(G \ F) = 1 then 1 else 0) := by
    intro G hG
    unfold adjS
    rw [filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (fun h' => hF (mem_filter.1 h').1)]
    · rfl
  rw [sum_congr rfl this, sum_add_distrib]
  have h2 : ∑ G ∈ X, (if #(G \ F) = 1 then 1 else 0) = adjS F X := by
    unfold adjS
    rw [sum_boole, Nat.cast_id]
    congr 1
    exact filter_congr fun G hG => by rw [card_sdiff_comm ((hX G hG).trans hk.symm)]
  rw [h2]; ring

lemma adjS_le (F : Finset α) (X : Finset (Finset α)) : adjS F X ≤ #X :=
  card_filter_le _ _

/-! ### Images under injective maps -/

variable {β : Type*} [DecidableEq β]

/-- image of a family under a vertex map -/
def famImg (φ : α ↪ β) (X : Finset (Finset α)) : Finset (Finset β) := X.image (Finset.map φ)

lemma famImg_card (φ : α ↪ β) (X : Finset (Finset α)) : #(famImg φ X) = #X :=
  card_image_of_injective _ (Finset.map_injective φ)

lemma map_sdiff_map (φ : α ↪ β) (F F' : Finset α) : F.map φ \ F'.map φ = (F \ F').map φ := by
  ext y
  simp only [mem_sdiff, mem_map]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h⟩
    exact ⟨a, ⟨ha, fun ha' => h ⟨a, ha', rfl⟩⟩, rfl⟩
  · rintro ⟨a, ⟨ha, ha'⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ => ha' (φ.injective hba ▸ hb)⟩

lemma adjS_famImg (φ : α ↪ β) (F : Finset α) (X : Finset (Finset α)) :
    adjS (F.map φ) (famImg φ X) = adjS F X := by
  unfold adjS famImg
  rw [filter_image, card_image_of_injective _ (Finset.map_injective φ)]
  congr 1
  refine filter_congr fun G _ => ?_
  rw [map_sdiff_map, card_map]

lemma E2s_famImg (φ : α ↪ β) (X : Finset (Finset α)) : E2s (famImg φ X) = E2s X := by
  unfold E2s
  conv_lhs => unfold famImg
  rw [sum_image (fun F _ G _ h => Finset.map_injective φ h)]
  exact sum_congr rfl fun F _ => adjS_famImg φ F X

lemma famImg_insert (φ : α ↪ β) (F : Finset α) (X : Finset (Finset α)) :
    famImg φ (insert F X) = insert (F.map φ) (famImg φ X) := by
  unfold famImg; rw [image_insert]

lemma famImg_trans {γ : Type*} [DecidableEq γ] (φ : α ↪ β) (ψ : β ↪ γ) (X : Finset (Finset α)) :
    famImg ψ (famImg φ X) = famImg (φ.trans ψ) X := by
  unfold famImg
  rw [image_image]
  congr 1
  funext F
  simp [Function.comp, Finset.map_map]

lemma RC.famImg {k : ℕ} (φ : α ↪ β) {X : Finset (Finset α)} (h : RC k X) : RC k (famImg φ X) := by
  induction h with
  | single F hF =>
    unfold Cert.famImg; rw [image_singleton]; exact RC.single _ (by rw [card_map, hF])
  | step X F _ hFX hF hadj ih =>
    rw [famImg_insert]
    refine RC.step _ _ ih ?_ (by rw [card_map, hF]) ?_
    · intro h
      unfold Cert.famImg at h
      obtain ⟨G, hG, hGF⟩ := mem_image.1 h
      exact hFX (Finset.map_injective φ hGF ▸ hG)
    · obtain ⟨F', hF', h1⟩ := hadj
      exact ⟨F'.map φ, mem_image_of_mem _ hF', by rw [map_sdiff_map, card_map, h1]⟩

/-! ### Swap lists -/

/-- the permutation `σ` with `σ v = applySw l v` -/
def swE : List (ℕ × ℕ) → Equiv.Perm ℕ
  | [] => Equiv.refl ℕ
  | p :: l => (swE l).trans (Equiv.swap p.1 p.2)

lemma swE_apply : ∀ (l : List (ℕ × ℕ)) (v : ℕ), swE l v = applySw l v
  | [], v => rfl
  | p :: l, v => by
    simp only [swE, Equiv.trans_apply, applySw, swE_apply l v, Equiv.swap_apply_def, Nat.beq_eq]

lemma toFinset_imgF (sw : List (ℕ × ℕ)) (F : List ℕ) :
    (imgF sw F).toFinset = F.toFinset.map (swE sw).toEmbedding := by
  unfold imgF
  rw [List.toFinset_eq_of_perm _ _ (List.perm_insertionSort _ _), List.toFinset_map,
    map_eq_image]
  congr 1
  funext v
  simp [swE_apply]

lemma famS_imgFam (sw : List (ℕ × ℕ)) (X : List (List ℕ)) :
    famS (imgFam sw X) = famImg (swE sw).toEmbedding (famS X) := by
  unfold famS imgFam famImg
  rw [List.toFinset_eq_of_perm _ _ ((List.perm_insertionSort _ _).map _), List.map_map,
    show (List.toFinset ∘ imgF sw) = (Finset.map (swE sw).toEmbedding) ∘ List.toFinset from
      funext fun F => toFinset_imgF sw F, ← List.map_map, List.toFinset_map]

lemma famS_append (Y : List (List ℕ)) (H : List ℕ) :
    famS (Y ++ [H]) = insert H.toFinset (famS Y) := by
  unfold famS
  rw [List.map_append, List.toFinset_append, union_comm, insert_eq]
  congr 1

/-! ### Validity and the link `e2L = E2s` -/

lemma validFam_facets {k : ℕ} : ∀ {Z : List (List ℕ)}, validFam k Z = true →
    ∀ F ∈ Z, F.Pairwise (· < ·) ∧ F.Nodup ∧ F.length = k
  | [], _ => by simp
  | F :: Y, h => by
    simp only [validFam, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
    intro G hG
    rcases List.mem_cons.1 hG with rfl | hG
    · have hp := sortedL_pairwise h.1.1.1
      exact ⟨hp, hp.imp ne_of_lt, h.1.1.2⟩
    · exact validFam_facets h.2 G hG

lemma eq_of_toFinset_eq {a b : List ℕ} (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·))
    (h : a.toFinset = b.toFinset) : a = b := by
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun x y _ _ h1 h2 => absurd (h1.trans h2)
    (lt_irrefl _)) ha hb ?_
  exact List.perm_of_nodup_nodup_toFinset_eq (ha.imp ne_of_lt) (hb.imp ne_of_lt) h

lemma validFam_nodup {k : ℕ} : ∀ {Z : List (List ℕ)}, validFam k Z = true →
    (Z.map List.toFinset).Nodup
  | [], _ => by simp
  | F :: Y, h => by
    have hf := validFam_facets h
    simp only [validFam, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, validFam_nodup h.2⟩
    obtain ⟨G, hG, hGF⟩ := List.mem_map.1 hm
    have : G = F := eq_of_toFinset_eq (hf G (List.mem_cons_of_mem _ hG)).1
      (hf F List.mem_cons_self).1 hGF
    subst this
    have := memF_iff.2 hG
    rw [h.1.2] at this
    exact Bool.false_ne_true this

lemma card_famS {k : ℕ} {Z : List (List ℕ)} (h : validFam k Z = true) : #(famS Z) = Z.length := by
  unfold famS; rw [List.toFinset_card_of_nodup (validFam_nodup h), List.length_map]

lemma diffL_length {a b : List ℕ} (ha : a.Nodup) :
    (diffL a b).length = #(a.toFinset \ b.toFinset) := by
  unfold diffL
  rw [← List.toFinset_card_of_nodup (ha.filter _), List.toFinset_filter]
  congr 1
  ext x
  simp [memL_iff, memL_false]

lemma adjN_eq {k : ℕ} {Z : List (List ℕ)} (hZ : validFam k Z = true) {H : List ℕ} (hH : H.Nodup) :
    adjN H Z = adjS H.toFinset (famS Z) := by
  have hnd := validFam_nodup hZ
  unfold adjN adjS famS
  set q : Finset ℕ → Bool := fun S => decide (#(H.toFinset \ S) = 1) with hq
  have e1 : Z.filter (fun F => Nat.beq (diffL H F).length 1) = Z.filter (q ∘ List.toFinset) :=
    List.filter_congr fun F _ => by
      rw [Bool.eq_iff_iff]; simp [q, diffL_length hH, Nat.beq_eq]
  rw [e1, ← List.length_map (f := List.toFinset), ← List.filter_map,
    ← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext S
  simp [q, List.mem_filter, List.mem_toFinset]

lemma e2L_eq {k : ℕ} {Z : List (List ℕ)} (hZ : validFam k Z = true) : e2L Z = E2s (famS Z) := by
  unfold e2L E2s
  have hf := validFam_facets hZ
  rw [show famS Z = (Z.map List.toFinset).toFinset from rfl,
    List.sum_toFinset _ (validFam_nodup hZ), List.map_map]
  congr 1
  refine List.map_congr_left fun F hF => ?_
  simp only [Function.comp]
  exact adjN_eq hZ (hf F hF).2.1

/-! ### Trees -/

lemma BT.lookup_mem : ∀ {T : BT} {i : ℕ} {Z : List (List ℕ)}, T.lookup i = some Z → Z ∈ T.toL
  | .em, _, _, h => by simp [BT.lookup] at h
  | .lf z, _, _, h => by simp [BT.lookup] at h; simp [BT.toL, h]
  | .nd l r, i, Z, h => by
    unfold BT.lookup at h
    split at h
    · exact List.mem_append_left _ (BT.lookup_mem h)
    · exact List.mem_append_right _ (BT.lookup_mem h)

/-! ### A permutation of `ℕ` moving a finite set onto an initial segment -/

lemma exists_perm_range (s : Finset ℕ) :
    ∃ σ : Equiv.Perm ℕ, s.map σ.toEmbedding = range #s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl ℕ, by simp⟩
  | insert a s ha ih =>
    obtain ⟨σ, hσ⟩ := ih
    have hmem : ∀ x ∈ s, σ x < #s := fun x hx =>
      mem_range.1 (hσ ▸ mem_map_of_mem σ.toEmbedding hx)
    have hb : #s ≤ σ a := by
      by_contra hlt
      have : σ a ∈ s.map σ.toEmbedding := by rw [hσ]; exact mem_range.2 (by omega)
      obtain ⟨y, hy, hya⟩ := mem_map.1 this
      exact ha (σ.injective hya ▸ hy)
    have hfix : ∀ x ∈ s, Equiv.swap (σ a) #s (σ x) = σ x := fun x hx =>
      Equiv.swap_apply_of_ne_of_ne (fun h => ha (σ.injective h ▸ hx))
        (by have := hmem x hx; omega)
    refine ⟨σ.trans (Equiv.swap (σ a) #s), ?_⟩
    rw [card_insert_of_notMem ha, map_insert, range_add_one, ← hσ]
    congr 1
    · simp
    · ext y
      simp only [mem_map, Equiv.toEmbedding_apply, Equiv.trans_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hfix x hx).symm⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hfix x hx⟩

/-! ### The completeness theorem -/

theorem complete (k fmax : ℕ) (T : ℕ → BT) (thr2 : ℕ → ℕ)
    (h1 : (T 1).toL = [[List.range k]])
    (hval : ∀ f, 1 ≤ f → f ≤ fmax → validT k (T f) = true)
    (hlev : ∀ f, 2 ≤ f → f ≤ fmax → LevelOK (thr2 f) (T (f - 1)) (T f))
    (hthr : ∀ f, 2 ≤ f → f ≤ fmax → thr2 (f - 1) = 0 ∨ thr2 (f - 1) + 2 * (f - 1) ≤ thr2 f) :
    ∀ X : Finset (Finset ℕ), RC k X → #X ≤ fmax → thr2 #X ≤ E2s X →
      ∃ σ : Equiv.Perm ℕ, ∃ Z ∈ (T #X).toL, famImg σ.toEmbedding X = famS Z := by
  intro X hX
  induction hX with
  | single F hF =>
    intro _ _
    obtain ⟨σ, hσ⟩ := exists_perm_range F
    refine ⟨σ, [List.range k], ?_, ?_⟩
    · rw [card_singleton, h1]; exact List.mem_singleton_self _
    · unfold famImg famS
      rw [image_singleton, hσ, hF]
      ext E; simp only [mem_singleton, List.map_cons, List.map_nil, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq]
      constructor <;> rintro rfl <;> ext v <;> simp
  | step Y F hY hFY hFk hadj ih =>
    intro hfmax hthrX
    have hYk := hY.card_mem
    set f := #Y + 1 with hf
    have hcard : #(insert F Y) = f := card_insert_of_notMem hFY
    rw [hcard] at hfmax hthrX ⊢
    have hY1 : 1 ≤ #Y := card_pos.2 hY.nonempty
    have hE := E2s_insert hFY hFk hYk
    have hadjle := adjS_le F Y
    -- the parent satisfies its threshold
    have hthrY : thr2 #Y ≤ E2s Y := by
      rcases hthr f (by omega) hfmax with h0 | h0
      · rw [show f - 1 = #Y by omega] at h0; rw [h0]; exact Nat.zero_le _
      · rw [show f - 1 = #Y by omega] at h0; omega
    obtain ⟨σ, Z', hZ', hσZ⟩ := ih (by omega) hthrY
    have hvalZ' : validFam k Z' = true := by
      have := hval #Y hY1 (by omega)
      exact List.all_eq_true.1 this Z' hZ'
    have hfac := validFam_facets hvalZ'
    -- an adjacent facet and the ridge
    obtain ⟨F', hF'Y, hFF'⟩ := hadj
    have hF'k := hYk F' hF'Y
    have hσF' : F'.map σ.toEmbedding ∈ famS Z' := by
      rw [← hσZ]; exact mem_image_of_mem _ hF'Y
    obtain ⟨L, hLZ, hLF'⟩ : ∃ L ∈ Z', L.toFinset = F'.map σ.toEmbedding := by
      unfold famS at hσF'
      rw [List.mem_toFinset] at hσF'
      obtain ⟨L, hL, h⟩ := List.mem_map.1 hσF'
      exact ⟨L, hL, h⟩
    have hLnd := (hfac L hLZ).2.1
    set S := F.map σ.toEmbedding with hS
    set S' := F'.map σ.toEmbedding with hS'
    have hSk : #S = k := by rw [hS, card_map, hFk]
    have hS'k : #S' = k := by rw [hS', card_map, hF'k]
    have hd1 : #(S \ S') = 1 := by rw [hS, hS', map_sdiff_map, card_map, hFF']
    have hd2 : #(S' \ S) = 1 := by rw [← card_sdiff_comm (hSk.trans hS'k.symm)]; exact hd1
    obtain ⟨x, hx⟩ := card_eq_one.1 hd2
    obtain ⟨w, hw⟩ := card_eq_one.1 hd1
    have hxS' : x ∈ S' := (mem_sdiff.1 (hx ▸ mem_singleton_self x)).1
    have hxS : x ∉ S := (mem_sdiff.1 (hx ▸ mem_singleton_self x)).2
    have hwS : w ∈ S := (mem_sdiff.1 (hw ▸ mem_singleton_self w)).1
    have hwS' : w ∉ S' := (mem_sdiff.1 (hw ▸ mem_singleton_self w)).2
    set G := eraseL x L with hG
    have hGnd : G.Nodup := (eraseL_sublist x L).nodup hLnd
    have hGset : G.toFinset = S'.erase x := by
      ext y; rw [List.mem_toFinset, mem_eraseL hLnd, mem_erase, ← List.mem_toFinset, hLF']
    have hSeq : S = insert w (S'.erase x) := by
      symm
      refine eq_of_subset_of_card_le ?_ ?_
      · intro y hy
        rcases mem_insert.1 hy with rfl | hy
        · exact hwS
        · obtain ⟨hyx, hyS'⟩ := mem_erase.1 hy
          by_contra hyS
          have : y ∈ S' \ S := mem_sdiff.2 ⟨hyS', hyS⟩
          rw [hx, mem_singleton] at this
          exact hyx this
      · rw [card_insert_of_notMem (fun h => hwS' (mem_erase.1 h).2), card_erase_of_mem hxS', hS'k,
          hSk]
        have : 1 ≤ k := by
          have := card_pos.2 ⟨w, hwS⟩; omega
        omega
    -- all vertices of `Z'` are below `m`
    set m := fresh Z' with hm
    have hvert : ∀ E ∈ famS Z', ∀ v ∈ E, v < m := by
      intro E hE v hv
      unfold famS at hE
      rw [List.mem_toFinset] at hE
      obtain ⟨L', hL', rfl⟩ := List.mem_map.1 hE
      exact lt_fresh hL' (List.mem_toFinset.1 hv)
    have hGm : ∀ v ∈ S'.erase x, v < m := fun v hv =>
      hvert S' hσF' v (mem_erase.1 hv).2
    -- move the new vertex to at most `m`
    obtain ⟨σ', w', hσ'Z, hσ'F, hw'm, hw'G⟩ : ∃ (σ' : Equiv.Perm ℕ) (w' : ℕ),
        famImg σ'.toEmbedding Y = famS Z' ∧ F.map σ'.toEmbedding = insert w' (S'.erase x) ∧
        w' ≤ m ∧ w' ∉ S'.erase x := by
      by_cases hwm : w ≤ m
      · exact ⟨σ, w, hσZ, hSeq, hwm, fun h => hwS' (mem_erase.1 h).2⟩
      · refine ⟨σ.trans (Equiv.swap w m), m, ?_, ?_, le_refl m, fun h => ?_⟩
        · have hfix : ∀ E ∈ famS Z', E.map (Equiv.swap w m).toEmbedding = E := by
            intro E hE
            ext v
            constructor
            · intro hv
              obtain ⟨u, hu, rfl⟩ := mem_map.1 hv
              have := hvert E hE u hu
              simp only [Equiv.toEmbedding_apply]
              rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]; exact hu
            · intro hv
              have := hvert E hE v hv
              refine mem_map.2 ⟨v, hv, ?_⟩
              simp only [Equiv.toEmbedding_apply]
              exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
          rw [show (σ.trans (Equiv.swap w m)).toEmbedding = σ.toEmbedding.trans
            (Equiv.swap w m).toEmbedding from rfl, ← famImg_trans, hσZ]
          unfold famImg
          ext E
          simp only [mem_image]
          constructor
          · rintro ⟨E', hE', rfl⟩; rw [hfix E' hE']; exact hE'
          · intro hE; exact ⟨E, hE, hfix E hE⟩
        · rw [show (σ.trans (Equiv.swap w m)).toEmbedding = σ.toEmbedding.trans
            (Equiv.swap w m).toEmbedding from rfl, ← Finset.map_map, ← hS, hSeq, map_insert]
          congr 1
          · simp [Equiv.swap_apply_left]
          · ext v
            constructor
            · intro hv
              obtain ⟨u, hu, rfl⟩ := mem_map.1 hv
              have := hGm u hu
              simp only [Equiv.toEmbedding_apply]
              rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]; exact hu
            · intro hv
              have := hGm v hv
              refine mem_map.2 ⟨v, hv, ?_⟩
              simp only [Equiv.toEmbedding_apply]
              exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
        · have := hGm m h; omega
    -- the extension
    set H := insL w' G with hH
    have hw'G' : w' ∉ G := by
      intro h; apply hw'G; rw [← hGset]; exact List.mem_toFinset.2 h
    have hHnd : H.Nodup := (insL_perm w' G).nodup_iff.2 (List.nodup_cons.2 ⟨hw'G', hGnd⟩)
    have hHset : H.toFinset = F.map σ'.toEmbedding := by
      rw [hσ'F, ← hGset]
      ext y
      rw [List.mem_toFinset, hH, (insL_perm w' G).mem_iff, List.mem_cons, mem_insert,
        List.mem_toFinset]
    have hHnot : H ∉ Z' := by
      intro hHZ
      have : F.map σ'.toEmbedding ∈ famImg σ'.toEmbedding Y := by
        rw [hσ'Z, ← hHset]; unfold famS
        exact List.mem_toFinset.2 (List.mem_map_of_mem hHZ)
      unfold famImg at this
      obtain ⟨E, hE, hEF⟩ := mem_image.1 this
      exact hFY (Finset.map_injective _ hEF ▸ hE)
    have hHext : H ∈ exts Z' := by
      unfold exts
      refine List.mem_flatMap.2 ⟨L, hLZ, List.mem_flatMap.2 ⟨x, ?_, ?_⟩⟩
      · rw [← List.mem_toFinset, hLF']; exact hxS'
      · unfold extsW
        refine List.mem_filterMap.2 ⟨w', List.mem_range.2 (by omega), ?_⟩
        have h1 : memL w' (eraseL x L) = false := by
          rw [Bool.eq_false_iff]; intro h; exact hw'G' (memL_iff.1 h)
        have h2 : memF (insL w' (eraseL x L)) Z' = false := by
          rw [Bool.eq_false_iff]; intro h; exact hHnot (memF_iff.1 h)
        simp only [h1, h2]; rfl
    have hthrH : thr2 f ≤ e2L Z' + 2 * adjN H Z' := by
      rw [e2L_eq hvalZ', adjN_eq hvalZ' hHnd, hHset, ← hσ'Z, E2s_famImg, adjS_famImg]
      omega
    obtain ⟨wt, hwt⟩ := hlev f (by omega) hfmax Z' (by rw [show f - 1 = #Y by omega]; exact hZ')
      H hHext hthrH
    unfold validW at hwt
    split at hwt
    · rename_i Z hlook
      refine ⟨σ'.trans (swE wt.2), Z, BT.lookup_mem hlook, ?_⟩
      rw [← beqFam_iff.1 hwt, famS_imgFam, famS_append, hHset, ← hσ'Z, ← famImg_insert,
        famImg_trans]
      rfl
    · exact absurd hwt Bool.false_ne_true

end Simplicial.Cert
