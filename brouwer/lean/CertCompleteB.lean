import CertBits
import CertSpectral
import Mathlib.Data.Nat.BitIndices

/-!
# Soundness of the bitmask checkers (`CertBits.lean`)

`mset m` is the vertex set of the mask `m`, `famB Z` the family of a list of masks.
`completeM` is `complete` for mask data (with vertex embeddings instead of permutations), and
`case_boundM` the corresponding case theorem.
-/

namespace Simplicial.Cert

open Finset

/-! ### Masks as sets -/

def mset (m : ℕ) : Finset ℕ := m.bitIndices.toFinset

lemma mem_mset {m v : ℕ} : v ∈ mset m ↔ m.testBit v = true := by
  simp [mset, Nat.mem_bitIndices]

lemma beq_false' {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

lemma mset_inj {a b : ℕ} (h : mset a = mset b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have := congrArg (i ∈ ·) h
  simp only [mem_mset, eq_iff_iff] at this
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

lemma mset_zero : mset 0 = ∅ := by ext v; simp [mem_mset]

lemma mset_land (a b : ℕ) : mset (a &&& b) = mset a ∩ mset b := by
  ext v; simp [mem_mset, Nat.testBit_and]

lemma mset_lor (a b : ℕ) : mset (a ||| b) = mset a ∪ mset b := by
  ext v; simp [mem_mset, Nat.testBit_or]

lemma mset_pow (p : ℕ) : mset (2 ^ p) = {p} := by
  ext v; simp [mem_mset, Nat.testBit_two_pow, eq_comm]

lemma mset_sdiff (a b : ℕ) : mset (a ^^^ (a &&& b)) = mset a \ mset b := by
  ext v; simp only [mem_mset, Nat.testBit_xor, Nat.testBit_and, mem_sdiff]
  cases ha : a.testBit v <;> cases hb : b.testBit v <;> simp

lemma mset_erase {F x : ℕ} (hx : F.testBit x = true) : mset (F ^^^ 2 ^ x) = (mset F).erase x := by
  ext v; simp only [mem_mset, Nat.testBit_xor, Nat.testBit_two_pow, mem_erase]
  by_cases h : x = v
  · subst h; simp [hx]
  · simp [h, Ne.symm h]

lemma mset_insert (G w : ℕ) : mset (G ||| 2 ^ w) = insert w (mset G) := by
  rw [mset_lor, mset_pow, union_comm]; rfl

lemma pow2_of : ∀ d : ℕ, d ≠ 0 → d &&& (d - 1) = 0 → ∃ p, d = 2 ^ p := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro h0 h
  have hb : ∀ i, ((d / 2).testBit i && ((d - 1) / 2).testBit i) = false := by
    intro i
    have := congrArg (fun n => Nat.testBit n (i + 1)) h
    rwa [Nat.testBit_and, Nat.testBit_add_one, Nat.testBit_add_one, Nat.zero_testBit] at this
  rcases Nat.even_or_odd d with ⟨e, he⟩ | ⟨e, he⟩
  · have he0 : e ≠ 0 := by omega
    have hz : e &&& (e - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.zero_testBit]
      have := hb i
      rwa [show d / 2 = e by omega, show (d - 1) / 2 = e - 1 by omega] at this
    obtain ⟨p, hp⟩ := ih e (by omega) he0 hz
    exact ⟨p + 1, by rw [pow_succ]; omega⟩
  · have hz : e = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      have := hb i
      rwa [show d / 2 = e by omega, show (d - 1) / 2 = e by omega, Bool.and_self] at this
    exact ⟨0, by omega⟩

lemma one1_iff (d : ℕ) : one1 d = true ↔ #(mset d) = 1 := by
  unfold one1
  rw [Bool.and_eq_true, Bool.not_eq_true', beq_false', Nat.beq_eq]
  constructor
  · rintro ⟨h0, h⟩
    obtain ⟨p, rfl⟩ := pow2_of d h0 h
    rw [mset_pow, card_singleton]
  · intro h
    obtain ⟨p, hp⟩ := card_eq_one.1 h
    have hd : d = 2 ^ p := mset_inj (by rw [hp, mset_pow])
    subst hd
    refine ⟨(pow_pos (by norm_num) p).ne', ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one, Nat.zero_testBit,
      Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega

lemma dif1_iff (a b : ℕ) : dif1 a b = true ↔ #(mset a \ mset b) = 1 := by
  unfold dif1; rw [one1_iff, mset_sdiff]

lemma subM_iff (a b : ℕ) : subM a b = true ↔ mset a ⊆ mset b := by
  unfold subM
  rw [Nat.beq_eq]
  constructor
  · intro h; rw [← h, mset_land]; exact inter_subset_right
  · intro h; apply mset_inj; rw [mset_land]; exact inter_eq_left.2 h

lemma mem_bitsTo {m F v : ℕ} : v ∈ bitsTo m F ↔ v < m ∧ F.testBit v = true := by
  simp [bitsTo]

lemma testBit_orAll {Y : List ℕ} {F v : ℕ} (hF : F ∈ Y) (hv : F.testBit v = true) :
    (orAll Y).testBit v = true := by
  induction Y with
  | nil => simp at hF
  | cons a l ih =>
    rw [orAll, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.1 hF with rfl | h
    · exact Or.inl hv
    · exact Or.inr (ih h)

lemma lt_bitLen : ∀ (n a v : ℕ), a < 2 ^ n → a.testBit v = true → v < bitLen n a
  | 0, a, v, ha, hv => by
    have : a = 0 := by simpa using ha
    subst this; simp at hv
  | n + 1, a, v, ha, hv => by
    have ha0 : a ≠ 0 := by rintro rfl; simp at hv
    rw [bitLen, show Nat.beq a 0 = false from beq_false'.2 ha0]
    simp only [Bool.false_eq_true, if_false]
    rcases v with _ | v
    · omega
    · rw [Nat.testBit_add_one] at hv
      have := lt_bitLen n (a / 2) v (by rw [pow_succ] at ha; omega) hv
      omega

lemma lt_freshM {Y : List ℕ} (hY : orAll Y < 2 ^ 32) {F : ℕ} (hF : F ∈ Y) {v : ℕ}
    (hv : v ∈ mset F) : v < freshM Y :=
  lt_bitLen 32 _ _ hY (testBit_orAll hF (mem_mset.1 hv))

lemma bitsTo_toFinset {m F : ℕ} (h : ∀ v ∈ mset F, v < m) : (bitsTo m F).toFinset = mset F := by
  ext v
  rw [List.mem_toFinset, mem_bitsTo, mem_mset]
  constructor
  · exact fun h' => h'.2
  · exact fun h' => ⟨h v (mem_mset.2 h'), h'⟩

lemma bitsTo_nodup (m F : ℕ) : (bitsTo m F).Nodup := (List.nodup_range).filter _

lemma memN_iff {x : ℕ} {l : List ℕ} : memN x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memN]
  | cons y l ih => simp [memN, ih, Nat.beq_eq]

lemma beqN_iff {a b : List ℕ} : beqN a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [beqN]
  | cons x a ih => cases b <;> simp [beqN, ih, Nat.beq_eq]

lemma BM.lookup_mem' : ∀ {T : BM} {i : ℕ} {Z : List ℕ}, T.lookup i = some Z → Z ∈ T.toL
  | .em, _, _, h => by simp [BM.lookup] at h
  | .lf z, _, _, h => by simp [BM.lookup] at h; simp [BM.toL, h]
  | .nd l r, i, Z, h => by
    unfold BM.lookup at h
    split at h
    · exact List.mem_append_left _ (BM.lookup_mem' h)
    · exact List.mem_append_right _ (BM.lookup_mem' h)

/-! ### Families of masks -/

def famB (Z : List ℕ) : Finset (Finset ℕ) := (Z.map mset).toFinset

lemma nodup_of_card {l : List (Finset ℕ)} (h : l.toFinset.card = l.length) : l.Nodup := by
  rw [List.card_toFinset] at h
  have := (List.dedup_sublist l).eq_of_length h
  rw [← this]; exact List.nodup_dedup l

lemma adjNM_eq {Z : List ℕ} (hnd : (Z.map mset).Nodup) (h : ℕ) :
    adjNM h Z = adjS (mset h) (famB Z) := by
  unfold adjNM adjS famB
  set q : Finset ℕ → Bool := fun S => decide (#(mset h \ S) = 1) with hq
  have e1 : Z.filter (dif1 h) = Z.filter (q ∘ mset) :=
    List.filter_congr fun F _ => by
      rw [Bool.eq_iff_iff]; simp [q, dif1_iff]
  rw [e1, ← List.length_map (f := mset), ← List.filter_map,
    ← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext S
  simp [q, List.mem_filter, List.mem_toFinset]

lemma e2M_eq {Z : List ℕ} (hnd : (Z.map mset).Nodup) : e2M Z = E2s (famB Z) := by
  unfold e2M E2s
  rw [show famB Z = (Z.map mset).toFinset from rfl, List.sum_toFinset _ hnd, List.map_map]
  congr 1
  exact List.map_congr_left fun F _ => adjNM_eq hnd F

lemma filter_len_le_add {α : Type*} (p q r : α → Bool) :
    ∀ l : List α, (∀ a ∈ l, p a = true → q a = true ∨ r a = true) →
      (l.filter p).length ≤ (l.filter q).length + (l.filter r).length
  | [], _ => by simp
  | a :: l, h => by
    have ih := filter_len_le_add p q r l fun b hb => h b (List.mem_cons_of_mem _ hb)
    have hpqr := h a List.mem_cons_self
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> cases hr : r a <;> simp [hp, hq, hr] at hpqr ⊢ <;> omega

/-! ### The vertex map of a witness -/

lemma injAcc_sound (P : ℕ) : ∀ (l : List ℕ) (acc : ℕ), injAcc P l acc = true →
    (∀ v ∈ l, acc.testBit (sig P v) = false) ∧
      ∀ u ∈ l, ∀ v ∈ l, sig P u = sig P v → u = v ∨ ¬ l.Nodup
  | [], _, _ => by simp
  | a :: l, acc, h => by
    simp only [injAcc, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := injAcc_sound P l _ h.2
    refine ⟨fun v hv => ?_, fun u hu v hv huv => ?_⟩
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact h.1
      · have := h1 v hv
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1
    · by_cases hnd : (a :: l).Nodup
      · left
        rw [List.nodup_cons] at hnd
        rcases List.mem_cons.1 hu with rfl | hu' <;> rcases List.mem_cons.1 hv with rfl | hv'
        · rfl
        · have := h1 v hv'
          simp [Nat.testBit_or, Nat.testBit_two_pow, huv] at this
        · have := h1 u hu'
          simp [Nat.testBit_or, Nat.testBit_two_pow, huv] at this
        · rcases h2 u hu' v hv' huv with h | h
          · exact h
          · exact absurd hnd.2 h
      · exact Or.inr hnd

lemma injOK_sound {P m : ℕ} (h : injOK P m = true) {u v : ℕ} (hu : u < m) (hv : v < m)
    (huv : sig P u = sig P v) : u = v := by
  rcases (injAcc_sound P _ 0 h).2 u (List.mem_range.2 hu) v (List.mem_range.2 hv) huv with h | h
  · exact h
  · exact absurd List.nodup_range h

lemma sig_lt (P v : ℕ) : sig P v < 32 := Nat.mod_lt _ (by norm_num)

/-- the embedding of a witness -/
def rhoE (P m : ℕ) (h : injOK P m = true) : ℕ ↪ ℕ :=
  ⟨fun v => if v < m then sig P v else v + 32, by
    intro u v huv
    simp only at huv
    split_ifs at huv with hu hv hv
    · exact injOK_sound h hu hv huv
    · have := sig_lt P u; omega
    · have := sig_lt P v; omega
    · omega⟩

lemma mset_foldr (P : ℕ) : ∀ l : List ℕ,
    mset (l.foldr (fun v acc => acc ||| 2 ^ sig P v) 0) = (l.map (sig P)).toFinset
  | [] => by simp [mset_zero]
  | a :: l => by
    rw [List.foldr_cons, mset_lor, mset_foldr P l, mset_pow, List.map_cons, List.toFinset_cons]
    rw [union_comm]; rfl

lemma mset_imgM {P m : ℕ} (h : injOK P m = true) {F : ℕ} (hF : ∀ v ∈ mset F, v < m) :
    mset (imgM P m F) = (mset F).map (rhoE P m h) := by
  unfold imgM
  rw [mset_foldr, List.toFinset_map, bitsTo_toFinset hF, map_eq_image]
  refine image_congr fun v hv => ?_
  have := hF v hv
  exact (if_pos this).symm

/-! ### Completeness -/

lemma exists_perm_range' (s : Finset ℕ) : ∃ σ : ℕ ↪ ℕ, s.map σ = range #s := by
  obtain ⟨σ, hσ⟩ := exists_perm_range s
  exact ⟨σ.toEmbedding, hσ⟩

lemma mset_range (k : ℕ) : mset (2 ^ k - 1) = range k := by
  ext v; simp [mem_mset, Nat.testBit_two_pow_sub_one]

theorem completeM (k fmax : ℕ) (T : ℕ → BM) (thr2 : ℕ → ℕ)
    (h1 : (T 1).toL = [[2 ^ k - 1]])
    (hval : ∀ f, 1 ≤ f → f ≤ fmax → validM f (T f) = true)
    (hlev : ∀ f, 2 ≤ f → f ≤ fmax → LevelOKM (thr2 f) (T (f - 1)) (T f))
    (hthr : ∀ f, 2 ≤ f → f ≤ fmax → thr2 (f - 1) = 0 ∨ thr2 (f - 1) + 2 * (f - 1) ≤ thr2 f) :
    ∀ X : Finset (Finset ℕ), RC k X → #X ≤ fmax → thr2 #X ≤ E2s X →
      ∃ σ : ℕ ↪ ℕ, ∃ Z ∈ (T #X).toL, famImg σ X = famB Z := by
  intro X hX
  induction hX with
  | single F hF =>
    intro _ _
    obtain ⟨σ, hσ⟩ := exists_perm_range' F
    refine ⟨σ, [2 ^ k - 1], ?_, ?_⟩
    · rw [card_singleton, h1]; exact List.mem_singleton_self _
    · unfold famImg famB
      rw [image_singleton, hσ, hF]
      simp [mset_range]
  | step Y F hY hFY hFk hadj ih =>
    intro hfmax hthrX
    have hYk := hY.card_mem
    set f := #Y + 1 with hf
    have hcard : #(insert F Y) = f := card_insert_of_notMem hFY
    rw [hcard] at hfmax hthrX ⊢
    have hY1 : 1 ≤ #Y := card_pos.2 hY.nonempty
    have hE := E2s_insert hFY hFk hYk
    have hadjle := adjS_le F Y
    have hthrY : thr2 #Y ≤ E2s Y := by
      rcases hthr f (by omega) hfmax with h0 | h0
      · rw [show f - 1 = #Y by omega] at h0; rw [h0]; exact Nat.zero_le _
      · rw [show f - 1 = #Y by omega] at h0; omega
    obtain ⟨σ, Z', hZ', hσZ⟩ := ih (by omega) hthrY
    have hvalZ' := List.all_eq_true.1 (hval #Y hY1 (by omega)) Z' hZ'
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hvalZ'
    obtain ⟨hlenZ', horZ'⟩ := hvalZ'
    have hnd : (Z'.map mset).Nodup := by
      apply nodup_of_card
      rw [List.length_map, hlenZ']
      have := famImg_card σ Y
      rw [hσZ] at this
      exact this
    -- an adjacent facet and the ridge
    obtain ⟨F', hF'Y, hFF'⟩ := hadj
    have hF'k := hYk F' hF'Y
    have hσF' : F'.map σ ∈ famB Z' := by rw [← hσZ]; exact mem_image_of_mem _ hF'Y
    obtain ⟨L, hLZ, hLF'⟩ : ∃ L ∈ Z', mset L = F'.map σ := by
      unfold famB at hσF'
      rw [List.mem_toFinset] at hσF'
      obtain ⟨L, hL, h⟩ := List.mem_map.1 hσF'
      exact ⟨L, hL, h⟩
    set S := F.map σ with hS
    set S' := F'.map σ with hS'
    have hSk : #S = k := by rw [hS, card_map, hFk]
    have hS'k : #S' = k := by rw [hS', card_map, hF'k]
    have hd1 : #(S \ S') = 1 := by rw [hS, hS', map_sdiff_map, card_map, hFF']
    have hd2 : #(S' \ S) = 1 := by rw [← card_sdiff_comm (hSk.trans hS'k.symm)]; exact hd1
    obtain ⟨x, hx⟩ := card_eq_one.1 hd2
    obtain ⟨w, hw⟩ := card_eq_one.1 hd1
    have hxS' : x ∈ S' := (mem_sdiff.1 (hx ▸ mem_singleton_self x)).1
    have hwS : w ∈ S := (mem_sdiff.1 (hw ▸ mem_singleton_self w)).1
    have hwS' : w ∉ S' := (mem_sdiff.1 (hw ▸ mem_singleton_self w)).2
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
        have : 1 ≤ k := by have := card_pos.2 ⟨w, hwS⟩; omega
        omega
    set m := freshM Z' with hm
    have hvert : ∀ E ∈ famB Z', ∀ v ∈ E, v < m := by
      intro E hE v hv
      unfold famB at hE
      rw [List.mem_toFinset] at hE
      obtain ⟨L', hL', rfl⟩ := List.mem_map.1 hE
      exact lt_freshM horZ' hL' hv
    have hGm : ∀ v ∈ S'.erase x, v < m := fun v hv => hvert S' hσF' v (mem_erase.1 hv).2
    -- move the new vertex to at most `m`
    obtain ⟨σ', w', hσ'Z, hσ'F, hw'm, hw'G⟩ : ∃ (σ' : ℕ ↪ ℕ) (w' : ℕ),
        famImg σ' Y = famB Z' ∧ F.map σ' = insert w' (S'.erase x) ∧
        w' ≤ m ∧ w' ∉ S'.erase x := by
      by_cases hwm : w ≤ m
      · exact ⟨σ, w, hσZ, hSeq, hwm, fun h => hwS' (mem_erase.1 h).2⟩
      · refine ⟨σ.trans (Equiv.swap w m).toEmbedding, m, ?_, ?_, le_refl m, fun h => ?_⟩
        · have hfix : ∀ E ∈ famB Z', E.map (Equiv.swap w m).toEmbedding = E := by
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
          rw [← famImg_trans, hσZ]
          unfold famImg
          ext E
          simp only [mem_image]
          constructor
          · rintro ⟨E', hE', rfl⟩; rw [hfix E' hE']; exact hE'
          · intro hE; exact ⟨E, hE, hfix E hE⟩
        · rw [← Finset.map_map, ← hS, hSeq, map_insert]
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
    -- the ridge and the new facet as masks
    have hxL : L.testBit x = true := mem_mset.1 (by rw [hLF']; exact hxS')
    set G := L ^^^ 2 ^ x with hG
    have hGset : mset G = S'.erase x := by rw [hG, mset_erase hxL, hLF']
    set H := G ||| 2 ^ w' with hH
    have hHset : mset H = F.map σ' := by rw [hH, mset_insert, hGset, hσ'F]
    have hw'G' : G.testBit w' = false := by
      rw [← Bool.not_eq_true, ← mem_mset, hGset]; exact hw'G
    have hHnot : H ∉ Z' := by
      intro hHZ
      have : F.map σ' ∈ famImg σ' Y := by
        rw [hσ'Z, ← hHset]; unfold famB
        exact List.mem_toFinset.2 (List.mem_map_of_mem hHZ)
      unfold famImg at this
      obtain ⟨E, hE, hEF⟩ := mem_image.1 this
      exact hFY (Finset.map_injective _ hEF ▸ hE)
    -- the threshold
    have hthrH : thr2 f ≤ e2M Z' + 2 * adjNM H Z' := by
      rw [e2M_eq hnd, adjNM_eq hnd, hHset, ← hσ'Z, E2s_famImg, adjS_famImg]
      omega
    -- the adjacency count is bounded by the ridge-local count
    have hadjH : adjNM H Z' ≤ (Z'.filter (subM G)).length +
        ((Z'.filter (dif1 G)).filter (fun F => F.testBit w')).length := by
      unfold adjNM
      rw [List.filter_filter]
      refine filter_len_le_add _ _ _ Z' fun F'' _ hF'' => ?_
      rw [dif1_iff] at hF''
      by_cases hsub : mset G ⊆ mset F''
      · left; exact (subM_iff _ _).2 hsub
      · right
        have hne : (mset G \ mset F'').Nonempty := by
          rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]; exact hsub
        have hsub2 : mset G \ mset F'' ⊆ mset H \ mset F'' :=
          sdiff_subset_sdiff (by rw [hH, mset_insert]; exact subset_insert _ _) subset_rfl
        have heq : mset G \ mset F'' = mset H \ mset F'' :=
          eq_of_subset_of_card_le hsub2 (by rw [hF'']; exact card_pos.2 hne)
        have hw'H : w' ∈ mset H := by rw [hH, mset_insert]; exact mem_insert_self _ _
        have hw'nG : w' ∉ mset G := by rw [mem_mset, hw'G']; simp
        have hd : dif1 G F'' = true := (dif1_iff _ _).2 (by rw [heq]; exact hF'')
        have ht' : F''.testBit w' = true := by
          by_contra hw''
          have : w' ∈ mset H \ mset F'' := mem_sdiff.2 ⟨hw'H, by rw [mem_mset]; simpa using hw''⟩
          rw [← heq] at this
          exact hw'nG (mem_sdiff.1 this).1
        simp only [Bool.and_eq_true]
        exact ⟨by assumption, by assumption⟩
    have hlenD : ((Z'.filter (dif1 G)).filter (fun F => F.testBit w')).length ≤
        (Z'.filter (dif1 G)).length := List.length_filter_le _ _
    have hHc : H ∈ cands (thr2 f) Z' := by
      unfold cands
      refine List.mem_flatMap.2 ⟨L, hLZ, List.mem_flatMap.2 ⟨x, ?_, ?_⟩⟩
      · exact mem_bitsTo.2 ⟨hvert S' hσF' x hxS', hxL⟩
      · unfold ridgeC
        rw [← hG, ← hm]
        rw [if_neg (by simp only [Nat.blt_eq, not_lt]; omega)]
        refine List.mem_filterMap.2 ⟨w', List.mem_range.2 (by omega), ?_⟩
        have hmem : memN H (Z'.filter (subM G)) = false := by
          rw [Bool.eq_false_iff]
          intro hm'
          exact hHnot (List.mem_filter.1 (memN_iff.1 hm')).1
        rw [hw'G', ← hH]
        simp only [Bool.false_eq_true, if_false, hmem]
        rw [if_pos (by rw [Nat.ble_eq]; omega)]
    obtain ⟨n, hn⟩ := hlev f (by omega) hfmax Z' (by rw [show f - 1 = #Y by omega]; exact hZ') H hHc
    unfold validWM at hn
    split at hn
    · rename_i Z hlook
      rw [Bool.and_eq_true] at hn
      obtain ⟨hinj, hbeq⟩ := hn
      set ρ := rhoE (n / 2 ^ 20) (freshM Z' + 1) hinj
      have hall : ∀ E ∈ H :: Z', ∀ v ∈ mset E, v < freshM Z' + 1 := by
        intro E hE v hv
        rcases List.mem_cons.1 hE with rfl | hE
        · rw [hHset, hσ'F] at hv
          rcases mem_insert.1 hv with rfl | hv
          · omega
          · have := hGm v hv; omega
        · have := lt_freshM horZ' hE hv; omega
      refine ⟨σ'.trans ρ, Z, BM.lookup_mem' hlook, ?_⟩
      have hZeq := beqN_iff.1 hbeq
      have h3 : ∀ E ∈ H :: Z', (mset ∘ imgM (n / 2 ^ 20) (freshM Z' + 1)) E =
          (Finset.map ρ ∘ mset) E := fun E hE => mset_imgM hinj (hall E hE)
      have h2 : famB Z = famImg ρ (famB (H :: Z')) := by
        rw [← hZeq]
        unfold famB famImg
        rw [List.toFinset_eq_of_perm _ _ ((List.perm_insertionSort _ _).map _), List.map_map,
          List.map_congr_left h3, ← List.map_map, List.toFinset_map]
      have h4 : famB (H :: Z') = insert (mset H) (famB Z') := by
        unfold famB; rw [List.map_cons, List.toFinset_cons]
      rw [h2, h4, hHset, ← hσ'Z, ← famImg_insert, famImg_trans]
    · exact absurd hn Bool.false_ne_true

/-! ### The case theorem for mask data -/

lemma bitLen_le : ∀ n a : ℕ, bitLen n a ≤ n
  | 0, _ => le_refl _
  | n + 1, a => by
    simp only [bitLen]
    split_ifs
    · omega
    · have := bitLen_le n (a / 2); omega

lemma famS_bitsTo {Z : List ℕ} (hZ : orAll Z < 2 ^ 32) : famS (Z.map (bitsTo 32)) = famB Z := by
  unfold famS famB
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun F hF => ?_
  simp only [Function.comp]
  exact bitsTo_toFinset fun v hv => (lt_freshM hZ hF hv).trans_le (bitLen_le 32 _)

section MainM

variable {V : Type*} [Fintype V] [LinearOrder V]

theorem case_boundM (k t fmax : ℕ) (T : ℕ → BM) (thr2 : ℕ → ℕ)
    (h1 : (T 1).toL = [[2 ^ k - 1]])
    (hval : ∀ f, 1 ≤ f → f ≤ fmax → validM f (T f) = true)
    (hlev : ∀ f, 2 ≤ f → f ≤ fmax → LevelOKM (thr2 f) (T (f - 1)) (T f))
    (hthr : ∀ f, 2 ≤ f → f ≤ fmax → thr2 (f - 1) = 0 ∨ thr2 (f - 1) + 2 * (f - 1) ≤ thr2 f)
    (f emin2 : ℕ) (hf1 : 1 ≤ f) (hf : f ≤ fmax) (hthrf : thr2 f ≤ emin2) (bound : ℕ → ℤ)
    (hcerts : CertsOKM k t emin2 bound (T f))
    (X : Finset (Finset V)) (hX : RC k X) (hcard : #X = f) (hE : emin2 ≤ E2s X)
    (ht : t ≤ Fintype.card (Finset V)) :
    ∑ i : Fin t, (laplacian_isHermitian X).eigenvalues₀ (Fin.castLE ht i) ≤ bound f := by
  set ψ : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  have hX' := hX.famImg ψ
  have hc' : #(famImg ψ X) = f := by rw [famImg_card, hcard]
  obtain ⟨σ, Z, hZ, hσZ⟩ := completeM k fmax T thr2 h1 hval hlev hthr _ hX' (by omega)
    (by rw [hc', E2s_famImg]; omega)
  rw [hc'] at hZ
  rw [famImg_trans] at hσZ
  have hvalZ := List.all_eq_true.1 (hval f hf1 hf) Z hZ
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hvalZ
  obtain ⟨hlen, hor⟩ := hvalZ
  have hnd : (Z.map mset).Nodup := by
    apply nodup_of_card
    rw [List.length_map, hlen]
    have := famImg_card (ψ.trans σ) X
    rw [hσZ, hcard] at this
    exact this
  have he2 : emin2 ≤ e2M Z := by rw [e2M_eq hnd, ← hσZ, E2s_famImg]; exact hE
  obtain ⟨hvalid, c, hc⟩ := hcerts Z hZ he2
  rw [hlen] at hc
  have hφ : famImg (ψ.trans σ) X = famS (Z.map (bitsTo 32)) := by rw [famS_bitsTo hor, hσZ]
  exact spectral_bound X k hX.card_mem _ _ hvalid hφ t ht (bound f) c hc

end MainM

end Simplicial.Cert
