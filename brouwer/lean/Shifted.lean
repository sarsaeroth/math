import Mathlib

/-!
# Shifted families: the combinatorial part of Theorem B(a)

Formalization of `brower/directions/05_conjecture_B_shifted.md` §1, Steps 2–4
(paper: `paper_simplicial/simplicial_brouwer.tex`, proof of Theorem `thm:B`(a)).

`V` is a finite linearly ordered vertex set. A family `F` of finite subsets of `V` is
*shifted* (`IsShifted`) if `S ∈ F`, `x ∈ S`, `y < x`, `y ∉ S` imply `S - x + y ∈ F`.
`vdeg F v` is the number of members of `F` containing `v`.

* `GaleLE T S` is the componentwise (Gale) order, in the counting form
  `#T = #S` and `#{s ∈ S | s ≤ z} ≤ #{s ∈ T | s ≤ z}` for all `z`.
  `IsShifted.mem_of_galeLE`: a shifted family is an order ideal of the Gale order.
* `IsMaxShift F S`: no up-shift `S - x + y` (`x < y`) of `S` lies in `F`;
  `exists_maxShift_above`: every member lies Gale-below such a member.
* `prune` (Step 2): removing a maximal member that contains a high vertex
  (`vdeg > t`) does not decrease `Φ = ∑_v min(d_v, t) - (k-1) f`.
* `no_high` (Step 3): if no maximal member contains a high vertex, no vertex is high.
* `card_split_shadow` (Step 4): splitting at the least vertex `m`,
  `#F = d_m + #D` with `#(∂D) ≤ d_m`, where `D` is the subfamily avoiding `m`.
* `shifted_capSum_le` (Steps 2–4 combined): for a shifted family of `k`-sets and every `t`,
  `∑_v min(d_v, t) ≤ (k-1) #F + t + #D` for some `D ⊆ F` with `#(∂D) ≤ t`.
* `shifted_card_le` (the combinatorial half of Lemma `lem:shiftrank`):
  `#F ≤ d_m + #D` with `#(∂D) ≤ d_m`, `m` the least vertex.
-/

open Finset

namespace Simplicial

variable {V : Type*} [LinearOrder V]

/-- `F` is shifted: `S ∈ F`, `x ∈ S`, `y < x`, `y ∉ S` imply `insert y (S.erase x) ∈ F`. -/
def IsShifted (F : Finset (Finset V)) : Prop :=
  ∀ S ∈ F, ∀ x ∈ S, ∀ y, y < x → y ∉ S → insert y (S.erase x) ∈ F

/-- The vertex degree `d_v = #{S ∈ F | v ∈ S}`. -/
def vdeg (F : Finset (Finset V)) (v : V) : ℕ := #(F.filter (v ∈ ·))

/-- `cnt S z = #{s ∈ S | s ≤ z}`. -/
def cnt (S : Finset V) (z : V) : ℕ := #(S.filter (· ≤ z))

/-- The Gale (componentwise) order on sets of equal size, in counting form: `T ≤ S`. -/
def GaleLE (T S : Finset V) : Prop := #T = #S ∧ ∀ z, cnt S z ≤ cnt T z

lemma GaleLE.refl (S : Finset V) : GaleLE S S := ⟨rfl, fun _ => le_rfl⟩

lemma GaleLE.trans {R S T : Finset V} (h1 : GaleLE R S) (h2 : GaleLE S T) : GaleLE R T :=
  ⟨h1.1.trans h2.1, fun z => (h2.2 z).trans (h1.2 z)⟩

/-- Swapping `x ∈ S` for `y ∉ S`, both `≤ z`, does not change the count up to `z`. -/
lemma cnt_swap {S : Finset V} {x y z : V} (hx : x ∈ S) (hy : y ∉ S) (hxz : x ≤ z)
    (hyz : y ≤ z) : cnt (insert y (S.erase x)) z = cnt S z := by
  have hy' : y ∉ (S.filter (· ≤ z)).erase x := fun h => hy (mem_filter.1 (mem_of_mem_erase h)).1
  have hxm : x ∈ S.filter (· ≤ z) := mem_filter.2 ⟨hx, hxz⟩
  unfold cnt
  rw [filter_insert, if_pos hyz, filter_erase, card_insert_of_notMem hy', card_erase_of_mem hxm]
  have := card_pos.2 ⟨x, hxm⟩
  omega

lemma card_insert_erase_eq {S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∉ S) :
    #(insert y (S.erase x)) = #S := by
  have hy' : y ∉ S.erase x := fun h => hy (mem_of_mem_erase h)
  rw [card_insert_of_notMem hy', card_erase_of_mem hx]
  have := card_pos.2 ⟨x, hx⟩
  omega

/-- An up-shift moves a set up in the Gale order. -/
lemma galeLE_upshift {S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∉ S) (hxy : x < y) :
    GaleLE S (insert y (S.erase x)) := by
  refine ⟨(card_insert_erase_eq hx hy).symm, fun z => ?_⟩
  by_cases hyz : y ≤ z
  · rw [cnt_swap hx hy (hxy.le.trans hyz) hyz]
  · unfold cnt
    apply card_le_card
    intro w hw
    rw [mem_filter, mem_insert, mem_erase] at hw
    rcases hw with ⟨hw | ⟨_, hwS⟩, hwz⟩
    · exact absurd (hw ▸ hwz) hyz
    · exact mem_filter.2 ⟨hwS, hwz⟩

/-- **Shifted families are Gale order ideals.** -/
theorem IsShifted.mem_of_galeLE {F : Finset (Finset V)} (hF : IsShifted F) :
    ∀ (n : ℕ) (S T : Finset V), #(S \ T) = n → S ∈ F → GaleLE T S → T ∈ F := by
  intro n
  induction n with
  | zero =>
    intro S T hn hS hTS
    have hsub : S ⊆ T := by rwa [card_eq_zero, sdiff_eq_empty_iff_subset] at hn
    have : S = T := eq_of_subset_of_card_le hsub hTS.1.le
    rwa [← this]
  | succ n ih =>
    intro S T hn hS hTS
    have hne : (S \ T).Nonempty := by rw [← card_pos, hn]; omega
    obtain ⟨x, hxST, hxmin'⟩ : ∃ x ∈ S \ T, ∀ w ∈ S \ T, x ≤ w :=
      ⟨_, min'_mem _ hne, fun w hw => min'_le _ _ hw⟩
    have hxS : x ∈ S := (mem_sdiff.1 hxST).1
    have hxT : x ∉ T := (mem_sdiff.1 hxST).2
    have hxmin : ∀ w ∈ S, w < x → w ∈ T := fun w hw hwx => by
      by_contra hwT
      exact absurd (hxmin' w (mem_sdiff.2 ⟨hw, hwT⟩)) (not_le.2 hwx)
    have hne' : (T \ S).Nonempty := by
      rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
      intro hTS'
      have : T = S := eq_of_subset_of_card_le hTS' hTS.1.symm.le
      exact hxT (this ▸ hxS)
    obtain ⟨y, hyTS, hymin'⟩ : ∃ y ∈ T \ S, ∀ w ∈ T \ S, y ≤ w :=
      ⟨_, min'_mem _ hne', fun w hw => min'_le _ _ hw⟩
    have hyT : y ∈ T := (mem_sdiff.1 hyTS).1
    have hyS : y ∉ S := (mem_sdiff.1 hyTS).2
    have hymin : ∀ w ∈ T, w < y → w ∈ S := fun w hw hwy => by
      by_contra hwS
      exact absurd (hymin' w (mem_sdiff.2 ⟨hw, hwS⟩)) (not_le.2 hwy)
    have hyx : y < x := by
      rcases lt_or_gt_of_ne (show y ≠ x from fun h => hyS (h ▸ hxS)) with h | h
      · exact h
      · exfalso
        have hsub : T.filter (· ≤ x) ⊆ (S.filter (· ≤ x)).erase x := by
          intro w hw
          rw [mem_filter] at hw
          have hwx : w ≠ x := fun h' => hxT (h' ▸ hw.1)
          have hwS : w ∈ S := hymin w hw.1 (lt_of_le_of_lt hw.2 h)
          exact mem_erase.2 ⟨hwx, mem_filter.2 ⟨hwS, hw.2⟩⟩
        have hxm : x ∈ S.filter (· ≤ x) := mem_filter.2 ⟨hxS, le_rfl⟩
        have h1 := card_le_card hsub
        rw [card_erase_of_mem hxm] at h1
        have h2 := hTS.2 x
        unfold cnt at h2
        have h3 : 0 < #(S.filter (· ≤ x)) := card_pos.2 ⟨x, hxm⟩
        omega
    have hS' : insert y (S.erase x) ∈ F := hF S hS x hxS y hyx hyS
    refine ih _ T ?_ hS' ⟨?_, fun z => ?_⟩
    · have : insert y (S.erase x) \ T = (S \ T).erase x := by
        ext w
        simp only [mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨hw | ⟨hwx, hwS⟩, hwT⟩
          · exact absurd (hw ▸ hyT) hwT
          · exact ⟨hwx, hwS, hwT⟩
        · rintro ⟨hwx, hwS, hwT⟩
          exact ⟨Or.inr ⟨hwx, hwS⟩, hwT⟩
      rw [this, card_erase_of_mem hxST, hn, Nat.add_sub_cancel]
    · rw [card_insert_erase_eq hxS hyS, hTS.1]
    · by_cases hxz : x ≤ z
      · rw [cnt_swap hxS hyS hxz (hyx.le.trans hxz)]
        exact hTS.2 z
      · push_neg at hxz
        by_cases hyz : y ≤ z
        · unfold cnt
          apply card_le_card
          intro w hw
          rw [mem_filter, mem_insert, mem_erase] at hw
          rcases hw with ⟨hw | ⟨_, hwS⟩, hwz⟩
          · exact mem_filter.2 ⟨hw ▸ hyT, hwz⟩
          · exact mem_filter.2 ⟨hxmin w hwS (lt_of_le_of_lt hwz hxz), hwz⟩
        · push_neg at hyz
          refine le_trans ?_ (hTS.2 z)
          unfold cnt
          apply card_le_card
          intro w hw
          rw [mem_filter, mem_insert, mem_erase] at hw
          rcases hw with ⟨hw | ⟨_, hwS⟩, hwz⟩
          · exact absurd (hw ▸ hwz) (not_le.2 hyz)
          · exact mem_filter.2 ⟨hwS, hwz⟩

/-- `S` is maximal in `F` for elementary up-shifts. -/
def IsMaxShift (F : Finset (Finset V)) (S : Finset V) : Prop :=
  S ∈ F ∧ ∀ x ∈ S, ∀ y, x < y → y ∉ S → insert y (S.erase x) ∉ F

/-- Removing a maximal member keeps a family shifted. -/
lemma IsShifted.erase_max {F : Finset (Finset V)} (hF : IsShifted F) {S : Finset V}
    (hS : IsMaxShift F S) : IsShifted (F.erase S) := by
  intro T hT x hx y hyx hy
  rw [mem_erase] at hT ⊢
  refine ⟨fun heq => ?_, hF T hT.2 x hx y hyx hy⟩
  have hyS : y ∈ S := heq ▸ mem_insert_self y _
  have hxS : x ∉ S := by
    rw [← heq, mem_insert, mem_erase]
    rintro (h | ⟨h, _⟩)
    · exact absurd h (ne_of_gt hyx)
    · exact h rfl
  have hT' : insert x (S.erase y) = T := by
    rw [← heq, erase_insert (fun h => hy (mem_of_mem_erase h)), insert_erase hx]
  exact hS.2 y hyS x hyx hxS (hT' ▸ hT.2)

/-- Degree transfer: if every `T ∋ a` with `b ∉ T` has `T - a + b ∈ F`, then `d_a ≤ d_b`. -/
lemma vdeg_le_of_transfer {F : Finset (Finset V)} {a b : V}
    (h : ∀ T ∈ F, a ∈ T → b ∉ T → insert b (T.erase a) ∈ F) : vdeg F a ≤ vdeg F b := by
  by_cases hab : a = b
  · rw [hab]
  unfold vdeg
  have ha := card_filter_add_card_filter_not (s := F.filter (a ∈ ·)) (b ∈ ·)
  have hb := card_filter_add_card_filter_not (s := F.filter (b ∈ ·)) (a ∈ ·)
  have hboth : (F.filter (a ∈ ·)).filter (b ∈ ·) = (F.filter (b ∈ ·)).filter (a ∈ ·) := by
    simp only [filter_filter, and_comm]
  have hinj : #((F.filter (a ∈ ·)).filter fun T => ¬ b ∈ T) ≤
      #((F.filter (b ∈ ·)).filter fun T => ¬ a ∈ T) := by
    apply card_le_card_of_injOn (fun T => insert b (T.erase a))
    · intro T hT
      simp only [coe_filter, Set.mem_setOf_eq, mem_filter] at hT ⊢
      refine ⟨⟨h T hT.1.1 hT.1.2 hT.2, mem_insert_self _ _⟩, ?_⟩
      rw [mem_insert, mem_erase]
      rintro (h' | ⟨h', _⟩)
      · exact hab h'
      · exact h' rfl
    · intro T1 hT1 T2 hT2 heq
      simp only [coe_filter, Set.mem_setOf_eq, mem_filter] at hT1 hT2
      have e1 : (insert b (T1.erase a)).erase b = T1.erase a :=
        erase_insert (fun h' => hT1.2 (mem_of_mem_erase h'))
      have e2 : (insert b (T2.erase a)).erase b = T2.erase a :=
        erase_insert (fun h' => hT2.2 (mem_of_mem_erase h'))
      have : T1.erase a = T2.erase a := by
        rw [← e1, ← e2]
        exact congrArg (fun X => X.erase b) heq
      rw [← insert_erase hT1.1.2, ← insert_erase hT2.1.2, this]
  rw [hboth] at ha
  omega

/-- Degrees are non-increasing along the vertex order. -/
lemma IsShifted.vdeg_anti {F : Finset (Finset V)} (hF : IsShifted F) {a b : V} (hab : a < b) :
    vdeg F b ≤ vdeg F a :=
  vdeg_le_of_transfer fun T hT hb ha => hF T hT b hb a hab ha

section Finite

variable [Fintype V]

/-- A potential that strictly increases under up-shifts. -/
def wt (S : Finset V) : ℕ := ∑ x ∈ S, #(univ.filter (· < x))

lemma wt_upshift {S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∉ S) (hxy : x < y) :
    wt S < wt (insert y (S.erase x)) := by
  have hy' : y ∉ S.erase x := fun h => hy (mem_of_mem_erase h)
  unfold wt
  rw [sum_insert hy']
  have h := add_sum_erase S (fun w => #(univ.filter (· < w))) hx
  have hlt : #(univ.filter (· < x)) < #(univ.filter (· < y)) := by
    apply card_lt_card
    refine ⟨fun w hw => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hw ⊢
      exact hw.trans hxy
    · have := hsub (mem_filter.2 ⟨mem_univ x, hxy⟩)
      simp at this
  omega

/-- Every member of `F` lies Gale-below a maximal member. -/
lemma exists_maxShift_above {F : Finset (Finset V)} {S : Finset V} (hS : S ∈ F) :
    ∃ M, IsMaxShift F M ∧ GaleLE S M := by
  classical
  obtain ⟨M, hM, hmax⟩ := exists_max_image (F.filter (GaleLE S ·)) wt
    ⟨S, mem_filter.2 ⟨hS, GaleLE.refl S⟩⟩
  rw [mem_filter] at hM
  refine ⟨M, ⟨hM.1, fun x hx y hxy hy hmem => ?_⟩, hM.2⟩
  have := hmax _ (mem_filter.2 ⟨hmem, hM.2.trans (galeLE_upshift hx hy hxy)⟩)
  exact absurd (wt_upshift hx hy hxy) (not_lt.2 this)

/-- Removing a member `S` of `k` elements, one of them high, lowers `∑_v min(d_v, t)` by at
most `k - 1`. -/
lemma sum_min_erase {F : Finset (Finset V)} {S : Finset V} (hS : S ∈ F) {k t : ℕ}
    (hSk : #S = k) {v0 : V} (hv0 : v0 ∈ S) (hhigh : t < vdeg F v0) :
    ∑ v, min (vdeg F v) t ≤ ∑ v, min (vdeg (F.erase S) v) t + (k - 1) := by
  have hdeg : ∀ v, vdeg (F.erase S) v + (if v ∈ S then 1 else 0) = vdeg F v := by
    intro v
    unfold vdeg
    rw [filter_erase]
    split_ifs with hv
    · have hSm : S ∈ F.filter (v ∈ ·) := mem_filter.2 ⟨hS, hv⟩
      rw [card_erase_of_mem hSm]
      have := card_pos.2 ⟨S, hSm⟩
      omega
    · have hSm : S ∉ F.filter (v ∈ ·) := fun h => hv (mem_filter.1 h).2
      rw [erase_eq_of_notMem hSm, add_zero]
  have hpt : ∀ v, min (vdeg F v) t ≤
      min (vdeg (F.erase S) v) t + (if v ∈ S ∧ vdeg F v ≤ t then 1 else 0) := by
    intro v
    have h := hdeg v
    by_cases hv : v ∈ S
    · rw [if_pos hv] at h
      by_cases hle : vdeg F v ≤ t
      · rw [if_pos ⟨hv, hle⟩]; omega
      · rw [if_neg (fun h' => hle h'.2)]; omega
    · rw [if_neg hv] at h
      rw [if_neg (fun h' => hv h'.1)]
      omega
  have hcount : ∑ v, (if v ∈ S ∧ vdeg F v ≤ t then 1 else 0) ≤ k - 1 := by
    rw [← card_filter]
    have hsub : univ.filter (fun v => v ∈ S ∧ vdeg F v ≤ t) ⊆ S.erase v0 := by
      intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      refine mem_erase.2 ⟨fun h => ?_, hv.1⟩
      rw [h] at hv
      omega
    have := card_le_card hsub
    rwa [card_erase_of_mem hv0, hSk] at this
  calc ∑ v, min (vdeg F v) t
      ≤ ∑ v, (min (vdeg (F.erase S) v) t + (if v ∈ S ∧ vdeg F v ≤ t then 1 else 0)) :=
        sum_le_sum fun v _ => hpt v
    _ = ∑ v, min (vdeg (F.erase S) v) t + ∑ v, (if v ∈ S ∧ vdeg F v ≤ t then 1 else 0) :=
        sum_add_distrib
    _ ≤ _ := Nat.add_le_add_left hcount _

/-- **Step 2 (pruning).** There is a shifted `F' ⊆ F` in which no maximal member contains a
high vertex, and `Φ(F) ≤ Φ(F')` with `Φ = ∑_v min(d_v, t) - (k-1)·#`. -/
theorem prune (k t : ℕ) : ∀ (n : ℕ) (F : Finset (Finset V)), #F = n → IsShifted F →
    (∀ S ∈ F, #S = k) → ∃ F' ⊆ F, IsShifted F' ∧
      (∀ S, IsMaxShift F' S → ∀ v ∈ S, vdeg F' v ≤ t) ∧
      ∑ v, min (vdeg F v) t + (k - 1) * #F' ≤ ∑ v, min (vdeg F' v) t + (k - 1) * #F := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F hn hF hFk
  by_cases hex : ∃ S, IsMaxShift F S ∧ ∃ v ∈ S, t < vdeg F v
  · obtain ⟨S, hS, v0, hv0, hhigh⟩ := hex
    have hcard : #(F.erase S) + 1 = #F := card_erase_add_one hS.1
    obtain ⟨F', hF'sub, hF'sh, hF'max, hF'le⟩ := ih (#(F.erase S)) (by omega) (F.erase S) rfl
      (hF.erase_max hS) (fun T hT => hFk T (mem_of_mem_erase hT))
    refine ⟨F', hF'sub.trans (erase_subset _ _), hF'sh, hF'max, ?_⟩
    have h1 := sum_min_erase hS.1 (hFk S hS.1) hv0 hhigh
    have h2 : (k - 1) * #F = (k - 1) * #(F.erase S) + (k - 1) := by
      rw [← hcard, Nat.mul_add, Nat.mul_one]
    linarith
  · push_neg at hex
    exact ⟨F, subset_refl _, hF, fun S hS v hv => hex S hS v hv, le_refl _⟩

/-- **Step 3 (nothing is high).** If no maximal member of a shifted family of `k`-sets
(`k ≥ 1`) contains a vertex of degree `> t`, then every vertex has degree `≤ t`. -/
theorem no_high {F : Finset (Finset V)} (hF : IsShifted F) {k t : ℕ} (hk : 1 ≤ k)
    (hFk : ∀ S ∈ F, #S = k) (hmax : ∀ S, IsMaxShift F S → ∀ v ∈ S, vdeg F v ≤ t) (u : V) :
    vdeg F u ≤ t := by
  by_contra hu
  push_neg at hu
  obtain ⟨T0, hT0⟩ : (F.filter (u ∈ ·)).Nonempty := by
    rw [← card_pos]; unfold vdeg at hu; omega
  obtain ⟨M0, hM0, -⟩ := exists_maxShift_above (mem_filter.1 hT0).1
  obtain ⟨z0, hz0⟩ : M0.Nonempty := by rw [← card_pos, hFk M0 hM0.1]; omega
  obtain ⟨w, hw, hwmin⟩ : ∃ w ∈ univ.filter (fun v => vdeg F v ≤ t),
      ∀ v ∈ univ.filter (fun v => vdeg F v ≤ t), w ≤ v :=
    ⟨_, min'_mem _ ⟨z0, mem_filter.2 ⟨mem_univ _, hmax M0 hM0 z0 hz0⟩⟩,
      fun v hv => min'_le _ _ hv⟩
  simp only [mem_filter, mem_univ, true_and] at hw hwmin
  have huw : u < w := by
    rcases lt_trichotomy u w with h | h | h
    · exact h
    · rw [h] at hu; omega
    · have := hF.vdeg_anti h; omega
  have key : vdeg F u ≤ vdeg F w := by
    apply vdeg_le_of_transfer
    intro T hT huT hwT
    obtain ⟨M, hM, hTM⟩ := exists_maxShift_above hT
    have hMw : ∀ z ∈ M, w ≤ z := fun z hz => hwmin z (hmax M hM z hz)
    refine hF.mem_of_galeLE _ M _ rfl hM.1 ⟨?_, fun z => ?_⟩
    · rw [card_insert_erase_eq huT hwT, hTM.1]
    · by_cases hz : w ≤ z
      · rw [cnt_swap huT hwT (huw.le.trans hz) hz]
        exact hTM.2 z
      · have : cnt M z = 0 := by
          unfold cnt
          rw [card_eq_zero, filter_eq_empty_iff]
          intro y hy hyz
          exact hz ((hMw y hy).trans hyz)
        rw [this]
        exact Nat.zero_le _
  omega

/-- **Step 4 (split at the least vertex).** For a shifted family and the least vertex `m`,
`#F = d_m + #D` and `#(∂D) ≤ d_m`, where `D` is the subfamily avoiding `m`. -/
lemma card_split_shadow {F : Finset (Finset V)} (hF : IsShifted F) {m : V} (hm : ∀ v, m ≤ v) :
    #F = vdeg F m + #(F.filter (m ∉ ·)) ∧
      #(Finset.shadow (F.filter (m ∉ ·))) ≤ vdeg F m := by
  unfold vdeg
  refine ⟨(card_filter_add_card_filter_not (s := F) (m ∈ ·)).symm, ?_⟩
  calc #(Finset.shadow (F.filter (m ∉ ·))) ≤ #((F.filter (m ∈ ·)).image (·.erase m)) := by
        apply card_le_card
        intro G hG
        rw [mem_shadow_iff] at hG
        obtain ⟨S, hS, x, hx, rfl⟩ := hG
        rw [mem_filter] at hS
        have hmx : m < x := lt_of_le_of_ne (hm x) (fun h => hS.2 (h ▸ hx))
        rw [mem_image]
        exact ⟨insert m (S.erase x), mem_filter.2 ⟨hF S hS.1 x hx m hmx hS.2, mem_insert_self _ _⟩,
          erase_insert (fun h => hS.2 (mem_of_mem_erase h))⟩
    _ ≤ _ := card_image_le

/-- `∑_v d_v = k #F` for a family of `k`-sets. -/
lemma sum_vdeg {F : Finset (Finset V)} {k : ℕ} (hFk : ∀ S ∈ F, #S = k) :
    ∑ v, vdeg F v = k * #F := by
  unfold vdeg
  simp only [card_filter]
  rw [sum_comm]
  have : ∀ S ∈ F, ∑ v, (if v ∈ S then 1 else 0) = k := fun S hS => by
    rw [← card_filter, filter_mem_eq_inter, univ_inter, hFk S hS]
  rw [sum_congr rfl this, sum_const]
  simp [mul_comm]

/-- **Lemma `lem:shiftrank`, combinatorial half.** For a shifted family and the least vertex `m`
there is `D ⊆ F` with `#F = d_m + #D` and `#(∂D) ≤ d_m`; hence `#F ≤ d_m + KK_k(d_m)`. -/
theorem shifted_card_le {F : Finset (Finset V)} (hF : IsShifted F) {m : V} (hm : ∀ v, m ≤ v) :
    ∃ D ⊆ F, #F = vdeg F m + #D ∧ #(Finset.shadow D) ≤ vdeg F m :=
  ⟨_, filter_subset _ _, (card_split_shadow hF hm).1, (card_split_shadow hF hm).2⟩

/-- **Theorem B(a), combinatorial part (note 05, Steps 2–4).** For a shifted family `F` of
`k`-sets (`k ≥ 1`) and every `t`, `∑_v min(d_v, t) ≤ (k-1) #F + t + #D` for some `D ⊆ F` with
`#(∂D) ≤ t`. With Kruskal–Katona, `#D ≤ KK_k(t)`, so `Φ(F) ≤ t + KK_k(t) = g_k(t)`. -/
theorem shifted_capSum_le {F : Finset (Finset V)} (hF : IsShifted F) {k : ℕ} (hk : 1 ≤ k)
    (hFk : ∀ S ∈ F, #S = k) (t : ℕ) :
    ∃ D ⊆ F, #(Finset.shadow D) ≤ t ∧ ∑ v, min (vdeg F v) t ≤ (k - 1) * #F + t + #D := by
  obtain ⟨F', hsub, hsh, hmax, hle⟩ := prune k t _ F rfl hF hFk
  have hF'k : ∀ S ∈ F', #S = k := fun S hS => hFk S (hsub hS)
  have hlow : ∀ v, vdeg F' v ≤ t := no_high hsh hk hF'k hmax
  have hsum : ∑ v, min (vdeg F' v) t = k * #F' := by
    rw [sum_congr rfl fun v _ => min_eq_left (hlow v)]
    exact sum_vdeg hF'k
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨∅, empty_subset _, by simp, ?_⟩
    simp [univ_eq_empty]
  · obtain ⟨m, -, hm⟩ : ∃ m ∈ (univ : Finset V), ∀ v ∈ (univ : Finset V), m ≤ v :=
      ⟨_, min'_mem _ univ_nonempty, fun v hv => min'_le _ _ hv⟩
    obtain ⟨h1, h2⟩ := card_split_shadow hsh (fun v => hm v (mem_univ v))
    refine ⟨F'.filter (m ∉ ·), (filter_subset _ _).trans hsub, h2.trans (hlow m), ?_⟩
    have h3 := hlow m
    obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
    rw [hsum, Nat.add_sub_cancel] at hle
    rw [Nat.add_sub_cancel]
    have e : (c + 1) * #F' = c * #F' + #F' := by ring
    linarith

end Finite

end Simplicial
