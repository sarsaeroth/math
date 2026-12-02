import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Kruskal–Katona cascade function `g_k`

Formalization of the cascade function of `paper_simplicial/simplicial_brouwer.tex` (§1, before
Conjecture `conj:B`), of the identity `KK_k(t) = g_k(t) - t` (proof of Lemma `lem:shiftrank`),
and of Lemma `lem:KKlow`.

## The cascade

For `m ≥ 1` and `t ≥ 1` the `m`-cascade of `t` is the unique representation
`t = C(a_m, m) + C(a_{m-1}, m-1) + ⋯ + C(a_j, j)` with `a_m > a_{m-1} > ⋯ > a_j ≥ j ≥ 1`.
It is computed greedily: `a_m = top m t` is the largest `a` with `C(a, m) ≤ t`, and the rest is
the `(m-1)`-cascade of `t - C(a_m, m)`.

* `top i t` — the largest `a` with `C(a, i) ≤ t` (for `i ≥ 1`).
* `cascade m t : List (ℕ × ℕ)` — the list of pairs `(a_i, i)`, `i = m, m-1, …, j`, stopping when
  the remainder is `0`. Proved: `cascade_sum` (`∑ C(a_i, i) = t`), `cascade_index`
  (the `n`-th entry has index `m - n`), `cascade_le` (`1 ≤ i ≤ a_i`), `cascade_pairwise`
  (the `a_i` strictly decrease).
* `g k t` — the paper's `g_k(t) = ∑_i C(a_i + 1, i + 1)` over the `(k-1)`-cascade of `t`;
  `g_eq_cascade` states exactly this.
* `kkv m t = ∑_i C(a_i, i + 1)`.

## Main results (for `k ≥ 2`)

* `KK k t` — `max {|D| : D a family of k-sets, |∂D| ≤ t}` (families on `Fin n`, any `n`;
  every finite family is of this form after relabelling).
* `KK_eq` : `KK k t = g k t - t`, with `g_eq_add` : `g k t = t + kkv (k-1) t`.
  The upper bound uses Mathlib's Kruskal–Katona theorem `Finset.kruskal_katona`, compared with the
  colex initial segment `initSeg s` for an explicit `s` built from the cascade; the lower bound is
  an explicit family.
* `card_le_g_sub` : for any finite type `V`, a family of `k`-subsets of `V` with `|∂D| ≤ t` has
  `|D| ≤ g_k(t) - t`.
* `g_eq_self` : `g k t = t` for `t ≤ k - 1`; `g_self` : `g k k = k + 1`.
* `g_superadd` : `g k s + g k t ≤ g k (s + t)` (via `KK` on disjoint vertex sets);
  `g_mono` : `g k` is monotone.
* `KK_low` (Lemma `lem:KKlow`): for `t ≥ k`, `t + 2 ≤ k · KK_k(t) + k`, i.e.
  `KK_k(t) ≥ (t - k + 2)/k` (`KK_low_real`).
-/

open Finset
open scoped FinsetFamily

namespace Simplicial
namespace Cascade

/-! ### The greedy step -/

/-- For `i ≥ 1`, `top i t` is the largest `a` with `C(a, i) ≤ t`. -/
def top (i t : ℕ) : ℕ := Nat.findGreatest (fun a => a.choose i ≤ t) (t + i)

lemma choose_top_le {i : ℕ} (hi : 1 ≤ i) (t : ℕ) : (top i t).choose i ≤ t := by
  unfold top
  refine Nat.findGreatest_spec (P := fun a => a.choose i ≤ t) (m := 0) (Nat.zero_le _) ?_
  show (0 : ℕ).choose i ≤ t
  rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

lemma lt_choose_add {i : ℕ} (hi : 1 ≤ i) (t : ℕ) : t < (t + i + 1).choose i := by
  rw [Nat.choose_symm_of_eq_add (show t + i + 1 = i + (t + 1) by omega)]
  have h1 : (t + 1 + 1).choose (t + 1) ≤ (t + i + 1).choose (t + 1) :=
    Nat.choose_le_choose _ (by omega)
  rw [Nat.choose_succ_self_right] at h1
  omega

lemma lt_choose_top_succ {i : ℕ} (hi : 1 ≤ i) (t : ℕ) : t < (top i t + 1).choose i := by
  by_cases h : top i t + 1 ≤ t + i
  · have := Nat.findGreatest_is_greatest (P := fun a => a.choose i ≤ t) (n := t + i)
      (k := top i t + 1) (Nat.lt_succ_self _) h
    exact Nat.lt_of_not_le this
  · have hle : top i t ≤ t + i := Nat.findGreatest_le _
    have : top i t = t + i := by omega
    rw [this]; exact lt_choose_add hi t

lemma le_top {i t : ℕ} (hi : 1 ≤ i) (ht : 1 ≤ t) : i ≤ top i t := by
  unfold top
  refine Nat.le_findGreatest (by omega) ?_
  show i.choose i ≤ t
  rw [Nat.choose_self]; exact ht

lemma lt_of_choose {i a b t : ℕ} (h1 : a.choose i ≤ t) (h2 : t < b.choose i) : a < b := by
  by_contra h; push_neg at h
  have := Nat.choose_le_choose i h; omega

/-- `top` is characterized by `C(a, i) ≤ t < C(a+1, i)`. -/
lemma top_eq {i t a : ℕ} (hi : 1 ≤ i) (h1 : a.choose i ≤ t) (h2 : t < (a + 1).choose i) :
    top i t = a := by
  have e1 := choose_top_le hi t
  have e2 := lt_choose_top_succ hi t
  have := lt_of_choose e1 h2
  have := lt_of_choose h1 e2
  omega

/-- The remainder after the greedy step is smaller than `C(a, i-1)`. -/
lemma sub_lt_choose (j t : ℕ) : t - (top (j + 1) t).choose (j + 1) < (top (j + 1) t).choose j := by
  have e1 := choose_top_le (i := j + 1) (by omega) t
  have e2 := lt_choose_top_succ (i := j + 1) (by omega) t
  rw [Nat.choose_succ_succ'] at e2
  omega

/-! ### The cascade and the functions defined from it -/

/-- The `m`-cascade of `t`: the list of pairs `(a_i, i)` for `i = m, m-1, …`, with
`t = ∑ C(a_i, i)` (computed greedily, stopping when the remainder is `0`). -/
def cascade : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | j + 1, t =>
    if t = 0 then [] else (top (j + 1) t, j + 1) :: cascade j (t - (top (j + 1) t).choose (j + 1))

/-- `csum m t = ∑ C(a_i, i)` over the greedy steps (equal to `t` for `m ≥ 1`). -/
def csum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, t => (top (j + 1) t).choose (j + 1) + csum j (t - (top (j + 1) t).choose (j + 1))

/-- `kkv m t = ∑ C(a_i, i + 1)` over the `m`-cascade of `t` (this is `KK_{m+1}(t)`). -/
def kkv : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, t => (top (j + 1) t).choose (j + 2) + kkv j (t - (top (j + 1) t).choose (j + 1))

/-- `gcas m t = ∑ C(a_i + 1, i + 1)` over the `m`-cascade of `t`. -/
def gcas : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, t => (top (j + 1) t + 1).choose (j + 2) + gcas j (t - (top (j + 1) t).choose (j + 1))

/-- **The cascade function** `g_k(t) = ∑_i C(a_i + 1, i + 1)`, where
`t = ∑_i C(a_i, i)` is the `(k-1)`-cascade of `t` (see `g_eq_cascade`). -/
def g (k t : ℕ) : ℕ := gcas (k - 1) t

lemma csum_succ (j t : ℕ) : csum (j + 1) t =
    (top (j + 1) t).choose (j + 1) + csum j (t - (top (j + 1) t).choose (j + 1)) := rfl

lemma kkv_succ (j t : ℕ) : kkv (j + 1) t =
    (top (j + 1) t).choose (j + 2) + kkv j (t - (top (j + 1) t).choose (j + 1)) := rfl

lemma gcas_succ (j t : ℕ) : gcas (j + 1) t =
    (top (j + 1) t + 1).choose (j + 2) + gcas j (t - (top (j + 1) t).choose (j + 1)) := rfl

lemma choose_top_zero (j : ℕ) : (top (j + 1) 0).choose (j + 1) = 0 :=
  Nat.le_zero.1 (choose_top_le (by omega) 0)

lemma top_zero_lt (j : ℕ) : top (j + 1) 0 < j + 1 :=
  Nat.choose_eq_zero_iff.1 (choose_top_zero j)

lemma csum_zero : ∀ i, csum i 0 = 0
  | 0 => rfl
  | j + 1 => by rw [csum_succ, choose_top_zero, Nat.zero_sub, csum_zero j]

lemma kkv_zero : ∀ i, kkv i 0 = 0
  | 0 => rfl
  | j + 1 => by
    rw [kkv_succ, choose_top_zero, Nat.zero_sub, kkv_zero j,
      Nat.choose_eq_zero_of_lt (by have := top_zero_lt j; omega)]

lemma gcas_zero : ∀ i, gcas i 0 = 0
  | 0 => rfl
  | j + 1 => by
    rw [gcas_succ, choose_top_zero, Nat.zero_sub, gcas_zero j,
      Nat.choose_eq_zero_of_lt (by have := top_zero_lt j; omega)]

/-- `csum m t = t` for `m ≥ 1`: the cascade sums to `t`. -/
theorem csum_eq : ∀ (i t : ℕ), 1 ≤ i → csum i t = t
  | 0, _, h => absurd h (by omega)
  | j + 1, t, _ => by
    rw [csum_succ]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have h1 : (top 1 t).choose 1 ≤ t := choose_top_le (by omega) t
      have h2 : t - (top 1 t).choose 1 < (top 1 t).choose 0 := sub_lt_choose 0 t
      rw [Nat.choose_zero_right] at h2
      show (top 1 t).choose 1 + 0 = t
      omega
    · have h1 := choose_top_le (i := j + 1) (by omega) t
      rw [csum_eq j _ hj]; omega

/-- `gcas = csum + kkv` (Pascal's rule termwise). -/
theorem gcas_eq : ∀ (i t : ℕ), gcas i t = csum i t + kkv i t
  | 0, _ => rfl
  | j + 1, t => by
    rw [gcas_succ, csum_succ, kkv_succ, gcas_eq j, Nat.choose_succ_succ']
    simp only [show j + 1 + 1 = j + 2 from rfl]
    omega

/-- `g_k(t) = t + KK_k(t)` where `KK_k(t) = kkv (k-1) t`. -/
theorem g_eq_add {k : ℕ} (hk : 2 ≤ k) (t : ℕ) : g k t = t + kkv (k - 1) t := by
  rw [g, gcas_eq, csum_eq _ _ (by omega)]

lemma self_le_g {k : ℕ} (hk : 2 ≤ k) (t : ℕ) : t ≤ g k t := by
  rw [g_eq_add hk]; omega

/-! ### The cascade list matches the paper's definition -/

lemma cascade_succ (j t : ℕ) : cascade (j + 1) t =
    if t = 0 then [] else
      (top (j + 1) t, j + 1) :: cascade j (t - (top (j + 1) t).choose (j + 1)) := rfl

lemma cascade_zero : ∀ i, cascade i 0 = []
  | 0 => rfl
  | _ + 1 => rfl

/-- `∑ C(a_i, i) = t` over the `m`-cascade of `t`, for `m ≥ 1`. -/
lemma cascade_sum_csum (i t : ℕ) :
    ((cascade i t).map fun p => p.1.choose p.2).sum = csum i t := by
  induction i generalizing t with
  | zero => rfl
  | succ j ih =>
    rw [cascade_succ, csum_succ]
    by_cases ht : t = 0
    · subst ht; rw [if_pos rfl, choose_top_zero, Nat.zero_sub, csum_zero]; rfl
    · rw [if_neg ht, List.map_cons, List.sum_cons, ih]

theorem cascade_sum (i t : ℕ) (hi : 1 ≤ i) :
    ((cascade i t).map fun p => p.1.choose p.2).sum = t := by
  rw [cascade_sum_csum, csum_eq i t hi]

/-- **`g_k` as defined in the paper**: `g_k(t) = ∑ C(a_i + 1, i + 1)` over the
`(k-1)`-cascade `t = ∑ C(a_i, i)`. -/
theorem g_eq_cascade (k t : ℕ) :
    g k t = ((cascade (k - 1) t).map fun p => (p.1 + 1).choose (p.2 + 1)).sum := by
  rw [g]
  generalize k - 1 = i
  induction i generalizing t with
  | zero => rfl
  | succ j ih =>
    rw [cascade_succ, gcas_succ]
    by_cases ht : t = 0
    · subst ht; rw [if_pos rfl, choose_top_zero, Nat.zero_sub, gcas_zero,
        Nat.choose_eq_zero_of_lt (by have := top_zero_lt j; omega)]; rfl
    · rw [if_neg ht, List.map_cons, List.sum_cons, ih]

/-- `KK_k(t) = ∑ C(a_i, i + 1)` over the `(k-1)`-cascade. -/
theorem kkv_eq_cascade (i t : ℕ) :
    kkv i t = ((cascade i t).map fun p => p.1.choose (p.2 + 1)).sum := by
  induction i generalizing t with
  | zero => rfl
  | succ j ih =>
    rw [cascade_succ, kkv_succ]
    by_cases ht : t = 0
    · subst ht; rw [if_pos rfl, choose_top_zero, Nat.zero_sub, kkv_zero,
        Nat.choose_eq_zero_of_lt (by have := top_zero_lt j; omega)]; rfl
    · rw [if_neg ht, List.map_cons, List.sum_cons, ih]

/-- The indices of the `m`-cascade are `m, m-1, m-2, …` (consecutive, starting at `m`). -/
theorem cascade_index (i t n : ℕ) (p : ℕ × ℕ) (h : (cascade i t)[n]? = some p) :
    p.2 = i - n := by
  induction i generalizing t n with
  | zero => simp [cascade] at h
  | succ j ih =>
    rw [cascade_succ] at h
    by_cases ht : t = 0
    · simp [ht] at h
    · rw [if_neg ht] at h
      rcases n with _ | n
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h; rfl
      · rw [List.getElem?_cons_succ] at h
        rw [ih _ _ h]; omega

/-- Every entry `(a_i, i)` of the cascade has `1 ≤ i ≤ a_i`. -/
theorem cascade_le (i t : ℕ) : ∀ p ∈ cascade i t, 1 ≤ p.2 ∧ p.2 ≤ p.1 := by
  induction i generalizing t with
  | zero => simp [cascade]
  | succ j ih =>
    rw [cascade_succ]
    by_cases ht : t = 0
    · simp [ht]
    · rw [if_neg ht]
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨by omega, le_top (by omega) (by omega)⟩
      · exact ih _ p hp

/-- All `a_i` in the `j`-cascade of `r` are `< b` when `r < C(b, j)`. -/
lemma cascade_lt (j r b : ℕ) (hr : r < b.choose j) : ∀ p ∈ cascade j r, p.1 < b := by
  induction j generalizing r with
  | zero => simp [cascade]
  | succ j ih =>
    rw [cascade_succ]
    by_cases ht : r = 0
    · simp [ht]
    · rw [if_neg ht]
      have h1 := choose_top_le (i := j + 1) (by omega) r
      have htb : top (j + 1) r < b := lt_of_choose h1 hr
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact htb
      · refine ih _ ?_ p hp
        exact (sub_lt_choose j r).trans_le (Nat.choose_le_choose _ htb.le)

/-- The `a_i` of the cascade are strictly decreasing. -/
theorem cascade_pairwise (i t : ℕ) : (cascade i t).Pairwise fun p q => q.1 < p.1 := by
  induction i generalizing t with
  | zero => simp [cascade]
  | succ j ih =>
    rw [cascade_succ]
    by_cases ht : t = 0
    · simp [ht]
    · rw [if_neg ht, List.pairwise_cons]
      exact ⟨fun q hq => cascade_lt j _ _ (sub_lt_choose j t) q hq, ih _⟩

/-! ### Colex initial segments on `Fin N` -/

open Finset.Colex

lemma initSeg_empty {N : ℕ} : initSeg (∅ : Finset (Fin N)) = {∅} := by
  ext t
  rw [mem_initSeg, mem_singleton, card_empty]
  constructor
  · rintro ⟨h, -⟩; exact card_eq_zero.1 h.symm
  · rintro rfl; exact ⟨rfl, le_rfl⟩

lemma initSeg_insert {N : ℕ} (s : Finset (Fin N)) (a : Fin N) (ha : ∀ x ∈ s, x < a) :
    initSeg (insert a s) = powersetCard (#s + 1) (Iio a) ∪ (initSeg s).image (insert a) := by
  have has : a ∉ s := fun h => lt_irrefl a (ha a h)
  ext t
  simp only [mem_initSeg, mem_union, mem_powersetCard, mem_image, card_insert_of_notMem has]
  constructor
  · rintro ⟨hc, hle⟩
    by_cases hat : a ∈ t
    · right
      refine ⟨t.erase a, ⟨?_, ?_⟩, insert_erase hat⟩
      · rw [card_erase_of_mem hat]; omega
      · have := (toColex_sdiff_le_toColex_sdiff (u := {a}) (singleton_subset_iff.2 hat)
          (singleton_subset_iff.2 (mem_insert_self a s))).2 hle
        rwa [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, erase_insert has] at this
    · left
      refine ⟨fun x hx => mem_Iio.2 ?_, hc.symm⟩
      have hb : ∀ b ∈ insert a s, b ≤ a := by
        intro b hb
        rcases mem_insert.1 hb with rfl | hb
        · exact le_rfl
        · exact (ha b hb).le
      have := forall_le_mono hle hb x hx
      exact lt_of_le_of_ne this (fun h => hat (h ▸ hx))
  · rintro (⟨hsub, hc⟩ | ⟨u, ⟨hc, hle⟩, rfl⟩)
    · refine ⟨hc.symm, ?_⟩
      rw [toColex_le_toColex]
      intro x hx _
      exact ⟨a, mem_insert_self a s, fun h => lt_irrefl a (mem_Iio.1 (hsub h)),
        (mem_Iio.1 (hsub hx)).le⟩
    · have hau : a ∉ u := fun h => lt_irrefl a (forall_lt_mono hle ha a h)
      refine ⟨by rw [card_insert_of_notMem hau]; omega, ?_⟩
      refine (toColex_sdiff_le_toColex_sdiff (u := {a})
        (singleton_subset_iff.2 (mem_insert_self a u))
        (singleton_subset_iff.2 (mem_insert_self a s))).1 ?_
      rwa [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, erase_insert has, erase_insert hau]

/-- Number of colex predecessors: `#initSeg(s ∪ {a}) = C(a, #s + 1) + #initSeg s` for `s < a`. -/
lemma card_initSeg_insert {N : ℕ} (s : Finset (Fin N)) (a : Fin N) (ha : ∀ x ∈ s, x < a) :
    #(initSeg (insert a s)) = (a : ℕ).choose (#s + 1) + #(initSeg s) := by
  have hmem : ∀ u ∈ initSeg s, a ∉ u := fun u hu h =>
    lt_irrefl a (forall_lt_mono (mem_initSeg.1 hu).2 ha a h)
  rw [initSeg_insert s a ha, card_union_of_disjoint, card_powersetCard, Fin.card_Iio,
    card_image_of_injOn]
  · intro u hu v hv h
    have h' : insert a u = insert a v := h
    rw [← erase_insert (hmem u hu), ← erase_insert (hmem v hv), h']
  · rw [disjoint_left]
    intro t ht ht'
    obtain ⟨u, -, rfl⟩ := mem_image.1 ht'
    exact lt_irrefl a (mem_Iio.1 ((mem_powersetCard.1 ht).1 (mem_insert_self a u)))

/-- The colex comparison set. For `t < C(b, i)` there is an `(i+1)`-subset `s` of `{0, …, b-1}`
containing `0` whose colex initial segment has `KK + 1` elements and whose "erase the minimum"
initial segment has more than `t` elements. -/
lemma exists_colex : ∀ (i t N b : ℕ), b ≤ N → i < b → t < b.choose i →
    ∃ s : Finset (Fin N), #s = i + 1 ∧ (∀ x ∈ s, (x : ℕ) < b) ∧ ∃ h : s.Nonempty,
      ((s.min' h : Fin N) : ℕ) = 0 ∧ #(initSeg s) = kkv i t + 1 ∧
      csum i t + 1 ≤ #(initSeg (s.erase (s.min' h)))
  | 0, t, N, b, hbN, hib, htb => by
    have ht : t = 0 := by rw [Nat.choose_zero_right] at htb; omega
    subst ht
    have h0 : 0 < N := by omega
    set z : Fin N := ⟨0, h0⟩
    refine ⟨{z}, card_singleton _, ?_, singleton_nonempty _, ?_, ?_, ?_⟩
    · intro x hx; rw [mem_singleton] at hx; subst hx; show 0 < b; omega
    · rw [min'_singleton]
    · have := card_initSeg_insert (∅ : Finset (Fin N)) z (by simp)
      rw [insert_empty_eq] at this
      rw [this, initSeg_empty, card_singleton]
      simp [z, kkv]
    · rw [min'_singleton, erase_singleton, initSeg_empty, card_singleton]
      rfl
  | j + 1, t, N, b, hbN, hib, htb => by
    have hc := choose_top_le (i := j + 1) (by omega) t
    set a0 := top (j + 1) t with ha0
    set r := t - a0.choose (j + 1) with hr
    set a' := if t = 0 then j + 1 else a0 with ha'
    have ha'b : a' < b := by
      by_cases ht : t = 0
      · rw [ha', if_pos ht]; omega
      · rw [ha', if_neg ht]; exact lt_of_choose hc htb
    have hja' : j < a' := by
      by_cases ht : t = 0
      · rw [ha', if_pos ht]; omega
      · rw [ha', if_neg ht]
        have := le_top (i := j + 1) (by omega) (show 1 ≤ t by omega); omega
    have hra' : r < a'.choose j := by
      by_cases ht : t = 0
      · rw [ha', if_pos ht]
        have : r = 0 := by rw [hr, ht, Nat.zero_sub]
        rw [this]; exact Nat.choose_pos (by omega)
      · rw [ha', if_neg ht]; exact sub_lt_choose j t
    obtain ⟨s', hs'c, hs'b, hne, hmin, hcnt, hsh⟩ := exists_colex j r N a' (by omega) hja' hra'
    set A : Fin N := ⟨a', by omega⟩ with hAdef
    have hA : ∀ x ∈ s', x < A := fun x hx => Fin.lt_def.2 (hs'b x hx)
    have hAs : A ∉ s' := fun h => lt_irrefl _ (hA A h)
    set m0 := s'.min' hne with hm0
    have hmin_lt : m0 < A := hA _ (min'_mem _ _)
    have hm : (insert A s').min' (insert_nonempty A s') = m0 := by
      refine le_antisymm (min'_le _ _ (mem_insert_of_mem (min'_mem _ _))) ?_
      refine le_min' _ _ _ fun y hy => ?_
      rcases mem_insert.1 hy with rfl | hy
      · exact hmin_lt.le
      · exact min'_le _ _ hy
    -- the two cases `t = 0` and `t ≠ 0` for the leading coefficients
    have hlead1 : a'.choose (j + 2) = a0.choose (j + 2) := by
      by_cases ht : t = 0
      · have h0 : a0.choose (j + 1) = 0 := by rw [ht] at hc; omega
        have := Nat.choose_eq_zero_iff.1 h0
        rw [ha', if_pos ht, Nat.choose_eq_zero_of_lt (by omega),
          Nat.choose_eq_zero_of_lt (by omega)]
      · rw [ha', if_neg ht]
    have hlead2 : a0.choose (j + 1) ≤ a'.choose (j + 1) := by
      by_cases ht : t = 0
      · rw [ht] at hc; omega
      · rw [ha', if_neg ht]
    refine ⟨insert A s', ?_, ?_, insert_nonempty _ _, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hAs, hs'c]
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact ha'b
      · exact (hs'b x hx).trans ha'b
    · rw [hm]; exact hmin
    · rw [card_initSeg_insert s' A hA, hcnt, hs'c, kkv_succ, ← ha0, ← hr]
      show a'.choose (j + 1 + 1) + (kkv j r + 1) = a0.choose (j + 2) + kkv j r + 1
      rw [hlead1]; omega
    · rw [hm, erase_insert_of_ne (ne_of_gt hmin_lt)]
      have hA' : ∀ x ∈ s'.erase m0, x < A := fun x hx => hA x (mem_of_mem_erase hx)
      rw [card_initSeg_insert _ A hA', card_erase_of_mem (min'_mem _ _), hs'c, csum_succ, ← ha0,
        ← hr]
      show a0.choose (j + 1) + csum j r + 1 ≤ a'.choose (j + 1 - 1 + 1) + _
      rw [show j + 1 - 1 + 1 = j + 1 by omega]
      omega

/-- An explicit family of `(i+1)`-sets with `kkv i t` members and shadow at most `csum i t`. -/
lemma exists_family : ∀ (i t N b : ℕ), b ≤ N → t < b.choose i →
    ∃ D : Finset (Finset (Fin N)), (∀ s ∈ D, #s = i + 1) ∧ (∀ s ∈ D, ∀ x ∈ s, (x : ℕ) < b) ∧
      #D = kkv i t ∧ #(∂ D) ≤ csum i t
  | 0, t, N, b, _, _ => ⟨∅, by simp, by simp, by simp [kkv], by simp [csum]⟩
  | j + 1, t, N, b, hbN, htb => by
    have hc := choose_top_le (i := j + 1) (by omega) t
    set a0 := top (j + 1) t with ha0
    set r := t - a0.choose (j + 1) with hr
    have ha0b : a0 < b := lt_of_choose hc htb
    obtain ⟨D', hD'c, hD'b, hD'card, hD'sh⟩ :=
      exists_family j r N a0 (by omega) (sub_lt_choose j t)
    set A : Fin N := ⟨a0, by omega⟩ with hAdef
    have hA : ∀ s ∈ D', ∀ x ∈ s, x < A := fun s hs x hx => Fin.lt_def.2 (hD'b s hs x hx)
    have hAs : ∀ s ∈ D', A ∉ s := fun s hs h => lt_irrefl _ (hA s hs A h)
    refine ⟨powersetCard (j + 2) (Iio A) ∪ D'.image (insert A), ?_, ?_, ?_, ?_⟩
    · intro s hs
      rcases mem_union.1 hs with hs | hs
      · exact (mem_powersetCard.1 hs).2
      · obtain ⟨u, hu, rfl⟩ := mem_image.1 hs
        rw [card_insert_of_notMem (hAs u hu), hD'c u hu]
    · intro s hs x hx
      rcases mem_union.1 hs with hs | hs
      · have h1 : x < A := mem_Iio.1 ((mem_powersetCard.1 hs).1 hx)
        have h2 : (x : ℕ) < a0 := h1
        omega
      · obtain ⟨u, hu, rfl⟩ := mem_image.1 hs
        rcases mem_insert.1 hx with rfl | hx
        · exact ha0b
        · exact (hD'b u hu x hx).trans ha0b
    · rw [card_union_of_disjoint, card_powersetCard, Fin.card_Iio, card_image_of_injOn, hD'card,
        kkv_succ]
      · intro u hu v hv h
        have h' : insert A u = insert A v := h
        rw [← erase_insert (hAs u hu), ← erase_insert (hAs v hv), h']
      · rw [disjoint_left]
        intro s hs hs'
        obtain ⟨u, -, rfl⟩ := mem_image.1 hs'
        exact lt_irrefl A (mem_Iio.1 ((mem_powersetCard.1 hs).1 (mem_insert_self A u)))
    · have hsub : ∂ (powersetCard (j + 2) (Iio A) ∪ D'.image (insert A)) ⊆
          powersetCard (j + 1) (Iio A) ∪ (∂ D').image (insert A) := by
        intro u hu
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
            rw [erase_insert (hAs s0 hs0)]
            exact mem_union_left _ (mem_powersetCard.2
              ⟨fun y hy => mem_Iio.2 (hA s0 hs0 y hy), hD'c s0 hs0⟩)
          · rw [erase_insert_of_ne (Ne.symm hxA)]
            have hx0 : x ∈ s0 := (mem_insert.1 hx).resolve_left hxA
            exact mem_union_right _ (mem_image.2 ⟨_, erase_mem_shadow hs0 hx0, rfl⟩)
      calc #(∂ (powersetCard (j + 2) (Iio A) ∪ D'.image (insert A)))
          ≤ #(powersetCard (j + 1) (Iio A) ∪ (∂ D').image (insert A)) := card_le_card hsub
        _ ≤ #(powersetCard (j + 1) (Iio A)) + #((∂ D').image (insert A)) := card_union_le _ _
        _ ≤ a0.choose (j + 1) + #(∂ D') := by
            rw [card_powersetCard, Fin.card_Iio]; exact Nat.add_le_add_left card_image_le _
        _ ≤ csum (j + 1) t := by rw [csum_succ, ← ha0, ← hr]; omega

/-! ### Kruskal–Katona: `KK_k(t) = g_k(t) - t` -/

/-- Shadows do not grow under an injective relabelling of the ground set. -/
lemma card_shadow_map_emb_le {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ↪ β)
    (D : Finset (Finset α)) :
    #(∂ (D.map (mapEmbedding e).toEmbedding)) ≤ #(∂ D) := by
  rw [← card_map (s := ∂ D) (mapEmbedding e).toEmbedding]
  refine card_le_card fun G hG => ?_
  rw [mem_shadow_iff] at hG
  obtain ⟨s', hs', a, ha, rfl⟩ := hG
  rw [mem_map] at hs'
  obtain ⟨s, hs, rfl⟩ := hs'
  simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_map] at ha ⊢
  obtain ⟨b, hb, rfl⟩ := ha
  exact ⟨s.erase b, erase_mem_shadow hs hb, by rw [map_erase]⟩

lemma sized_map {α β : Type*} [DecidableEq β] (e : α ↪ β) (D : Finset (Finset α)) {r : ℕ}
    (hD : ∀ s ∈ D, #s = r) : ∀ s ∈ D.map (mapEmbedding e).toEmbedding, #s = r := by
  intro s hs
  rw [mem_map] at hs
  obtain ⟨s0, hs0, rfl⟩ := hs
  simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map, hD s0 hs0]

/-- **Kruskal–Katona, cascade form (upper bound).** A family of `(i+1)`-subsets of `Fin n` whose
shadow has at most `t` elements has at most `kkv i t` members. -/
theorem card_le_kkv {n i : ℕ} (hi : 1 ≤ i) (t : ℕ) (D : Finset (Finset (Fin n)))
    (hD : ∀ s ∈ D, #s = i + 1) (hsh : #(∂ D) ≤ t) : #D ≤ kkv i t := by
  by_contra hlt
  push_neg at hlt
  set b := t + i + 1 with hb
  set N := n + b with hN
  set e : Fin n ↪ Fin N := Fin.castLEEmb (by omega)
  set D' := D.map (mapEmbedding e).toEmbedding with hD'
  have hD'card : #D' = #D := card_map _
  have hD'sized : (D' : Set (Finset (Fin N))).Sized (i + 1) :=
    fun s hs => sized_map e D hD s (mem_coe.1 hs)
  have hD'sh : #(∂ D') ≤ t := (card_shadow_map_emb_le e D).trans hsh
  obtain ⟨s, hsc, -, hne, -, hcnt, hsh'⟩ :=
    exists_colex i t N b (by omega) (by omega) (lt_choose_add hi t)
  have hKK := Finset.kruskal_katona hD'sized (𝒞 := initSeg s) (by rw [hcnt, hD'card]; omega)
    (by rw [← hsc]; exact isInitSeg_initSeg)
  rw [shadow_initSeg hne] at hKK
  rw [csum_eq i t hi] at hsh'
  omega

/-- The set of sizes of families of `k`-sets (on some `Fin n`) with shadow of size at most `t`. -/
def KKset (k t : ℕ) : Set ℕ :=
  {m | ∃ (n : ℕ) (D : Finset (Finset (Fin n))), (∀ s ∈ D, #s = k) ∧ #(∂ D) ≤ t ∧ #D = m}

/-- `KK_k(t) = max {|D| : D a family of k-sets with |∂D| ≤ t}`. -/
noncomputable def KK (k t : ℕ) : ℕ := sSup (KKset k t)

theorem KK_eq_kkv {k : ℕ} (hk : 2 ≤ k) (t : ℕ) : KK k t = kkv (k - 1) t := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hi : 1 ≤ i := by omega
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · obtain ⟨D, hDc, -, hDcard, hDsh⟩ :=
      exists_family i t (t + i + 1) (t + i + 1) le_rfl (lt_choose_add hi t)
    exact ⟨_, D, hDc, by rw [csum_eq i t hi] at hDsh; exact hDsh, hDcard⟩
  · rintro m ⟨n, D, hD, hsh, rfl⟩
    exact card_le_kkv hi t D hD hsh

/-- **`KK_k(t) = g_k(t) - t`** (paper, proof of Lemma `lem:shiftrank`). -/
theorem KK_eq {k : ℕ} (hk : 2 ≤ k) (t : ℕ) : KK k t = g k t - t := by
  rw [KK_eq_kkv hk, g_eq_add hk]; omega

/-- The maximum in `KK_k(t)` is attained. -/
theorem exists_KK {k : ℕ} (hk : 2 ≤ k) (t : ℕ) : ∃ (n : ℕ) (D : Finset (Finset (Fin n))),
    (∀ s ∈ D, #s = k) ∧ #(∂ D) ≤ t ∧ #D = g k t - t := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hi : 1 ≤ i := by omega
  obtain ⟨D, hDc, -, hDcard, hDsh⟩ :=
    exists_family i t (t + i + 1) (t + i + 1) le_rfl (lt_choose_add hi t)
  refine ⟨_, D, hDc, by rw [csum_eq i t hi] at hDsh; exact hDsh, ?_⟩
  rw [hDcard, g_eq_add hk, Nat.add_sub_cancel]; omega

/-- **Kruskal–Katona for any finite ground set.** A family of `k`-subsets of a finite type `V`
whose shadow has at most `t` elements has at most `g_k(t) - t = KK_k(t)` members. -/
theorem card_le_g_sub {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (hk : 2 ≤ k) (t : ℕ)
    (D : Finset (Finset V)) (hD : ∀ s ∈ D, #s = k) (hsh : #(∂ D) ≤ t) : #D ≤ g k t - t := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hi : 1 ≤ i := by omega
  set e : V ↪ Fin (Fintype.card V) := (Fintype.equivFin V).toEmbedding
  have h := card_le_kkv hi t (D.map (mapEmbedding e).toEmbedding) (sized_map e D hD)
    ((card_shadow_map_emb_le e D).trans hsh)
  rw [card_map] at h
  rw [g_eq_add hk, Nat.add_sub_cancel] at *
  simpa using h

/-! ### Elementary properties of `g_k` -/

/-- `KK_k(t) = 0` for `t ≤ k - 1`. -/
theorem kkv_eq_zero : ∀ (i t : ℕ), t ≤ i → kkv i t = 0
  | 0, _, _ => rfl
  | j + 1, t, ht => by
    rw [kkv_succ]
    have hc := choose_top_le (i := j + 1) (by omega) t
    have htop : top (j + 1) t ≤ j + 1 := by
      by_contra h
      push_neg at h
      have := Nat.choose_le_choose (j + 1) (show j + 1 + 1 ≤ top (j + 1) t by omega)
      rw [Nat.choose_succ_self_right] at this
      omega
    rw [Nat.choose_eq_zero_of_lt (by omega : top (j + 1) t < j + 2), kkv_eq_zero j _ ?_]
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp
    · have := le_top (i := j + 1) (by omega) htpos
      have h' : top (j + 1) t = j + 1 := by omega
      rw [h', Nat.choose_self]; omega

/-- `g_k(t) = t` for `t ≤ k - 1`. -/
theorem g_eq_self {k t : ℕ} (hk : 2 ≤ k) (ht : t ≤ k - 1) : g k t = t := by
  rw [g_eq_add hk, kkv_eq_zero _ _ ht]; rfl

/-- `g_k(k) = k + 1`. -/
theorem g_self {k : ℕ} (hk : 2 ≤ k) : g k k = k + 1 := by
  rw [g_eq_add hk]
  congr 1
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [show j + 2 - 1 = j + 1 by omega, kkv_succ]
  have htop : top (j + 1) (j + 2) = j + 2 := by
    refine top_eq (by omega) (by rw [Nat.choose_succ_self_right]) ?_
    rw [Nat.choose_succ_succ', Nat.choose_succ_self_right]
    have := Nat.choose_pos (show j ≤ j + 2 by omega)
    omega
  rw [htop, Nat.choose_succ_self_right, Nat.sub_self, Nat.choose_self, kkv_zero]

/-- `KK_k` is monotone. -/
theorem kkv_mono {i : ℕ} (hi : 1 ≤ i) {s t : ℕ} (hst : s ≤ t) : kkv i s ≤ kkv i t := by
  obtain ⟨D, hDc, -, hDcard, hDsh⟩ :=
    exists_family i s (s + i + 1) (s + i + 1) le_rfl (lt_choose_add hi s)
  rw [csum_eq i s hi] at hDsh
  rw [← hDcard]
  exact card_le_kkv hi t D hDc (hDsh.trans hst)

/-- `g_k` is monotone. -/
theorem g_mono {k : ℕ} (hk : 2 ≤ k) {s t : ℕ} (hst : s ≤ t) : g k s ≤ g k t := by
  rw [g_eq_add hk, g_eq_add hk]
  have := kkv_mono (i := k - 1) (by omega) hst
  omega

lemma shadow_union_subset {α : Type*} [DecidableEq α] (A B : Finset (Finset α)) :
    ∂ (A ∪ B) ⊆ ∂ A ∪ ∂ B := by
  intro u hu
  rw [mem_shadow_iff] at hu
  obtain ⟨s, hs, x, hx, rfl⟩ := hu
  rcases mem_union.1 hs with h | h
  · exact mem_union_left _ (erase_mem_shadow h hx)
  · exact mem_union_right _ (erase_mem_shadow h hx)

/-- `KK_k` is superadditive: the disjoint union of extremal families on disjoint vertex sets. -/
theorem kkv_superadd {i : ℕ} (hi : 1 ≤ i) (s t : ℕ) : kkv i s + kkv i t ≤ kkv i (s + t) := by
  set N1 := s + i + 1
  set N2 := t + i + 1
  obtain ⟨D1, hD1c, -, hD1card, hD1sh⟩ := exists_family i s N1 N1 le_rfl (lt_choose_add hi s)
  obtain ⟨D2, hD2c, -, hD2card, hD2sh⟩ := exists_family i t N2 N2 le_rfl (lt_choose_add hi t)
  rw [csum_eq i s hi] at hD1sh
  rw [csum_eq i t hi] at hD2sh
  let e1 : Fin N1 ↪ Fin (N1 + N2) :=
    ⟨fun x => ⟨x, by omega⟩, fun x y h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let e2 : Fin N2 ↪ Fin (N1 + N2) :=
    ⟨fun x => ⟨N1 + x, by omega⟩, fun x y h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  set D1' := D1.map (mapEmbedding e1).toEmbedding
  set D2' := D2.map (mapEmbedding e2).toEmbedding
  have hdisj : Disjoint D1' D2' := by
    rw [disjoint_left]
    intro X h1 h2
    simp only [D1', D2', mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply] at h1 h2
    obtain ⟨A, hA, rfl⟩ := h1
    obtain ⟨B, -, hB⟩ := h2
    obtain ⟨x, hx⟩ : A.Nonempty := by rw [← card_pos, hD1c A hA]; omega
    have : e1 x ∈ B.map e2 := by rw [hB]; exact mem_map_of_mem _ hx
    obtain ⟨y, -, hy⟩ := mem_map.1 this
    have h1 : ((e2 y : Fin (N1 + N2)) : ℕ) = N1 + y := rfl
    have h2 : ((e1 x : Fin (N1 + N2)) : ℕ) = x := rfl
    have := congrArg Fin.val hy
    rw [h1, h2] at this
    have := x.isLt
    omega
  have hsized : ∀ X ∈ D1' ∪ D2', #X = i + 1 := by
    intro X hX
    rcases mem_union.1 hX with h | h
    · exact sized_map e1 D1 hD1c X h
    · exact sized_map e2 D2 hD2c X h
  have hsh : #(∂ (D1' ∪ D2')) ≤ s + t :=
    calc #(∂ (D1' ∪ D2')) ≤ #(∂ D1' ∪ ∂ D2') := card_le_card (shadow_union_subset _ _)
      _ ≤ #(∂ D1') + #(∂ D2') := card_union_le _ _
      _ ≤ #(∂ D1) + #(∂ D2) :=
          Nat.add_le_add (card_shadow_map_emb_le e1 D1) (card_shadow_map_emb_le e2 D2)
      _ ≤ s + t := Nat.add_le_add hD1sh hD2sh
  have := card_le_kkv hi (s + t) _ hsized hsh
  rw [card_union_of_disjoint hdisj, card_map, card_map, hD1card, hD2card] at this
  exact this

/-- **Superadditivity of `g_k`.** -/
theorem g_superadd {k : ℕ} (hk : 2 ≤ k) (s t : ℕ) : g k s + g k t ≤ g k (s + t) := by
  rw [g_eq_add hk, g_eq_add hk, g_eq_add hk]
  have := kkv_superadd (i := k - 1) (by omega) s t
  omega

/-! ### Lemma `lem:KKlow` -/

lemma choose_le_mul {a j K : ℕ} (hK : j + 2 ≤ K) (ha : j + 2 ≤ a) :
    a.choose (j + 1) ≤ K * a.choose (j + 2) := by
  have h := Nat.choose_succ_right_eq a (j + 1)
  have h1 : 1 ≤ a - (j + 1) := by omega
  calc a.choose (j + 1) ≤ a.choose (j + 1) * (a - (j + 1)) := Nat.le_mul_of_pos_right _ h1
    _ = a.choose (j + 2) * (j + 2) := h.symm
    _ ≤ a.choose (j + 2) * K := Nat.mul_le_mul_left _ hK
    _ = K * a.choose (j + 2) := Nat.mul_comm _ _

lemma choose_le_mul_add_one {a j K : ℕ} (hK : j + 2 ≤ K) :
    a.choose (j + 1) ≤ K * a.choose (j + 2) + 1 := by
  by_cases ha : j + 2 ≤ a
  · have := choose_le_mul hK ha; omega
  · rcases Nat.lt_or_ge a (j + 1) with h | h
    · rw [Nat.choose_eq_zero_of_lt h]; omega
    · rw [show a = j + 1 by omega, Nat.choose_self]; omega

/-- Each level of the cascade loses at most `1`: `t ≤ K · KK + (j+1)` for `K ≥ j + 2`. -/
lemma kk_low_aux : ∀ (j t K : ℕ), j + 2 ≤ K → t ≤ K * kkv (j + 1) t + (j + 1)
  | 0, t, K, hK => by
    have h1 : (top 1 t).choose 1 ≤ t := choose_top_le (by omega) t
    have h2 : t - (top 1 t).choose 1 < (top 1 t).choose 0 := sub_lt_choose 0 t
    rw [Nat.choose_zero_right] at h2
    have h3 : (top 1 t).choose 1 ≤ K * (top 1 t).choose 2 + 1 :=
      choose_le_mul_add_one (j := 0) hK
    show t ≤ K * (top 1 t).choose 2 + 1
    omega
  | j + 1, t, K, hK => by
    have h1 : (top (j + 2) t).choose (j + 2) ≤ t := choose_top_le (by omega) t
    have h3 : (top (j + 2) t).choose (j + 2) ≤ K * (top (j + 2) t).choose (j + 3) + 1 :=
      choose_le_mul_add_one (j := j + 1) hK
    have ih := kk_low_aux j (t - (top (j + 2) t).choose (j + 2)) K (by omega)
    show t ≤ K * ((top (j + 2) t).choose (j + 3) +
      kkv (j + 1) (t - (top (j + 2) t).choose (j + 2))) + (j + 2)
    rw [Nat.mul_add]
    omega

/-- **Lemma `lem:KKlow`** (natural-number form): for `2 ≤ k ≤ t`,
`t + 2 ≤ k · KK_k(t) + k`, where `KK_k(t) = g_k(t) - t`. -/
theorem KK_low {k t : ℕ} (hk : 2 ≤ k) (hkt : k ≤ t) : t + 2 ≤ k * (g k t - t) + k := by
  rw [g_eq_add hk, Nat.add_sub_cancel_left]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [show j + 2 - 1 = j + 1 by omega, kkv_succ]
  have h1 := choose_top_le (i := j + 1) (by omega) t
  have hge : j + 2 ≤ top (j + 1) t := by
    unfold top
    refine Nat.le_findGreatest (by omega) ?_
    show (j + 2).choose (j + 1) ≤ t
    rw [Nat.choose_succ_self_right]; omega
  have h3 := choose_le_mul (K := j + 2) le_rfl hge
  have hr : t - (top (j + 1) t).choose (j + 1) ≤
      (j + 2) * kkv j (t - (top (j + 1) t).choose (j + 1)) + j := by
    rcases j with _ | j
    · have h2 := sub_lt_choose 0 t
      rw [Nat.choose_zero_right] at h2
      omega
    · exact kk_low_aux j _ (j + 1 + 2) (by omega)
  rw [Nat.mul_add]
  omega

/-- **Lemma `lem:KKlow`** (paper form): for `2 ≤ k ≤ t`, `KK_k(t) ≥ (t - k + 2)/k`. -/
theorem KK_low_real {k t : ℕ} (hk : 2 ≤ k) (hkt : k ≤ t) :
    ((t : ℝ) - k + 2) / k ≤ KK k t := by
  rw [KK_eq hk]
  have h := KK_low hk hkt
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [div_le_iff₀ hk0]
  have : ((t + 2 : ℕ) : ℝ) ≤ ((k * (g k t - t) + k : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  linarith

end Cascade
end Simplicial
