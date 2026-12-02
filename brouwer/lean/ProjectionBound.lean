import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Kothari–Tudose, §5: the projection bound

Pure linear algebra behind the Kothari–Tudose proof (arXiv:2606.12197) that Brouwer's
Laplacian conjecture follows from the Grone–Merris–Bai theorem for split graphs.

Throughout, `P : Matrix V V ℝ` is a *centered projection*: `Pᵀ = P`, `P * P = P`, `P *ᵥ 1 = 0`
(`IsCenteredProj`), and `k = trace P`.  We write `gap P i j = P i i + P j j - 2 P i j`
(the paper's `a_ij = ‖P (e_i - e_j)‖²`) and `M i j = gap P i j - 1` for `i ≠ j`.

Main results (nothing is assumed beyond what is stated in each hypothesis):

* `sum_gap_sq` (Lemma 5.2): `∑_{i,j} gap² = 4k(k+1) + ∑_{i,j} (P_ii - P_jj)²`.
* `routing` (Lemma 5.5, sorting-free): if `∑ v = 0` and `∑_{i∈U} v_i ≤ ∑_{i∈U, j∉U} c_ij` for
  every `U`, then `⟪x, v⟫ ≤ ∑_{i,j} c_ij (x_i - x_j)₊` for every `x`.
* `sum_posPart_le_of_cutIneq` (Lemma 5.6): the cut inequality (5.4) for all `U` implies
  `∑_{i≠j} (gap P i j - 1)₊ ≤ k (k+1)`.
* `SplitTrace` (the paper's Lemma 3.3, used here as a hypothesis) and
  `cutIneq_of_splitTrace`: the split trace inequality implies the cut inequality (5.4).
* `sum_posPart_le_of_splitTrace`: SplitTrace ⇒ `∑_{i≠j} (gap P i j - 1)₊ ≤ k (k+1)`.
* `trace_mul_lapMatrix`, `trace_mul_lapMatrix_le_of_splitTrace` (Lemma 5.1 core):
  `tr(P L_G) = ½ ∑_{G.Adj i j} gap P i j ≤ |E(G)| + k(k+1)/2` under SplitTrace.

The only hypothesis is `SplitTrace V`; no axioms, no `sorry`.
-/

open Finset Matrix

namespace Brouwer

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `P` is an orthogonal projection on `ℝ^V` (symmetric, idempotent) with `P 1 = 0`. -/
structure IsCenteredProj (P : Matrix V V ℝ) : Prop where
  symm : Pᵀ = P
  idem : P * P = P
  one : P *ᵥ 1 = 0

/-- `gap P i j = P i i + P j j - 2 P i j = ‖P (e_i - e_j)‖²` (the paper's `a_ij`). -/
def gap (P : Matrix V V ℝ) (i j : V) : ℝ := P i i + P j j - 2 * P i j

/-- **Split trace inequality** (paper's Lemma 3.3), for split graphs on the vertex type `V`:
for every graph `H` on `V` in which `K` is a clique and `Kᶜ` is an independent set, and every
orthogonal projection `P` with `P 1 = 0`, `tr (P (L_H - |K| I)) ≤ E_H(K, Kᶜ)`. -/
def SplitTrace (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (K : Finset V),
    (∀ i ∈ K, ∀ j ∈ K, i ≠ j → H.Adj i j) → (∀ i ∉ K, ∀ j ∉ K, ¬ H.Adj i j) →
    ∀ P : Matrix V V ℝ, IsCenteredProj P →
      (P * (H.lapMatrix ℝ - (#K : ℝ) • (1 : Matrix V V ℝ))).trace ≤
        (#((K ×ˢ Kᶜ).filter (fun p => H.Adj p.1 p.2)) : ℝ)

/-- The cut inequality (5.4) of the paper, for a given `P` and all vertex sets `U`. -/
def CutIneq (P : Matrix V V ℝ) : Prop :=
  ∀ U : Finset V, ∑ i ∈ U, ((Fintype.card V : ℝ) * P i i - P.trace) ≤
    ∑ i ∈ U, ∑ j ∈ Uᶜ, (1 - |gap P i j - 1|)

namespace IsCenteredProj

variable {P : Matrix V V ℝ} (h : IsCenteredProj P)
include h

lemma apply_comm (i j : V) : P j i = P i j := by
  have := congrFun (congrFun h.symm i) j
  simpa using this

lemma row_sum (i : V) : ∑ j, P i j = 0 := by
  have := congrFun h.one i
  simpa [mulVec, dotProduct] using this

lemma col_sum (j : V) : ∑ i, P i j = 0 := by
  rw [show ∑ i, P i j = ∑ i, P j i from sum_congr rfl fun i _ => h.apply_comm j i]
  exact h.row_sum j

lemma sum_sq_row (i : V) : ∑ j, P i j ^ 2 = P i i := by
  have : (P * P) i i = P i i := by rw [h.idem]
  simp only [Matrix.mul_apply] at this
  rw [← this]
  refine sum_congr rfl fun j _ => ?_
  rw [h.apply_comm i j, sq]

lemma gap_comm (i j : V) : gap P j i = gap P i j := by
  unfold gap; rw [h.apply_comm i j]; ring

omit h in
lemma gap_self (i : V) : gap P i i = 0 := by unfold gap; ring

lemma sum_gap_row (i : V) : ∑ j, gap P i j = Fintype.card V * P i i + P.trace := by
  simp only [gap, sum_sub_distrib, sum_add_distrib, ← mul_sum, h.row_sum, sum_const, card_univ,
    nsmul_eq_mul, Matrix.trace, Matrix.diag]
  ring

/-- **Lemma 5.2** (projection identity). -/
theorem sum_gap_sq :
    ∑ i, ∑ j, gap P i j ^ 2 =
      4 * P.trace * (P.trace + 1) + ∑ i, ∑ j, (P i i - P j j) ^ 2 := by
  have h1 : ∑ i, ∑ j, P i i * P j j = P.trace ^ 2 := by
    simp [Matrix.trace, sum_mul_sum, sq]
  have h2 : ∑ i, ∑ j, P i i * P i j = 0 := by
    simp [← mul_sum, h.row_sum]
  have h3 : ∑ i, ∑ j, P j j * P i j = 0 := by
    rw [sum_comm]; simp [← mul_sum, h.col_sum]
  have h4 : ∑ i, ∑ j, P i j ^ 2 = P.trace := by
    simp [Matrix.trace, h.sum_sq_row]
  have e : ∑ i, ∑ j, gap P i j ^ 2 =
      ∑ i, ∑ j, (P i i - P j j) ^ 2 + 4 * ∑ i, ∑ j, P i i * P j j
        - 4 * ∑ i, ∑ j, P i i * P i j - 4 * ∑ i, ∑ j, P j j * P i j
        + 4 * ∑ i, ∑ j, P i j ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold gap; ring
  rw [e, h1, h2, h3, h4]; ring

end IsCenteredProj

/-! ### The routing inequality (Lemma 5.5), without sorting -/

lemma routing_nonneg (v : V → ℝ) (c : V → V → ℝ)
    (hcut : ∀ U : Finset V, ∑ i ∈ U, v i ≤ ∑ i ∈ U, ∑ j ∈ Uᶜ, c i j) :
    ∀ N : ℕ, ∀ y : V → ℝ, (∀ i, 0 ≤ y i) → #(univ.filter (fun i => 0 < y i)) ≤ N →
      ∑ i, y i * v i ≤ ∑ i, ∑ j, c i j * max (y i - y j) 0 := by
  intro N
  induction N with
  | zero =>
    intro y hy hcard
    have hy0 : ∀ i, y i = 0 := by
      intro i
      by_contra hne
      have hi : i ∈ univ.filter (fun i => 0 < y i) := by
        simpa using lt_of_le_of_ne (hy i) (Ne.symm hne)
      rw [Nat.le_zero, card_eq_zero] at hcard
      simp [hcard] at hi
    simp [hy0]
  | succ N ih =>
    intro y hy hcard
    set U := univ.filter (fun i => 0 < y i) with hU
    have hmem : ∀ i, i ∈ U ↔ 0 < y i := by intro i; simp [hU]
    have hzero : ∀ i, i ∉ U → y i = 0 := fun i hi =>
      le_antisymm (not_lt.1 (fun h => hi ((hmem i).2 h))) (hy i)
    rcases U.eq_empty_or_nonempty with hUe | hUne
    · have hy0 : ∀ i, y i = 0 := fun i => hzero i (by rw [hUe]; simp)
      simp [hy0]
    · obtain ⟨i0, hi0U, hi0⟩ := U.exists_mem_eq_inf' hUne y
      set μ := U.inf' hUne y with hμ
      have hμpos : 0 < μ := by rw [hi0]; exact (hmem i0).1 hi0U
      have hμle : ∀ i ∈ U, μ ≤ y i := fun i hi => Finset.inf'_le _ hi
      set y' : V → ℝ := fun i => if i ∈ U then y i - μ else 0 with hy'
      have hy'nn : ∀ i, 0 ≤ y' i := by
        intro i
        simp only [hy']
        split_ifs with h
        · linarith [hμle i h]
        · exact le_rfl
      have hsub : univ.filter (fun i => 0 < y' i) ⊆ U.erase i0 := by
        intro i hi
        simp only [mem_filter, mem_univ, true_and, hy'] at hi
        split_ifs at hi with h
        · rw [mem_erase]
          refine ⟨?_, h⟩
          rintro rfl
          linarith
        · exact absurd hi (lt_irrefl 0)
      have hcard' : #(univ.filter (fun i => 0 < y' i)) ≤ N := by
        have := card_le_card hsub
        rw [card_erase_of_mem hi0U] at this
        omega
      have IH := ih y' hy'nn hcard'
      have hdecomp : ∀ i, y i = y' i + (if i ∈ U then μ else 0) := by
        intro i
        simp only [hy']
        split_ifs with h
        · ring
        · simp [hzero i h]
      have hmax : ∀ i j, max (y i - y j) 0 =
          max (y' i - y' j) 0 + (if i ∈ U then (if j ∈ Uᶜ then μ else 0) else 0) := by
        intro i j
        simp only [hy', mem_compl]
        by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
        · simp only [hi, hj, if_true, not_true_eq_false, if_false, add_zero]
          congr 1; ring
        · simp only [hi, hj, if_true, not_false_eq_true, if_false, hzero j hj, sub_zero]
          have := hμle i hi
          rw [max_eq_left (by linarith), max_eq_left (by linarith)]
          ring
        · simp only [hi, hj, if_true, if_false, hzero i hi, zero_sub, add_zero]
          have := hμle j hj
          rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        · simp [hi, hj, hzero i hi, hzero j hj]
      have hcutsum : ∑ i, ∑ j, c i j * (if i ∈ U then (if j ∈ Uᶜ then μ else 0) else 0) =
          μ * ∑ i ∈ U, ∑ j ∈ Uᶜ, c i j := by
        have hrow : ∀ i, ∑ j, c i j * (if i ∈ U then (if j ∈ Uᶜ then μ else 0) else 0) =
            if i ∈ U then μ * ∑ j ∈ Uᶜ, c i j else 0 := by
          intro i
          by_cases hi : i ∈ U
          · rw [if_pos hi]
            simp only [hi, if_true, mul_ite, mul_zero]
            rw [sum_ite_mem, univ_inter, mul_sum]
            exact sum_congr rfl fun j _ => mul_comm _ _
          · simp [hi]
        simp_rw [hrow]
        rw [sum_ite_mem, univ_inter, mul_sum]
      calc ∑ i, y i * v i = ∑ i, y' i * v i + μ * ∑ i ∈ U, v i := by
            simp_rw [hdecomp, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_mem,
              univ_inter, mul_sum]
        _ ≤ ∑ i, ∑ j, c i j * max (y' i - y' j) 0 + μ * ∑ i ∈ U, ∑ j ∈ Uᶜ, c i j :=
            add_le_add IH (mul_le_mul_of_nonneg_left (hcut U) hμpos.le)
        _ = ∑ i, ∑ j, c i j * max (y i - y j) 0 := by
            rw [← hcutsum]
            simp only [hmax, mul_add, sum_add_distrib]

/-- **Routing inequality** (Lemma 5.5, one-sided, sorting-free form). -/
theorem routing (v : V → ℝ) (c : V → V → ℝ) (hsum : ∑ i, v i = 0)
    (hcut : ∀ U : Finset V, ∑ i ∈ U, v i ≤ ∑ i ∈ U, ∑ j ∈ Uᶜ, c i j) (x : V → ℝ) :
    ∑ i, x i * v i ≤ ∑ i, ∑ j, c i j * max (x i - x j) 0 := by
  set m := ∑ i, |x i|
  have hy : ∀ i, 0 ≤ x i + m := by
    intro i
    have : |x i| ≤ m := single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _)
      (mem_univ i)
    linarith [neg_abs_le (x i)]
  have := routing_nonneg v c hcut _ (fun i => x i + m) hy le_rfl
  have e1 : ∑ i, (x i + m) * v i = ∑ i, x i * v i := by
    simp [add_mul, sum_add_distrib, ← mul_sum, hsum]
  rw [e1] at this
  simpa using this

lemma sum_sub_sq_of_sum_eq_zero (v : V → ℝ) (hsum : ∑ i, v i = 0) :
    ∑ i, ∑ j, (v i - v j) ^ 2 = 2 * Fintype.card V * ∑ i, v i ^ 2 := by
  have e : ∀ i j, (v i - v j) ^ 2 = v i ^ 2 + v j ^ 2 - 2 * (v i * v j) := by
    intro i j; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hsum, sum_const,
    card_univ, nsmul_eq_mul]
  ring

/-- Lemma 5.3 in squared form: the routing inequality plus Cauchy–Schwarz. -/
theorem two_mul_sum_sq_le (v : V → ℝ) (c : V → V → ℝ) (hc : ∀ i j, c j i = c i j)
    (hsum : ∑ i, v i = 0)
    (hcut : ∀ U : Finset V, ∑ i ∈ U, v i ≤ ∑ i ∈ U, ∑ j ∈ Uᶜ, c i j) :
    2 * ∑ i, v i ^ 2 ≤ Fintype.card V * ∑ i, ∑ j, c i j ^ 2 := by
  set S := ∑ i, ∑ j, c i j * max (v i - v j) 0 with hS
  have hR : ∑ i, v i ^ 2 ≤ S := by
    have := routing v c hsum hcut v
    simpa [sq] using this
  have h2S : 2 * S = ∑ i, ∑ j, c i j * |v i - v j| := by
    have hswap : S = ∑ i, ∑ j, c i j * max (-(v i - v j)) 0 := by
      rw [hS, sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [hc, neg_sub]
    rw [two_mul]
    nth_rewrite 1 [hS]
    rw [hswap, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_add, max_zero_add_max_neg_zero_eq_abs_self]
  have hCS : (∑ i, ∑ j, c i j * |v i - v j|) ^ 2 ≤
      (∑ i, ∑ j, c i j ^ 2) * ∑ i, ∑ j, (v i - v j) ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq (univ : Finset (V × V)) (fun p => c p.1 p.2)
      (fun p => |v p.1 - v p.2|)
    simp only [sq_abs] at this
    simpa only [← univ_product_univ, sum_product] using this
  rw [sum_sub_sq_of_sum_eq_zero v hsum, ← h2S] at hCS
  set A := ∑ i, v i ^ 2
  set B := ∑ i, ∑ j, c i j ^ 2
  have hA : 0 ≤ A := sum_nonneg fun i _ => sq_nonneg _
  have hB : 0 ≤ B := sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  rcases hA.eq_or_lt with hA0 | hApos
  · rw [← hA0]; nlinarith
  · have hAS : A ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hA hR 2
    have : A * (2 * A) ≤ A * (Fintype.card V * B) := by nlinarith
    exact le_of_mul_le_mul_left this hApos

/-- **Lemma 5.6** from the cut inequality (5.4):
`∑_{i ≠ j} (P_ii + P_jj - 2 P_ij - 1)₊ ≤ k (k+1)`. -/
theorem sum_posPart_le_of_cutIneq {P : Matrix V V ℝ} (h : IsCenteredProj P)
    (hcut : CutIneq P) :
    ∑ i, ∑ j, (if i = j then 0 else max (gap P i j - 1) 0) ≤ P.trace * (P.trace + 1) := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set k := P.trace with hk
  set v : V → ℝ := fun i => n * P i i - k with hv
  set c : V → V → ℝ := fun i j => if i = j then 0 else 1 - |gap P i j - 1| with hc
  have hcsymm : ∀ i j, c j i = c i j := by
    intro i j; simp only [hc, h.gap_comm, eq_comm]
  have hsum : ∑ i, v i = 0 := by
    simp [hv, sum_sub_distrib, ← mul_sum, hk, Matrix.trace, hn]
  have hcut' : ∀ U : Finset V, ∑ i ∈ U, v i ≤ ∑ i ∈ U, ∑ j ∈ Uᶜ, c i j := by
    intro U
    refine (hcut U).trans_eq (sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_)
    have : i ≠ j := by rintro rfl; simp [hi] at hj
    simp [hc, this]
  have hmain := two_mul_sum_sq_le v c hcsymm hsum hcut'
  -- `∑ (P_ii - P_jj)² · n² = 2 n ∑ v²`
  have hD : n ^ 2 * ∑ i, ∑ j, (P i i - P j j) ^ 2 = 2 * n * ∑ i, v i ^ 2 := by
    rw [← sum_sub_sq_of_sum_eq_zero v hsum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [hv]; ring
  -- pointwise: `4 (a - 1)₊ = a² - c²`
  have hpt : ∀ i j, 4 * (if i = j then 0 else max (gap P i j - 1) 0) = gap P i j ^ 2 - c i j ^ 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [hc, IsCenteredProj.gap_self]
    · simp only [hc, hij, if_false]
      rcases le_total 0 (gap P i j - 1) with h0 | h0
      · rw [max_eq_left h0, abs_of_nonneg h0]; ring
      · rw [max_eq_right h0, abs_of_nonpos h0]; ring
  have hsum4 : 4 * ∑ i, ∑ j, (if i = j then 0 else max (gap P i j - 1) 0) =
      ∑ i, ∑ j, gap P i j ^ 2 - ∑ i, ∑ j, c i j ^ 2 := by
    simp only [mul_sum, hpt, sum_sub_distrib]
  rw [h.sum_gap_sq] at hsum4
  -- conclude
  rcases (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ Fintype.card V).eq_or_lt with h0 | hpos
  · -- empty vertex type
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by exact_mod_cast h0.symm)
    simp [hk, Matrix.trace]
  · rw [← hn] at hpos
    have hDle : ∑ i, ∑ j, (P i i - P j j) ^ 2 ≤ ∑ i, ∑ j, c i j ^ 2 := by
      have : n * (n * ∑ i, ∑ j, (P i i - P j j) ^ 2) ≤ n * (n * ∑ i, ∑ j, c i j ^ 2) := by
        nlinarith
      exact le_of_mul_le_mul_left (le_of_mul_le_mul_left this hpos) hpos
    nlinarith

/-! ### Graph traces and SplitTrace ⇒ (5.4) ⇒ Lemma 5.6 / Lemma 5.1 core -/

/-- `tr (P L_H) = ½ ∑_{H.Adj i j} (P_ii + P_jj - 2 P_ij)` for symmetric `P`. -/
theorem trace_mul_lapMatrix {P : Matrix V V ℝ} (hP : ∀ i j, P j i = P i j)
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    (P * H.lapMatrix ℝ).trace = (∑ i, ∑ j, if H.Adj i j then gap P i j else 0) / 2 := by
  have h1 : (P * H.lapMatrix ℝ).trace = ∑ i, ∑ j, if H.Adj i j then P i i - P i j else 0 := by
    have e : ∀ i j, P i j * H.lapMatrix ℝ j i =
        (if j = i then P i i * H.degree i else 0) - (if H.Adj i j then P i j else 0) := by
      intro i j
      by_cases hji : j = i
      · subst hji; simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
      · have hc : H.Adj j i ↔ H.Adj i j := H.adj_comm j i
        simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
          Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, hji, ↓reduceIte, hc]
        split_ifs <;> ring
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, e, sum_sub_distrib, sum_ite_eq',
      mem_univ, ↓reduceIte]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [H.degree_eq_sum_if_adj (R := ℝ) i, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have h2 : (P * H.lapMatrix ℝ).trace = ∑ i, ∑ j, if H.Adj i j then P j j - P i j else 0 := by
    rw [h1, sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hij : H.Adj i j
    · simp [hij, hij.symm, hP i j]
    · have : ¬ H.Adj j i := fun h => hij h.symm
      simp [hij, this]
  have h3 : ∑ i, ∑ j, (if H.Adj i j then gap P i j else 0) =
      (∑ i, ∑ j, if H.Adj i j then P i i - P i j else 0) +
        ∑ i, ∑ j, if H.Adj i j then P j j - P i j else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold gap
    split_ifs <;> ring
  rw [h3, ← h1, ← h2]; ring

/-- **SplitTrace ⇒ cut inequality (5.4)**, via the split graph `G_U` with clique `U`,
independent set `Uᶜ` and cut edges `{ij : i ∈ U, j ∉ U, M_ij ≥ 0}`. -/
theorem cutIneq_of_splitTrace (hST : SplitTrace V) {P : Matrix V V ℝ} (h : IsCenteredProj P) :
    CutIneq P := by
  classical
  intro U
  set r : V → V → Prop := fun i j => i ∈ U ∧ (j ∈ U ∨ 0 ≤ gap P i j - 1) with hr
  set H : SimpleGraph V := SimpleGraph.fromRel r with hH
  have hadj : ∀ i j, H.Adj i j ↔ i ≠ j ∧ (r i j ∨ r j i) := fun i j =>
    SimpleGraph.fromRel_adj _ _ _
  have hclq : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → H.Adj i j := fun i hi j hj hij =>
    (hadj i j).2 ⟨hij, Or.inl ⟨hi, Or.inl hj⟩⟩
  have hind : ∀ i ∉ U, ∀ j ∉ U, ¬ H.Adj i j := by
    intro i hi j hj ha
    rw [hadj] at ha
    rcases ha.2 with h' | h'
    · exact hi h'.1
    · exact hj h'.1
  -- adjacency on the four blocks
  have hUU : ∀ i ∈ U, ∀ j ∈ U, (if H.Adj i j then gap P i j else 0) = gap P i j := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij; simp [IsCenteredProj.gap_self]
    · simp [hclq i hi j hj hij]
  have hUUc : ∀ i ∈ U, ∀ j ∈ Uᶜ, (H.Adj i j ↔ 0 ≤ gap P i j - 1) := by
    intro i hi j hj
    rw [mem_compl] at hj
    have hij : i ≠ j := by rintro rfl; exact hj hi
    rw [hadj]
    simp only [hr]
    constructor
    · rintro ⟨-, ⟨-, h1 | h1⟩ | ⟨h1, -⟩⟩
      · exact absurd h1 hj
      · exact h1
      · exact absurd h1 hj
    · intro h1; exact ⟨hij, Or.inl ⟨hi, Or.inr h1⟩⟩
  have hUcU : ∀ i ∈ Uᶜ, ∀ j ∈ U, (H.Adj i j ↔ 0 ≤ gap P j i - 1) := by
    intro i hi j hj
    rw [H.adj_comm]
    exact hUUc j hj i hi
  have hUcUc : ∀ i ∈ Uᶜ, ∀ j ∈ Uᶜ, ¬ H.Adj i j := fun i hi j hj =>
    hind i (mem_compl.1 hi) j (mem_compl.1 hj)
  set F : V → V → ℝ := fun i j => if H.Adj i j then gap P i j else 0 with hF
  set W : V → V → ℝ := fun i j => if 0 ≤ gap P i j - 1 then gap P i j else 0 with hW
  have hblock : ∑ i, ∑ j, F i j =
      ∑ i ∈ U, ∑ j ∈ U, gap P i j + 2 * ∑ i ∈ U, ∑ j ∈ Uᶜ, W i j := by
    rw [← sum_add_sum_compl U]
    have hr1 : ∀ i, ∑ j, F i j = ∑ j ∈ U, F i j + ∑ j ∈ Uᶜ, F i j := fun i =>
      (sum_add_sum_compl U _).symm
    simp only [hr1, sum_add_distrib]
    have b1 : ∑ i ∈ U, ∑ j ∈ U, F i j = ∑ i ∈ U, ∑ j ∈ U, gap P i j :=
      sum_congr rfl fun i hi => sum_congr rfl fun j hj => hUU i hi j hj
    have b2 : ∑ i ∈ U, ∑ j ∈ Uᶜ, F i j = ∑ i ∈ U, ∑ j ∈ Uᶜ, W i j :=
      sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
        simp only [hF, hW]
        by_cases h0 : 0 ≤ gap P i j - 1
        · simp [h0, (hUUc i hi j hj).2 h0]
        · have : ¬ H.Adj i j := fun ha => h0 ((hUUc i hi j hj).1 ha)
          simp [h0, this]
    have b3 : ∑ i ∈ Uᶜ, ∑ j ∈ U, F i j = ∑ i ∈ U, ∑ j ∈ Uᶜ, W i j := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      simp only [hF, hW]
      by_cases h0 : 0 ≤ gap P i j - 1
      · simp [h0, (hUcU j hj i hi).2 h0, h.gap_comm]
      · have : ¬ H.Adj j i := fun ha => h0 ((hUcU j hj i hi).1 ha)
        simp [h0, this]
    have b4 : ∑ i ∈ Uᶜ, ∑ j ∈ Uᶜ, F i j = 0 :=
      sum_eq_zero fun i hi => sum_eq_zero fun j hj => by simp [hF, hUcUc i hi j hj]
    rw [b1, b2, b3, b4]; ring
  -- the cut count
  have hE : (#((U ×ˢ Uᶜ).filter (fun p => H.Adj p.1 p.2)) : ℝ) =
      ∑ i ∈ U, ∑ j ∈ Uᶜ, (if 0 ≤ gap P i j - 1 then (1 : ℝ) else 0) := by
    rw [card_filter, Nat.cast_sum, sum_product]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    by_cases h0 : 0 ≤ gap P i j - 1
    · simp [h0, (hUUc i hi j hj).2 h0]
    · have : ¬ H.Adj i j := fun ha => h0 ((hUUc i hi j hj).1 ha)
      simp [h0, this]
  have hT := hST H U hclq hind P h
  rw [Matrix.mul_sub, trace_sub, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul,
    trace_mul_lapMatrix h.apply_comm H, hE] at hT
  change (∑ i, ∑ j, F i j) / 2 - _ ≤ _ at hT
  rw [hblock] at hT
  -- pointwise identity on the cut block
  have hpt : ∑ i ∈ U, ∑ j ∈ Uᶜ, gap P i j =
      ∑ i ∈ U, ∑ j ∈ Uᶜ, (1 - |gap P i j - 1|) + 2 * ∑ i ∈ U, ∑ j ∈ Uᶜ, W i j
        - 2 * ∑ i ∈ U, ∑ j ∈ Uᶜ, (if 0 ≤ gap P i j - 1 then (1 : ℝ) else 0) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [hW]
    by_cases h0 : 0 ≤ gap P i j - 1
    · simp only [h0, if_true, abs_of_nonneg h0]; ring
    · simp only [h0, if_false, abs_of_neg (not_le.1 h0)]; ring
  -- the left-hand side via row sums of `gap`
  have hlhs : ∑ i ∈ U, ((Fintype.card V : ℝ) * P i i - P.trace) =
      ∑ i ∈ U, ∑ j ∈ U, gap P i j + ∑ i ∈ U, ∑ j ∈ Uᶜ, gap P i j - 2 * (#U * P.trace) := by
    have : ∀ i, (Fintype.card V : ℝ) * P i i - P.trace =
        (∑ j ∈ U, gap P i j + ∑ j ∈ Uᶜ, gap P i j) - 2 * P.trace := by
      intro i
      rw [sum_add_sum_compl, h.sum_gap_row]; ring
    simp only [this, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
    ring
  rw [hlhs]
  linarith

/-- **Lemma 5.6 under SplitTrace**: `∑_{i ≠ j} (P_ii + P_jj - 2 P_ij - 1)₊ ≤ k (k+1)`. -/
theorem sum_posPart_le_of_splitTrace (hST : SplitTrace V) {P : Matrix V V ℝ}
    (h : IsCenteredProj P) :
    ∑ i, ∑ j, (if i = j then 0 else max (gap P i j - 1) 0) ≤ P.trace * (P.trace + 1) :=
  sum_posPart_le_of_cutIneq h (cutIneq_of_splitTrace hST h)

/-- **Lemma 5.1 core under SplitTrace**: for every centered projection `P` of trace `k`,
`tr (P L_G) ≤ |E(G)| + k (k+1) / 2`. -/
theorem trace_mul_lapMatrix_le_of_splitTrace (hST : SplitTrace V) {P : Matrix V V ℝ}
    (h : IsCenteredProj P) (G : SimpleGraph V) [DecidableRel G.Adj] :
    (P * G.lapMatrix ℝ).trace ≤ #G.edgeFinset + P.trace * (P.trace + 1) / 2 := by
  have hf := sum_posPart_le_of_splitTrace hST h
  rw [trace_mul_lapMatrix h.apply_comm G]
  have hdeg : ∑ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) = 2 * #G.edgeFinset := by
    simp_rw [← G.degree_eq_sum_if_adj (R := ℝ)]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hpt : ∀ i j, (if G.Adj i j then gap P i j else 0) ≤
      (if G.Adj i j then (1 : ℝ) else 0) + (if i = j then 0 else max (gap P i j - 1) 0) := by
    intro i j
    by_cases hij : G.Adj i j
    · have : i ≠ j := G.ne_of_adj hij
      simp only [hij, this, if_true, if_false]
      linarith [le_max_left (gap P i j - 1) 0]
    · simp only [hij, if_false, zero_add]
      split_ifs
      · exact le_rfl
      · exact le_max_right _ _
  have := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => hpt i j
  simp only [sum_add_distrib] at this
  linarith

end Brouwer
