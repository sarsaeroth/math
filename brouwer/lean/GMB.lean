import Main

/-!
# Grone–Merris–Bai for split graphs ⇒ split trace inequality ⇒ Brouwer

Kothari–Tudose (arXiv:2606.12197), §4 "Grone–Merris–Bai implies Lemma 3.2", in the
trace form of Lemma 3.3.

* `GMBSplit V` (hypothesis, Bai's theorem restricted to split graphs, NOT proved here): for every
  split graph `H` on `V` and every `t ≤ |V|`, the sum of the `t` largest Laplacian eigenvalues is
  at most `d'_1 + ⋯ + d'_t`, where `d'_i = #{v : deg v ≥ i}` is the conjugate degree sequence.
* `splitTrace_of_GMBSplit : GMBSplit V → SplitTrace V`.
* `brouwer_of_GMBSplit : GMBSplit V → BrouwerIneq V`.
* `brouwer_of_GMB` : the same, quantified over all finite vertex types.

No `sorry`, no axioms beyond Lean's standard three.
-/

open Finset Matrix

namespace Brouwer

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Grone–Merris–Bai for split graphs** on the vertex type `V` (Bai 2011, split case), stated
with Mathlib's antitone Laplacian eigenvalues `eigenvalues₀` and the conjugate degree sequence
`d'_i = #{v : i ≤ deg v}`. -/
def GMBSplit (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (K : Finset V),
    (∀ i ∈ K, ∀ j ∈ K, i ≠ j → H.Adj i j) → (∀ i ∉ K, ∀ j ∉ K, ¬ H.Adj i j) →
    ∀ (t : ℕ) (ht : t ≤ Fintype.card V),
      ∑ i : Fin t, (H.isHermitian_lapMatrix ℝ).eigenvalues₀ (Fin.castLE ht i) ≤
        ∑ i ∈ Icc 1 t, (#(univ.filter (fun v => i ≤ H.degree v)) : ℝ)

/-- `∑_{i=1}^t d'_i = ∑_v min(deg v, t)`. -/
lemma sum_conj_degree (H : SimpleGraph V) [DecidableRel H.Adj] (t : ℕ) :
    ∑ i ∈ Icc 1 t, (#(univ.filter (fun v => i ≤ H.degree v)) : ℝ) =
      ∑ v, ((min (H.degree v) t : ℕ) : ℝ) := by
  simp only [card_filter, Nat.cast_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← Nat.cast_sum, ← card_filter]
  congr 1
  have : (Icc 1 t).filter (fun i => i ≤ H.degree v) = Icc 1 (min (H.degree v) t) := by
    ext i; simp only [mem_filter, mem_Icc]; omega
  rw [this, Nat.card_Icc]; omega

/-- A down-closed set of `Fin n` indices for an antitone sequence: `{i : r < f i}` is an
initial segment. -/
lemma mem_filter_lt_iff {n : ℕ} {f : Fin n → ℝ} (hf : Antitone f) (r : ℝ) (i : Fin n) :
    i ∈ univ.filter (fun j => r < f j) ↔ i.val < #(univ.filter (fun j => r < f j)) := by
  set A := univ.filter (fun j => r < f j)
  constructor
  · intro hi
    have hsub : Iic i ⊆ A := by
      intro j hj
      simp only [A, mem_filter, mem_univ, true_and] at hi ⊢
      exact lt_of_lt_of_le hi (hf (mem_Iic.1 hj))
    have := card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro hi
    by_contra hni
    have hsub : A ⊆ Iio i := by
      intro j hj
      rw [mem_Iio]
      by_contra hij
      apply hni
      simp only [A, mem_filter, mem_univ, true_and] at hj ⊢
      exact lt_of_lt_of_le hj (hf (not_lt.1 hij))
    have := card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

/-- From GMB on a split graph: `∑_i (λ_i - |K|)₊ ≤ E(K, Kᶜ)`. -/
theorem sum_posPart_eigenvalues_le (hGMB : GMBSplit V) (H : SimpleGraph V) [DecidableRel H.Adj]
    (K : Finset V) (hK : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → H.Adj i j)
    (hS : ∀ i ∉ K, ∀ j ∉ K, ¬ H.Adj i j) :
    ∑ j, max ((H.isHermitian_lapMatrix ℝ).eigenvalues j - #K) 0 ≤
      (#((K ×ˢ Kᶜ).filter (fun p => H.Adj p.1 p.2)) : ℝ) := by
  set hL := H.isHermitian_lapMatrix ℝ
  set r : ℝ := (#K : ℝ)
  set f := hL.eigenvalues₀
  set A := univ.filter (fun j => r < f j) with hA
  set t := #A
  have ht : t ≤ Fintype.card V := by
    simpa [t] using card_le_univ A
  -- reindex to `Fin n`
  set e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hre : ∑ j, max (hL.eigenvalues j - r) 0 = ∑ i, max (f i - r) 0 := by
    rw [← e.sum_comp]
    refine sum_congr rfl fun i _ => ?_
    simp [f, e, Matrix.IsHermitian.eigenvalues]
  rw [hre]
  have hpos : ∑ i, max (f i - r) 0 = ∑ i ∈ A, (f i - r) := by
    rw [← sum_filter_add_sum_filter_not univ (fun j => r < f j)]
    have h0 : ∑ i ∈ univ.filter (fun j => ¬ r < f j), max (f i - r) 0 = 0 :=
      sum_eq_zero fun i hi => max_eq_right (by linarith [not_lt.1 (mem_filter.1 hi).2])
    rw [h0, add_zero]
    exact sum_congr rfl fun i hi => max_eq_left (by linarith [(mem_filter.1 hi).2])
  rw [hpos]
  -- the top-`t` sum
  let g : Fin t ↪ Fin (Fintype.card V) := ⟨Fin.castLE ht, Fin.castLE_injective ht⟩
  have hmap : univ.map g = A := by
    ext i
    rw [mem_filter_lt_iff hL.eigenvalues₀_antitone r i]
    simp only [mem_map, mem_univ, true_and, g, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨a, rfl⟩; exact a.isLt
    · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
  have hGM := hGMB H K hK hS t ht
  rw [sum_conj_degree] at hGM
  have htop : ∑ i ∈ A, f i = ∑ i : Fin t, f (Fin.castLE ht i) := by
    rw [← hmap, sum_map]; rfl
  -- `∑_v min(deg v, t) ≤ t |K| + E`
  have hdegS : ∀ v ∉ K, (H.degree v : ℝ) = ∑ u ∈ K, (if H.Adj u v then (1 : ℝ) else 0) := by
    intro v hv
    rw [H.degree_eq_sum_if_adj (R := ℝ), ← sum_add_sum_compl K]
    have : ∑ u ∈ Kᶜ, (if H.Adj v u then (1 : ℝ) else 0) = 0 :=
      sum_eq_zero fun u hu => by simp [hS v hv u (mem_compl.1 hu)]
    rw [this, add_zero]
    exact sum_congr rfl fun u _ => by simp [H.adj_comm]
  have hE : (#((K ×ˢ Kᶜ).filter (fun p => H.Adj p.1 p.2)) : ℝ) =
      ∑ u ∈ K, ∑ v ∈ Kᶜ, (if H.Adj u v then (1 : ℝ) else 0) := by
    rw [card_filter, Nat.cast_sum, sum_product]
    simp
  have hmin : ∑ v, ((min (H.degree v) t : ℕ) : ℝ) ≤
      t * r + (#((K ×ˢ Kᶜ).filter (fun p => H.Adj p.1 p.2)) : ℝ) := by
    rw [← sum_add_sum_compl K, hE, sum_comm]
    have h1 : ∑ v ∈ K, ((min (H.degree v) t : ℕ) : ℝ) ≤ t * r := by
      calc ∑ v ∈ K, ((min (H.degree v) t : ℕ) : ℝ) ≤ ∑ v ∈ K, (t : ℝ) :=
            sum_le_sum fun v _ => by exact_mod_cast min_le_right _ _
        _ = t * r := by rw [sum_const, nsmul_eq_mul, mul_comm]
    have h2 : ∑ v ∈ Kᶜ, ((min (H.degree v) t : ℕ) : ℝ) ≤
        ∑ v ∈ Kᶜ, ∑ u ∈ K, (if H.Adj u v then (1 : ℝ) else 0) :=
      sum_le_sum fun v hv => by
        rw [← hdegS v (mem_compl.1 hv)]; exact_mod_cast min_le_left _ _
    linarith
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, htop]
  have : (#A : ℝ) = t := rfl
  linarith

/-- For any real symmetric idempotent `P` and real symmetric `B = U diag(μ) Uᵀ`,
`tr (P B) ≤ ∑_j (μ_j)₊`. -/
lemma trace_proj_mul_le {P U : Matrix V V ℝ} (hPs : Pᵀ = P) (hPi : P * P = P)
    (hUU : Uᵀ * U = 1) (hUU' : U * Uᵀ = 1) (μ : V → ℝ) :
    (P * (U * diagonal μ * Uᵀ)).trace ≤ ∑ j, max (μ j) 0 := by
  set Q := Uᵀ * P * U with hQ
  have hQs : Qᵀ = Q := by simp [hQ, transpose_mul, hPs, Matrix.mul_assoc]
  have hQi : Q * Q = Q := by
    simp only [hQ, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᵀ, hUU', Matrix.one_mul, ← Matrix.mul_assoc P P, hPi]
  have hdiag : ∀ j, Q j j = ∑ l, Q j l ^ 2 := by
    intro j
    have : (Q * Q) j j = Q j j := by rw [hQi]
    rw [Matrix.mul_apply] at this
    rw [← this]
    refine sum_congr rfl fun l _ => ?_
    have hs : Q l j = Q j l := by
      have : Qᵀ j l = Q j l := by rw [hQs]
      simpa using this
    rw [hs, sq]
  have hQ0 : ∀ j, 0 ≤ Q j j := fun j => by
    rw [hdiag]; exact sum_nonneg fun l _ => sq_nonneg _
  have hQ1 : ∀ j, Q j j ≤ 1 := by
    intro j
    have h1 : Q j j ^ 2 ≤ Q j j := by
      conv_rhs => rw [hdiag]
      exact single_le_sum (f := fun l => Q j l ^ 2) (fun l _ => sq_nonneg _) (mem_univ j)
    nlinarith [hQ0 j]
  have htr : (P * (U * diagonal μ * Uᵀ)).trace = ∑ j, Q j j * μ j := by
    have : P * (U * diagonal μ * Uᵀ) = (P * U * diagonal μ) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, trace_mul_comm]
    have : Uᵀ * (P * U * diagonal μ) = Q * diagonal μ := by
      simp only [hQ, Matrix.mul_assoc]
    rw [this]
    simp [Matrix.trace, mul_diagonal]
  rw [htr]
  refine sum_le_sum fun j _ => ?_
  rcases le_total 0 (μ j) with h | h
  · rw [max_eq_left h]; nlinarith [hQ1 j]
  · rw [max_eq_right h]; nlinarith [hQ0 j]

/-- **GMB for split graphs ⇒ split trace inequality** (KT §4, first implication). -/
theorem splitTrace_of_GMBSplit (hGMB : GMBSplit V) : SplitTrace V := by
  intro H _ K hK hS P hP
  set hL := H.isHermitian_lapMatrix ℝ
  obtain ⟨hUU, hUU', hA⟩ := spectral_real hL
  set U : Matrix V V ℝ := (hL.eigenvectorUnitary : Matrix V V ℝ)
  have hB : H.lapMatrix ℝ - (#K : ℝ) • (1 : Matrix V V ℝ) =
      U * diagonal (fun j => hL.eigenvalues j - #K) * Uᵀ := by
    have hd : diagonal (fun j => hL.eigenvalues j - (#K : ℝ)) =
        diagonal hL.eigenvalues - (#K : ℝ) • (1 : Matrix V V ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [diagonal_apply, one_apply, hij]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU',
      ← hA]
  rw [hB]
  exact (trace_proj_mul_le hP.symm hP.idem hUU hUU' _).trans
    (sum_posPart_eigenvalues_le hGMB H K hK hS)

/-- **GMB for split graphs ⇒ Brouwer's Laplacian conjecture** (on a fixed vertex type). -/
theorem brouwer_of_GMBSplit (hGMB : GMBSplit V) : BrouwerIneq V :=
  brouwer_of_splitTrace (splitTrace_of_GMBSplit hGMB)

/-- **GMB for split graphs ⇒ Brouwer**, quantified over all finite vertex types. -/
theorem brouwer_of_GMB
    (hGMB : ∀ (W : Type) [Fintype W] [DecidableEq W], GMBSplit W) :
    ∀ (W : Type) [Fintype W] [DecidableEq W], BrouwerIneq W :=
  fun W _ _ => brouwer_of_GMBSplit (hGMB W)

end Brouwer

#print axioms Brouwer.brouwer_of_splitTrace
#print axioms Brouwer.brouwer_of_GMB
