import WeightedBrouwer

/-!
# Arbitrary weights and the equality case of weighted Brouwer

Formalization of §"Arbitrary weights and the equality case" of `brower/paper/riccati_brouwer.tex`
(details in `brower/directions/07_equality_cases.md`). `λ₁ ≥ ⋯ ≥ λ_n` are Mathlib's
`eigenvalues₀` of `lap W`, and `m_W = ½ ∑_{u,v} W u v`.

* `weighted_brouwer_any` (Theorem `thm:anyw`): for symmetric `W ≥ 0` with zero diagonal (no upper
  bound on the weights) and `k ≤ n`, there is a set `s` of at most `C(k+1, 2)` unordered pairs
  with `λ₁ + ⋯ + λ_k ≤ m_W + ∑_{e ∈ s} w_e`; equivalently (`weighted_brouwer_any_topSum`)
  `λ₁ + ⋯ + λ_k ≤ m_W + top_{C(k+1,2)}(w)`.
* `deficit_ge` (Theorem `thm:eq`, inequality): for a centered projection `P` of trace `k`,
  `¼ ∑_{i,j} (1 - |a_ij - 1| - |P_ii - P_jj|)² ≤ k (k+1) - ∑_{i ≠ j} (a_ij - 1)₊`
  (the `i,j` double sum is twice the paper's `i < j` sum; diagonal terms vanish).
  `cd_of_deficit_eq_zero`: `Δ_P = 0` forces `1 - |a_ij - 1| = |P_ii - P_jj|` and `a_ij ≠ 1`.
* `chain_of_cd` (Theorem `thm:eq`, `Δ_P = 0 ⇒` chain, graph part, by peeling `peel`): a centered
  projection of trace `k` with `c = δ` determines a `k`-chain (`IsChain`) whose graph is
  `{ij : a_ij > 1}`.
* `IsChain.exists_proj` (Lemma `lem:chain`(b)–(d)): a `k`-chain carries a centered rank-`k`
  projection `P` with `½ ∑_{ij ∈ Γ} a_ij = e(Γ) + k(k+1)/2`.
* `trace_mul_le_sum_eigenvalues₀`: Ky Fan, `tr (Q A) ≤ λ₁ + ⋯ + λ_k` for a rank-`k` projection.
* Corollary `cor:eq`, for weights in `[0,1]` and `k ≤ n`:
  `weighted_brouwer_eq_zero_one` (equality forces `W ∈ {0,1}`),
  `weighted_brouwer_eq_chain` (necessity), `weighted_brouwer_eq_of_chain` (sufficiency) and
  `weighted_brouwer_eq_iff`: `λ₁ + ⋯ + λ_k = m_W + k(k+1)/2` iff `W` is the 0/1 adjacency matrix
  of the graph of a `k`-chain.

Not formalized: Lemma `lem:chain`(a) (chain graphs = threshold graphs with clique number `k+1`),
the matrix identity `P = P_Γ`, the spectral statements of `lem:chain`(c) and `cor:eq`
(`λ_k ≥ k+1 > k ≥ λ_{k+1}`, `λ_t = deg v_t + 1`), the equality case `c·K_{k+1}` of `thm:anyw`,
and Proposition `prop:eqmain`.
-/

open Finset Matrix

namespace Brouwer.Weighted

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Nonnegative weights -/

/-- A symmetric, nonnegative weight matrix with zero diagonal (no upper bound). -/
structure IsNNWeight (W : Matrix V V ℝ) : Prop where
  symm : ∀ u v, W v u = W u v
  diag : ∀ v, W v v = 0
  nonneg : ∀ u v, 0 ≤ W u v

lemma IsWeight.isNNWeight {W : Matrix V V ℝ} (hW : IsWeight W) : IsNNWeight W :=
  ⟨hW.symm, hW.diag, hW.nonneg⟩

lemma IsNNWeight.isHermitian {W : Matrix V V ℝ} (hW : IsNNWeight W) : (lap W).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial]
  ext u v
  rw [transpose_apply, lap_apply, lap_apply, hW.symm u v]
  by_cases h : u = v
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma lap_mulVec_one (W : Matrix V V ℝ) : lap W *ᵥ (1 : V → ℝ) = 0 := by
  funext u
  rw [lap_mulVec_apply]
  simp

/-- Weight of an unordered pair `s(u,v)`: `(W u v + W v u) / 2` (`= W u v` for symmetric `W`). -/
noncomputable def edgeWt (W : Matrix V V ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => (W u v + W v u) / 2, fun u v => by ring⟩

@[simp] lemma edgeWt_mk (W : Matrix V V ℝ) (u v : V) : edgeWt W s(u, v) = (W u v + W v u) / 2 :=
  rfl

/-- `top_T(w)`: the largest total weight of at most `T` unordered pairs. -/
noncomputable def topSum (W : Matrix V V ℝ) (T : ℕ) : ℝ :=
  ((univ : Finset (Finset (Sym2 V))).filter (fun s => #s ≤ T)).sup' ⟨∅, by simp⟩
    (fun s => ∑ e ∈ s, edgeWt W e)

/-! ### Projection facts -/

/-- `gap Q i j = ∑_l (Q_il - Q_jl)²` for a symmetric idempotent `Q`. -/
lemma gap_eq_sum_sq {Q : Matrix V V ℝ} (hs : ∀ i j, Q j i = Q i j) (hi : Q * Q = Q) (i j : V) :
    gap Q i j = ∑ l, (Q i l - Q j l) ^ 2 := by
  have hQ : ∀ a b, ∑ l, Q a l * Q b l = Q a b := by
    intro a b
    have := congrFun (congrFun hi a) b
    rw [Matrix.mul_apply] at this
    rw [← this]
    exact sum_congr rfl fun l _ => by rw [hs l b]
  have e : ∀ l, (Q i l - Q j l) ^ 2 = Q i l * Q i l + Q j l * Q j l - 2 * (Q i l * Q j l) := by
    intro l; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hQ]
  unfold gap; ring

lemma gap_nonneg_of {Q : Matrix V V ℝ} (hs : ∀ i j, Q j i = Q i j) (hi : Q * Q = Q) (i j : V) :
    0 ≤ gap Q i j := by
  rw [gap_eq_sum_sq hs hi]; exact sum_nonneg fun _ _ => sq_nonneg _

/-- `a_ij = ‖P(e_i - e_j)‖² ≤ ‖e_i - e_j‖² = 2`. -/
lemma gap_le_two {P : Matrix V V ℝ} (h : IsCenteredProj P) (i j : V) : gap P i j ≤ 2 := by
  by_cases hij : i = j
  · subst hij; rw [IsCenteredProj.gap_self]; norm_num
  set Q : Matrix V V ℝ := 1 - P
  have hs : ∀ a b, Q b a = Q a b := by
    intro a b
    simp only [Q, Matrix.sub_apply, Matrix.one_apply, h.apply_comm a b, eq_comm]
  have hi : Q * Q = Q := by
    simp only [Q]
    rw [sub_mul, one_mul, mul_sub, mul_one, h.idem, sub_self, sub_zero]
  have := gap_nonneg_of hs hi i j
  simp only [gap, Q, Matrix.sub_apply, Matrix.one_apply, hij, if_true, if_false] at this
  unfold gap
  linarith

/-- Diagonal entries of a centered projection lie in `[0,1)`. -/
lemma diag_mem_Ico {P : Matrix V V ℝ} (h : IsCenteredProj P) (i : V) : 0 ≤ P i i ∧ P i i < 1 := by
  have hs := h.sum_sq_row i
  have h0 : 0 ≤ P i i := hs ▸ sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨h0, ?_⟩
  by_contra hge
  push_neg at hge
  have hsplit := (add_sum_erase univ (fun j => P i j ^ 2) (mem_univ i))
  rw [hs] at hsplit
  have hrest : ∑ j ∈ univ.erase i, P i j ^ 2 ≤ 0 := by nlinarith
  have hz : ∀ j ∈ univ.erase i, P i j = 0 := by
    intro j hj
    have := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (P i j))).1
      (le_antisymm hrest (sum_nonneg fun _ _ => sq_nonneg _)) j hj
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have hrow := h.row_sum i
  rw [← add_sum_erase univ (fun j => P i j) (mem_univ i), sum_eq_zero hz] at hrow
  linarith

/-- A sum of eigenvalues of a symmetric `A` with `A 1 = 0` over an index set `S` is at most
`tr (P A)` for a centered projection `P` of rank `t ≤ |S|` (the positive part of the spectral
projection on `S`). -/
lemma exists_centered_proj {A : Matrix V V ℝ} (hA : A.IsHermitian) (h1 : A *ᵥ (1 : V → ℝ) = 0)
    (S : Finset V) :
    ∃ P : Matrix V V ℝ, IsCenteredProj P ∧ ∃ t : ℕ, t ≤ #S ∧ P.trace = t ∧
      ∑ j ∈ S, hA.eigenvalues j ≤ (P * A).trace := by
  obtain ⟨hUU, -, hA'⟩ := spectral_real hA
  set U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  set ev := hA.eigenvalues
  set T := S.filter (fun j => 0 < ev j) with hT
  set d : V → ℝ := fun j => if j ∈ T then (1 : ℝ) else 0 with hd
  obtain ⟨hPs, hPi, hPt⟩ := proj_of_orthogonal hUU T
  set P := U * diagonal d * Uᵀ with hP
  have hUL : Uᵀ * A = diagonal ev * Uᵀ := by
    conv_lhs => rw [hA']
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hP1 : P *ᵥ 1 = 0 := by
    have hw : ∀ j, ev j * (Uᵀ *ᵥ 1) j = 0 := by
      intro j
      have := congrFun (congrArg (fun X => X *ᵥ (1 : V → ℝ)) hUL) j
      simp only [← mulVec_mulVec, h1, mulVec_zero, Pi.zero_apply, mulVec_diagonal] at this
      exact this.symm
    have hdw : diagonal d *ᵥ (Uᵀ *ᵥ 1) = 0 := by
      funext j
      rw [mulVec_diagonal, Pi.zero_apply]
      simp only [hd]
      split_ifs with hj
      · have hpos : 0 < ev j := (mem_filter.1 hj).2
        have := hw j
        rw [one_mul]
        exact (mul_eq_zero.1 this).resolve_left hpos.ne'
      · simp
    rw [hP, ← mulVec_mulVec, ← mulVec_mulVec, hdw, mulVec_zero]
  have hcp : IsCenteredProj P := ⟨hPs, hPi, hP1⟩
  have htrPA : (P * A).trace = ∑ j ∈ T, ev j := by
    conv_lhs => rw [hP, hA']
    have : U * diagonal d * Uᵀ * (U * diagonal ev * Uᵀ) = U * (diagonal d * diagonal ev) * Uᵀ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ U, hUU, Matrix.one_mul]
    rw [this, trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, diagonal_mul_diagonal,
      trace_diagonal]
    simp only [hd, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  refine ⟨P, hcp, #T, card_filter_le _ _, hPt, ?_⟩
  rw [htrPA]
  rw [← sum_filter_add_sum_filter_not S (fun j => 0 < ev j)]
  have : ∑ j ∈ S.filter (fun j => ¬ 0 < ev j), ev j ≤ 0 :=
    sum_nonpos fun j hj => not_lt.1 (mem_filter.1 hj).2
  linarith

/-- The same, for the `k` largest eigenvalues `eigenvalues₀`. -/
lemma exists_centered_proj₀ {A : Matrix V V ℝ} (hA : A.IsHermitian) (h1 : A *ᵥ (1 : V → ℝ) = 0)
    (k : ℕ) (hk : k ≤ Fintype.card V) :
    ∃ P : Matrix V V ℝ, IsCenteredProj P ∧ ∃ t : ℕ, t ≤ k ∧ P.trace = t ∧
      ∑ i : Fin k, hA.eigenvalues₀ (Fin.castLE hk i) ≤ (P * A).trace := by
  set e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let f : Fin k ↪ V := ⟨fun i => e (Fin.castLE hk i),
    fun a b hab => Fin.castLE_injective hk (e.injective hab)⟩
  obtain ⟨P, hP, t, ht, hPt, hle⟩ := exists_centered_proj hA h1 (univ.map f)
  rw [card_map, card_univ, Fintype.card_fin] at ht
  rw [sum_map] at hle
  have hev : ∀ i : Fin k, hA.eigenvalues (f i) = hA.eigenvalues₀ (Fin.castLE hk i) := by
    intro i
    simp only [Matrix.IsHermitian.eigenvalues]
    show hA.eigenvalues₀ (e.symm (e (Fin.castLE hk i))) = _
    rw [e.symm_apply_apply]
  simp only [hev] at hle
  exact ⟨P, hP, t, ht, hPt, hle⟩

/-! ### Fractional knapsack and unordered pairs -/

/-- Fractional knapsack: a `[0,1]`-weighting `τ` of total mass `≤ t` is dominated, against
nonnegative values `w`, by some set of at most `t` items. -/
lemma knapsack {ι : Type*} [Fintype ι] [DecidableEq ι] (w τ : ι → ℝ) (t : ℕ)
    (hw : ∀ i, 0 ≤ w i) (h0 : ∀ i, 0 ≤ τ i) (h1 : ∀ i, τ i ≤ 1) (hsum : ∑ i, τ i ≤ t) :
    ∃ s : Finset ι, #s ≤ t ∧ ∑ i, w i * τ i ≤ ∑ i ∈ s, w i := by
  by_cases ht : Fintype.card ι ≤ t
  · refine ⟨univ, by simpa using ht, ?_⟩
    exact sum_le_sum fun i _ => by nlinarith [hw i, h1 i]
  push_neg at ht
  obtain ⟨T, hT, hmax⟩ := exists_max_image (powersetCard t univ) (fun T => ∑ i ∈ T, w i)
    (powersetCard_nonempty.2 (by simpa using ht.le))
  rw [mem_powersetCard] at hT
  refine ⟨T, hT.2.le, ?_⟩
  have hswap : ∀ i ∉ T, ∀ j ∈ T, w i ≤ w j := by
    intro i hi j hj
    have hi' : i ∉ T.erase j := fun h => hi (mem_of_mem_erase h)
    have hpos : 0 < #T := card_pos.2 ⟨j, hj⟩
    have hmem : insert i (T.erase j) ∈ powersetCard t univ := by
      rw [mem_powersetCard]
      refine ⟨subset_univ _, ?_⟩
      rw [card_insert_of_notMem hi', card_erase_of_mem hj]
      omega
    have := hmax _ hmem
    rw [sum_insert hi', ← add_sum_erase T w hj] at this
    linarith
  by_cases hTne : T.Nonempty
  · set c := T.inf' hTne w
    have hc0 : 0 ≤ c := le_inf' _ _ fun j _ => hw j
    have hc1 : ∀ j ∈ T, c ≤ w j := fun j hj => inf'_le _ hj
    have hc2 : ∀ i ∉ T, w i ≤ c := fun i hi => le_inf' _ _ fun j hj => hswap i hi j hj
    have hpt : ∀ i, w i * τ i ≤
        (if i ∈ T then w i else 0) + c * (τ i - if i ∈ T then 1 else 0) := by
      intro i
      by_cases hi : i ∈ T
      · rw [if_pos hi, if_pos hi]
        nlinarith [mul_nonneg (sub_nonneg.2 (h1 i)) (sub_nonneg.2 (hc1 i hi))]
      · rw [if_neg hi, if_neg hi]
        nlinarith [mul_nonneg (h0 i) (sub_nonneg.2 (hc2 i hi))]
    have := sum_le_sum fun i (_ : i ∈ univ) => hpt i
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_ite_mem, univ_inter, sum_ite_mem,
      univ_inter, sum_const, nsmul_eq_mul, mul_one, hT.2] at this
    nlinarith
  · have hT0 : T = ∅ := not_nonempty_iff_eq_empty.1 hTne
    have ht0 : t = 0 := by rw [← hT.2, hT0, card_empty]
    have hτ : ∀ i, τ i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg (fun i _ => h0 i)).1
        (le_antisymm (by simpa [ht0] using hsum) (sum_nonneg fun i _ => h0 i)) i (mem_univ i)
    simp [hτ, hT0]

/-- A symmetric function with zero diagonal: `∑_{i,j} f i j = 2 ∑_{e : Sym2 V} f e`. -/
lemma sum_sum_eq_two_mul_sum_sym2 (f : V → V → ℝ) (hf : ∀ i j, f j i = f i j)
    (hd : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 2 * ∑ e : Sym2 V, Sym2.lift ⟨f, fun a b => (hf a b).symm⟩ e := by
  have key : ∀ e : Sym2 V, ∑ p ∈ univ.filter (fun p : V × V => s(p.1, p.2) = e), f p.1 p.2 =
      2 * Sym2.lift ⟨f, fun a b => (hf a b).symm⟩ e := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
    rw [Sym2.lift_mk]
    change _ = 2 * f a b
    by_cases hab : a = b
    · subst hab
      rw [hd, mul_zero]
      refine sum_eq_zero fun ⟨x, y⟩ hp => ?_
      have hp2 : s(x, y) = s(a, a) := (mem_filter.1 hp).2
      rw [Sym2.eq_iff] at hp2
      rcases hp2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2, hd]
    · have hfib : univ.filter (fun p : V × V => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
        show s(x, y) = s(a, b) ↔ _
        rw [Sym2.eq_iff]
      rw [hfib, sum_pair (by simp [hab]), hf a b]
      ring
  calc ∑ i, ∑ j, f i j = ∑ p : V × V, f p.1 p.2 := (Fintype.sum_prod_type' f).symm
    _ = ∑ e : Sym2 V, ∑ p ∈ univ.filter (fun p : V × V => s(p.1, p.2) = e), f p.1 p.2 :=
        (Finset.sum_fiberwise (univ : Finset (V × V)) (fun p : V × V => s(p.1, p.2))
          (fun p : V × V => f p.1 p.2)).symm
    _ = ∑ e : Sym2 V, 2 * Sym2.lift ⟨f, fun a b => (hf a b).symm⟩ e :=
        Finset.sum_congr rfl (fun e _ => key e)
    _ = _ := (mul_sum _ _ _).symm

/-! ### Theorem `thm:anyw` -/

/-- **Weighted Brouwer for arbitrary nonnegative weights** (Theorem `thm:anyw`):
`λ₁ + ⋯ + λ_k ≤ m_W + (sum of some C(k+1,2) pair weights)`, `m_W = ½ ∑_{u,v} W u v`. -/
theorem weighted_brouwer_any {W : Matrix V V ℝ} (hW : IsNNWeight W) (k : ℕ)
    (hk : k ≤ Fintype.card V) :
    ∃ s : Finset (Sym2 V), #s ≤ (k + 1).choose 2 ∧
      ∑ i : Fin k, hW.isHermitian.eigenvalues₀ (Fin.castLE hk i) ≤
        (∑ u, ∑ v, W u v) / 2 + ∑ e ∈ s, edgeWt W e := by
  obtain ⟨P, hP, t, htk, hPt, hle⟩ :=
    exists_centered_proj₀ hW.isHermitian (lap_mulVec_one W) k hk
  rw [trace_mul_lap hP.apply_comm hW.symm] at hle
  set τ : V → V → ℝ := fun i j => if i = j then 0 else max (gap P i j - 1) 0 with hτ
  have hτsum := sum_posPart_le_of_splitTrace splitTrace hP
  rw [hPt] at hτsum
  have htk' : (t : ℝ) ≤ k := by exact_mod_cast htk
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hτk : ∑ i, ∑ j, τ i j ≤ (k : ℝ) * (k + 1) := by
    refine hτsum.trans ?_; nlinarith
  have hτs : ∀ i j, τ j i = τ i j := by
    intro i j; simp only [hτ, hP.gap_comm, eq_comm]
  have hτd : ∀ i, τ i i = 0 := by intro i; simp [hτ]
  have hτ0 : ∀ i j, 0 ≤ τ i j := by
    intro i j; simp only [hτ]; split_ifs <;> simp
  have hτ1 : ∀ i j, τ i j ≤ 1 := by
    intro i j; simp only [hτ]; split_ifs
    · norm_num
    · exact max_le (by linarith [gap_le_two hP i j]) (by norm_num)
  have hpt : ∀ i j, W i j * gap P i j ≤ W i j + W i j * τ i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [hW.diag]
    · simp only [hτ, hij, if_false]
      have := hW.nonneg i j
      nlinarith [le_max_left (gap P i j - 1) 0]
  have hsumpt := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => hpt i j
  simp only [sum_add_distrib] at hsumpt
  -- pass to unordered pairs
  set τe : Sym2 V → ℝ := Sym2.lift ⟨τ, fun a b => (hτs a b).symm⟩
  set g : V → V → ℝ := fun i j => (W i j + W j i) / 2 * τ i j
  have hgs : ∀ i j, g j i = g i j := by intro i j; simp only [g, hτs]; ring
  have hgd : ∀ i, g i i = 0 := by intro i; simp [g, hτd]
  have hWτ : ∑ i, ∑ j, W i j * τ i j = 2 * ∑ e, edgeWt W e * τe e := by
    have h := sum_sum_eq_two_mul_sum_sym2 g hgs hgd
    have e1 : ∑ i, ∑ j, g i j = ∑ i, ∑ j, W i j * τ i j :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [g, hW.symm i j]; ring
    rw [← e1, h]
    congr 2
    funext e
    induction e using Sym2.ind with
    | _ a b => rfl
  have hτe : ∑ i, ∑ j, τ i j = 2 * ∑ e, τe e := sum_sum_eq_two_mul_sum_sym2 τ hτs hτd
  have hτe_le : ∑ e, τe e ≤ ((k + 1).choose 2 : ℕ) := by
    rw [Nat.cast_choose_two]; push_cast; linarith
  obtain ⟨s, hs, hks⟩ := knapsack (edgeWt W) τe ((k + 1).choose 2)
    (fun e => by
      induction e using Sym2.ind with
      | _ a b => rw [edgeWt_mk]; linarith [hW.nonneg a b, hW.nonneg b a])
    (fun e => by induction e using Sym2.ind with | _ a b => exact hτ0 a b)
    (fun e => by induction e using Sym2.ind with | _ a b => exact hτ1 a b) hτe_le
  refine ⟨s, hs, ?_⟩
  linarith

/-- `thm:anyw` with the top-sum written out: `λ₁ + ⋯ + λ_k ≤ m_W + top_{C(k+1,2)}(w)`. -/
theorem weighted_brouwer_any_topSum {W : Matrix V V ℝ} (hW : IsNNWeight W) (k : ℕ)
    (hk : k ≤ Fintype.card V) :
    ∑ i : Fin k, hW.isHermitian.eigenvalues₀ (Fin.castLE hk i) ≤
      (∑ u, ∑ v, W u v) / 2 + topSum W ((k + 1).choose 2) := by
  obtain ⟨s, hs, h⟩ := weighted_brouwer_any hW k hk
  have : ∑ e ∈ s, edgeWt W e ≤ topSum W ((k + 1).choose 2) :=
    le_sup' (fun s => ∑ e ∈ s, edgeWt W e) (by simp [hs])
  linarith

/-! ### Theorem `thm:eq`: the deficit inequality -/

/-- Routing inequality applied to `v = n · diag P - k`:
`∑_{i,j} (P_ii - P_jj)² ≤ ∑_{i,j} (1 - |a_ij - 1|) |P_ii - P_jj|`. -/
theorem sum_sq_le_sum_c_mul_delta {P : Matrix V V ℝ} (h : IsCenteredProj P) :
    ∑ i, ∑ j, (P i i - P j j) ^ 2 ≤ ∑ i, ∑ j, (1 - |gap P i j - 1|) * |P i i - P j j| := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [univ_eq_empty]
  have hcut := cutIneq_of_splitTrace splitTrace h
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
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
  set S := ∑ i, ∑ j, c i j * max (v i - v j) 0 with hS
  have hR : ∑ i, v i * v i ≤ S := routing v c hsum hcut' v
  have h2S : 2 * S = ∑ i, ∑ j, c i j * |v i - v j| := by
    have hswap : S = ∑ i, ∑ j, c i j * max (-(v i - v j)) 0 := by
      rw [hS, sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [hcsymm, neg_sub]
    rw [two_mul]
    nth_rewrite 1 [hS]
    rw [hswap, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_add, max_zero_add_max_neg_zero_eq_abs_self]
  have hcd : ∑ i, ∑ j, c i j * |v i - v j| =
      n * ∑ i, ∑ j, (1 - |gap P i j - 1|) * |P i i - P j j| := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [hc]
    · have : v i - v j = n * (P i i - P j j) := by simp only [hv]; ring
      rw [this, abs_mul, abs_of_pos hnpos]
      simp only [hc, hij, if_false]
      ring
  have hD : ∑ i, ∑ j, (v i - v j) ^ 2 = n ^ 2 * ∑ i, ∑ j, (P i i - P j j) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [hv]; ring
  have hD2 := sum_sub_sq_of_sum_eq_zero v hsum
  rw [hD] at hD2
  have hvv : ∑ i, v i * v i = ∑ i, v i ^ 2 := sum_congr rfl fun i _ => (sq _).symm
  rw [hvv] at hR
  -- n² Σδ² = 2 n Σ v² ≤ 2 n S = n · n Σ cδ
  have key : n ^ 2 * ∑ i, ∑ j, (P i i - P j j) ^ 2 ≤
      n ^ 2 * ∑ i, ∑ j, (1 - |gap P i j - 1|) * |P i i - P j j| := by
    have h1 : n ^ 2 * ∑ i, ∑ j, (P i i - P j j) ^ 2 = 2 * n * ∑ i, v i ^ 2 := by
      rw [hD2]
    rw [h1]
    have h2 : 2 * n * ∑ i, v i ^ 2 ≤ n * (2 * S) := by nlinarith
    rw [h2S, hcd] at h2
    nlinarith
  exact le_of_mul_le_mul_left key (by positivity)

lemma posPart_eq (g : ℝ) : max (g - 1) 0 = (g ^ 2 - (1 - |g - 1|) ^ 2) / 4 := by
  rcases le_total 0 (g - 1) with hg | hg
  · rw [max_eq_left hg, abs_of_nonneg hg]; ring
  · rw [max_eq_right hg, abs_of_nonpos hg]; ring

/-- **Deficit inequality** (Theorem `thm:eq`): for a centered projection `P` of trace `k`,
`Δ_P = k(k+1) - ∑_{i≠j} (a_ij - 1)₊ ≥ ¼ ∑_{i,j} (1 - |a_ij - 1| - |P_ii - P_jj|)²`. -/
theorem deficit_ge {P : Matrix V V ℝ} (h : IsCenteredProj P) :
    (∑ i, ∑ j, (1 - |gap P i j - 1| - |P i i - P j j|) ^ 2) / 4 ≤
      P.trace * (P.trace + 1) - ∑ i, ∑ j, (if i = j then 0 else max (gap P i j - 1) 0) := by
  have hite : ∀ i j, (if i = j then 0 else max (gap P i j - 1) 0) =
      (gap P i j ^ 2 - (1 - |gap P i j - 1|) ^ 2) / 4 := by
    intro i j
    rw [← posPart_eq]
    split_ifs with hij
    · subst hij; rw [IsCenteredProj.gap_self]; norm_num
    · rfl
  simp only [hite]
  have hsq := h.sum_gap_sq
  have hr := sum_sq_le_sum_c_mul_delta h
  have e1 : ∑ i, ∑ j, (gap P i j ^ 2 - (1 - |gap P i j - 1|) ^ 2) / 4 =
      (∑ i, ∑ j, gap P i j ^ 2 - ∑ i, ∑ j, (1 - |gap P i j - 1|) ^ 2) / 4 := by
    rw [← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib, sum_div]
  have e2 : ∑ i, ∑ j, (1 - |gap P i j - 1| - |P i i - P j j|) ^ 2 =
      ∑ i, ∑ j, (1 - |gap P i j - 1|) ^ 2
        - 2 * ∑ i, ∑ j, (1 - |gap P i j - 1|) * |P i i - P j j|
        + ∑ i, ∑ j, (P i i - P j j) ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← sq_abs (P i i - P j j)]; ring
  rw [e1, e2, hsq]
  linarith

/-! ### Theorem `thm:eq`: consequences of `Δ_P = 0` -/

/-- If `Δ_P = 0`, then `1 - |a_ij - 1| = |P_ii - P_jj|` for all `i, j`, and `a_ij ≠ 1`. -/
theorem cd_of_deficit_eq_zero {P : Matrix V V ℝ} (h : IsCenteredProj P)
    (hΔ : ∑ i, ∑ j, (if i = j then 0 else max (gap P i j - 1) 0) = P.trace * (P.trace + 1))
    (i j : V) :
    1 - |gap P i j - 1| = |P i i - P j j| ∧ gap P i j ≠ 1 := by
  have hdef := deficit_ge h
  rw [hΔ, sub_self] at hdef
  have hcd : ∀ i j, 1 - |gap P i j - 1| - |P i i - P j j| = 0 := by
    intro i j
    have hs0 : ∑ i, ∑ j, (1 - |gap P i j - 1| - |P i i - P j j|) ^ 2 = 0 :=
      le_antisymm (by linarith) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    have hrow := (sum_eq_zero_iff_of_nonneg
      (fun i _ => sum_nonneg fun j _ => sq_nonneg _)).1 hs0 i (mem_univ i)
    have := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).1 hrow j (mem_univ j)
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  refine ⟨by linarith [hcd i j], fun h1 => ?_⟩
  have hu := diag_mem_Ico h i
  have hv := diag_mem_Ico h j
  have hδ : |P i i - P j j| < 1 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  have := hcd i j
  rw [h1, sub_self, abs_zero] at this
  linarith

/-- Under `c = δ`, `a_ij ≠ 1` for all `i, j`. -/
lemma gap_ne_one_of_cd {P : Matrix V V ℝ} (h : IsCenteredProj P)
    (hc : ∀ i j, 1 - |gap P i j - 1| = |P i i - P j j|) (i j : V) : gap P i j - 1 ≠ 0 := by
  intro h0
  have hu := diag_mem_Ico h i
  have hv := diag_mem_Ico h j
  have hδ : |P i i - P j j| < 1 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  have := hc i j
  rw [h0, abs_zero] at this
  linarith

/-! ### Corollary `cor:eq`: the structure of equality -/

/-- Equality in weighted Brouwer: there is a centered projection `P` of trace `k` with
`c = δ`, and for `u ≠ v` either `a_uv > 1` and `W u v = 1`, or `a_uv < 1` and `W u v = 0`. -/
theorem eq_proj {W : Matrix V V ℝ} (hW : IsWeight W) (k : ℕ)
    (hk : k ≤ Fintype.card V)
    (heq : ∑ i : Fin k, (lap_isHermitian hW).eigenvalues₀ (Fin.castLE hk i) =
      (∑ u, ∑ v, W u v) / 2 + (k : ℝ) * (k + 1) / 2) :
    ∃ P : Matrix V V ℝ, IsCenteredProj P ∧ P.trace = k ∧
      (∀ i j, 1 - |gap P i j - 1| = |P i i - P j j|) ∧
      ∀ u v, u ≠ v → (0 < gap P u v - 1 ∧ W u v = 1) ∨ (gap P u v - 1 < 0 ∧ W u v = 0) := by
  obtain ⟨P, hP, t, htk, hPt, hle⟩ :=
    exists_centered_proj₀ (lap_isHermitian hW) (lap_mulVec_one W) k hk
  rw [heq, trace_mul_lap hP.apply_comm hW.symm] at hle
  set τ : V → V → ℝ := fun i j => if i = j then 0 else max (gap P i j - 1) 0 with hτ
  have hτsum := sum_posPart_le_of_splitTrace splitTrace hP
  rw [hPt] at hτsum
  have htk' : (t : ℝ) ≤ k := by exact_mod_cast htk
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hpt : ∀ i j, 0 ≤ W i j + τ i j - W i j * gap P i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [hW.diag, hτ]
    · simp only [hτ, hij, if_false]
      have h0 := hW.nonneg i j
      have h1 := hW.le_one i j
      rcases le_total 0 (gap P i j - 1) with hg | hg
      · rw [max_eq_left hg]; nlinarith
      · rw [max_eq_right hg]; nlinarith
  have hsplit : ∑ i, ∑ j, (W i j + τ i j - W i j * gap P i j) =
      ∑ i, ∑ j, W i j + ∑ i, ∑ j, τ i j - ∑ i, ∑ j, W i j * gap P i j := by
    simp only [← sum_add_distrib, ← sum_sub_distrib]
  have hnn : 0 ≤ ∑ i, ∑ j, (W i j + τ i j - W i j * gap P i j) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => hpt i j
  have htk_eq : (t : ℝ) = k := by nlinarith
  have hτeq : ∑ i, ∑ j, τ i j = (k : ℝ) * (k + 1) := by
    rw [htk_eq] at hτsum; nlinarith
  have hzero : ∑ i, ∑ j, (W i j + τ i j - W i j * gap P i j) = 0 := by
    rw [htk_eq] at hτsum; nlinarith
  have hterm : ∀ i j, W i j + τ i j - W i j * gap P i j = 0 := by
    intro i j
    have hrow := (sum_eq_zero_iff_of_nonneg
      (fun i _ => sum_nonneg fun j _ => hpt i j)).1 hzero i (mem_univ i)
    exact (sum_eq_zero_iff_of_nonneg (fun j _ => hpt i j)).1 hrow j (mem_univ j)
  have hcd : ∀ i j, 1 - |gap P i j - 1| = |P i i - P j j| ∧ gap P i j ≠ 1 :=
    cd_of_deficit_eq_zero hP (by rw [hPt, htk_eq]; exact hτeq)
  refine ⟨P, hP, by rw [hPt, htk_eq], fun i j => (hcd i j).1, fun u v huv => ?_⟩
  have hM : gap P u v - 1 ≠ 0 := sub_ne_zero.2 (hcd u v).2
  have ht := hterm u v
  simp only [hτ, huv, if_false] at ht
  rcases lt_or_gt_of_ne hM with hneg | hpos
  · right
    refine ⟨hneg, ?_⟩
    rw [max_eq_right hneg.le] at ht
    have : W u v * (gap P u v - 1) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hM
  · left
    refine ⟨hpos, ?_⟩
    rw [max_eq_left hpos.le] at ht
    have : (W u v - 1) * (gap P u v - 1) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_right hM]

/-- **Equality in weighted Brouwer forces 0/1 weights** (Corollary `cor:eq`, the 0/1 part):
if `W` has entries in `[0,1]` and `λ₁ + ⋯ + λ_k = m_W + k(k+1)/2`, then every `W u v ∈ {0,1}`. -/
theorem weighted_brouwer_eq_zero_one {W : Matrix V V ℝ} (hW : IsWeight W) (k : ℕ)
    (hk : k ≤ Fintype.card V)
    (heq : ∑ i : Fin k, (lap_isHermitian hW).eigenvalues₀ (Fin.castLE hk i) =
      (∑ u, ∑ v, W u v) / 2 + (k : ℝ) * (k + 1) / 2) :
    ∀ u v, W u v = 0 ∨ W u v = 1 := by
  obtain ⟨P, -, -, -, hW01⟩ := eq_proj hW k hk heq
  intro u v
  by_cases huv : u = v
  · left; subst huv; exact hW.diag u
  rcases hW01 u v huv with ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inr h
  · exact Or.inl h

/-! ### Threshold chains and peeling (Theorem `thm:eq`, `Δ_P = 0 ⇒ P = P_Γ` graph part) -/

/-- The star with centre `v` and leaves `S \ {v}`, as a symmetric relation. -/
def star (v : V) (S : Finset V) (a b : V) : Prop :=
  (a = v ∧ b ∈ S ∧ b ≠ v) ∨ (b = v ∧ a ∈ S ∧ a ≠ v)

/-- `IsChain k S G`: `G` is the graph `Γ` of a `k`-chain `(v₁,S₁), …, (v_k,S_k)` with `S₁ = S`
(paper, before Lemma `lem:chain`): `v_t ∈ S_t`, `S_{t+1} ⊆ S_t \ {v_t}`, every `|S_t| ≥ 2`, and
`Γ` is the union of the stars `(v_t, S_t \ {v_t})`. By Lemma `lem:chain`(a) these graphs are
exactly the threshold graphs with clique number `k+1` (that equivalence is not formalized). -/
inductive IsChain : ℕ → Finset V → (V → V → Prop) → Prop
  | zero (S : Finset V) : IsChain 0 S (fun _ _ => False)
  | succ {k : ℕ} {S T : Finset V} {G : V → V → Prop} (v : V) :
      v ∈ S → (S.erase v).Nonempty → T ⊆ S.erase v → IsChain k T G →
      IsChain (k + 1) S (fun a b => star v S a b ∨ G a b)

/-- Rank-one deflation by column `v`: `P' = P - (P e_v)(P e_v)ᵀ / P_vv`. -/
noncomputable def defl (P : Matrix V V ℝ) (v : V) : Matrix V V ℝ :=
  Matrix.of fun i j => P i j - P i v * P v j / P v v

lemma defl_apply (P : Matrix V V ℝ) (v i j : V) :
    defl P v i j = P i j - P i v * P v j / P v v := rfl

lemma _root_.Brouwer.IsCenteredProj.mul_self_apply {P : Matrix V V ℝ} (h : IsCenteredProj P) (a b : V) :
    ∑ l, P a l * P l b = P a b := by
  have := congrFun (congrFun h.idem a) b
  rwa [Matrix.mul_apply] at this

lemma defl_isCenteredProj {P : Matrix V V ℝ} (h : IsCenteredProj P) {v : V} (hp : 0 < P v v) :
    IsCenteredProj (defl P v) ∧ (defl P v).trace = P.trace - 1 := by
  have hp0 : P v v ≠ 0 := hp.ne'
  have hPP := h.mul_self_apply
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · ext i j
    simp only [transpose_apply, defl_apply, h.apply_comm i j, h.apply_comm v i,
      h.apply_comm j v]
    ring
  · ext i j
    rw [Matrix.mul_apply]
    simp only [defl_apply]
    have e : ∀ l, (P i l - P i v * P v l / P v v) * (P l j - P l v * P v j / P v v) =
        P i l * P l j - (P v j / P v v) * (P i l * P l v) - (P i v / P v v) * (P v l * P l j)
          + (P i v * P v j / P v v ^ 2) * (P v l * P l v) := by
      intro l; ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hPP]
    field_simp
    try ring
  · funext i
    simp only [mulVec, dotProduct, defl_apply, Pi.one_apply, mul_one, sum_sub_distrib, Pi.zero_apply]
    have : ∑ j, P i v * P v j / P v v = P i v / P v v * ∑ j, P v j := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [this, h.row_sum, h.row_sum, mul_zero, sub_zero]
  · simp only [Matrix.trace, Matrix.diag, defl_apply, sum_sub_distrib]
    have : ∑ i, P i v * P v i / P v v = (∑ i, P v i * P i v) / P v v := by
      rw [sum_div]; exact sum_congr rfl fun i _ => by ring
    rw [this, hPP, div_self hp0]

lemma zero_row {P : Matrix V V ℝ} (h : IsCenteredProj P) {i : V} (hi : P i i = 0) (l : V) :
    P i l = 0 := by
  have hs := h.sum_sq_row i
  rw [hi] at hs
  have := (sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (P i l))).1 hs l (mem_univ l)
  exact pow_eq_zero_iff two_ne_zero |>.1 this

lemma gap_of_zero_row {P : Matrix V V ℝ} (h : IsCenteredProj P) {i : V} (hi : P i i = 0)
    (j : V) : gap P i j = P j j := by
  unfold gap; rw [hi, zero_row h hi j]; ring

lemma gap_sub_one_neg_of_zero_row {P : Matrix V V ℝ} (h : IsCenteredProj P) {i : V}
    (hi : P i i = 0) (j : V) : gap P i j - 1 < 0 := by
  rw [gap_of_zero_row h hi]; linarith [(diag_mem_Ico h j).2]

lemma cd_of_zero_row {P : Matrix V V ℝ} (h : IsCenteredProj P) {i : V} (hi : P i i = 0)
    (j : V) : 1 - |gap P i j - 1| = |P i i - P j j| := by
  rw [gap_of_zero_row h hi, hi, abs_of_neg (by linarith [(diag_mem_Ico h j).2]), zero_sub,
    abs_neg, abs_of_nonneg (diag_mem_Ico h j).1]
  ring

/-- **One peeling step** (proof of Theorem `thm:eq`): a centered projection with `c = δ` and
trace `≥ 1` has a vertex `v` and a set `S ∋ v` such that the deflation `P'` again satisfies
`c = δ`, is supported in `S \ {v}`, and `{a > 1}` is the star `(v, S \ {v})` plus `{a' > 1}`. -/
theorem peel {P : Matrix V V ℝ} (h : IsCenteredProj P)
    (hc : ∀ i j, 1 - |gap P i j - 1| = |P i i - P j j|) (htr : 1 ≤ P.trace) :
    ∃ v : V, ∃ S : Finset V, v ∈ S ∧ (S.erase v).Nonempty ∧ (∀ i ∈ S, 0 < P i i) ∧
      0 < P v v ∧
      (∀ i j, 1 - |gap (defl P v) i j - 1| = |defl P v i i - defl P v j j|) ∧
      (∀ i, 0 < defl P v i i → i ∈ S.erase v) ∧
      (∀ i j, i ≠ j → (0 < gap P i j - 1 ↔ star v S i j ∨ 0 < gap (defl P v) i j - 1)) := by
  have hne : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    have : P.trace = 0 := by simp [Matrix.trace]
    linarith
  obtain ⟨v, -, hvmax⟩ := exists_max_image univ (fun i => P i i) univ_nonempty
  have hvmax' : ∀ j, P j j ≤ P v v := fun j => hvmax j (mem_univ j)
  have hdiag := diag_mem_Ico h
  have hpv : 0 < P v v := by
    by_contra hle
    push_neg at hle
    have : P.trace ≤ 0 := by
      simp only [Matrix.trace, Matrix.diag]
      exact sum_nonpos fun j _ => (hvmax' j).trans hle
    linarith
  have hM := gap_ne_one_of_cd h hc
  -- row `v`
  have hrow : ∀ j, j ≠ v →
      (0 < gap P v j - 1 → P v j = P v v - 1) ∧ (gap P v j - 1 < 0 → P v j = P j j) := by
    intro j _
    have e := hc v j
    rw [abs_of_nonneg (sub_nonneg.2 (hvmax' j))] at e
    refine ⟨fun hpos => ?_, fun hneg => ?_⟩
    · rw [abs_of_pos hpos] at e; unfold gap at e; linarith
    · rw [abs_of_neg hneg] at e; unfold gap at e; linarith
  set N := univ.filter (fun j => j ≠ v ∧ 0 < gap P v j - 1) with hN
  set S := insert v N with hS
  have hvN : v ∉ N := by simp [hN]
  have hmemN : ∀ j, j ∈ N ↔ j ≠ v ∧ 0 < gap P v j - 1 := by intro j; simp [hN]
  -- the σ/τ argument
  set g : V → ℝ := fun j => if j ≠ v ∧ ¬ 0 < gap P v j - 1 then P j j else 0 with hg
  have hg0 : ∀ j, 0 ≤ g j := by
    intro j; simp only [hg]; split_ifs
    · exact (hdiag j).1
    · exact le_rfl
  have hf : ∀ j, P v j = (if j = v then P v v else 0) + (if j ∈ N then P v v - 1 else 0) + g j := by
    intro j
    by_cases hjv : j = v
    · rw [hjv]; simp [hvN, hg]
    · have hM' := hM v j
      rcases lt_or_gt_of_ne hM' with hneg | hpos
      · have hjN : j ∉ N := by rw [hmemN]; exact fun h => absurd h.2 (not_lt.2 hneg.le)
        have hgj : g j = P j j := by
          simp only [hg]; rw [if_pos ⟨hjv, not_lt.2 hneg.le⟩]
        rw [if_neg hjv, if_neg hjN, hgj, zero_add, zero_add]
        exact (hrow j hjv).2 hneg
      · have hjN : j ∈ N := (hmemN j).2 ⟨hjv, hpos⟩
        have hgj : g j = 0 := by
          simp only [hg]; rw [if_neg]; rintro ⟨-, h2⟩; exact h2 hpos
        rw [if_neg hjv, if_pos hjN, hgj, zero_add, add_zero]
        exact (hrow j hjv).1 hpos
  have hf2 : ∀ j, P v j ^ 2 = (if j = v then P v v ^ 2 else 0) +
      (if j ∈ N then (P v v - 1) ^ 2 else 0) + g j ^ 2 := by
    intro j
    rw [hf j]
    by_cases hjv : j = v
    · rw [hjv]; simp [hvN, hg]
    · by_cases hjN : j ∈ N
      · have : g j = 0 := by
          simp only [hg]; rw [if_neg]; rintro ⟨-, h2⟩; exact h2 ((hmemN j).1 hjN).2
        simp [hjv, hjN, this]
      · simp [hjv, hjN]
  have hsum1 : P v v + #N * (P v v - 1) + ∑ j, g j = 0 := by
    have := h.row_sum v
    rw [Finset.sum_congr rfl (fun j _ => hf j)] at this
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_ite_mem, univ_inter,
      sum_const, nsmul_eq_mul] at this
    linarith
  have hsum2 : P v v ^ 2 + #N * (P v v - 1) ^ 2 + ∑ j, g j ^ 2 = P v v := by
    have := h.sum_sq_row v
    rw [Finset.sum_congr rfl (fun j _ => hf2 j)] at this
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_ite_mem, univ_inter,
      sum_const, nsmul_eq_mul] at this
    linarith
  have hσ0 : 0 ≤ ∑ j, g j := sum_nonneg fun j _ => hg0 j
  have hτ0 : 0 ≤ ∑ j, g j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  have hrel : ∑ j, g j ^ 2 + (1 - P v v) * ∑ j, g j = 0 := by
    linear_combination hsum2 + (1 - P v v) * hsum1
  have hpv1 := (hdiag v).2
  have hσ : ∑ j, g j = 0 := by
    have : (1 - P v v) * ∑ j, g j = 0 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hpv1.le) hσ0]
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have hgz : ∀ j, g j = 0 := fun j =>
    (sum_eq_zero_iff_of_nonneg (fun j _ => hg0 j)).1 hσ j (mem_univ j)
  have hout : ∀ j, j ∉ S → P j j = 0 := by
    intro j hj
    rw [hS, mem_insert, not_or, hmemN] at hj
    have := hgz j
    simp only [hg] at this
    rw [if_pos ⟨hj.1, fun hp => hj.2 ⟨hj.1, hp⟩⟩] at this
    exact this
  have hNcol : ∀ j ∈ N, P j v = P v v - 1 := by
    intro j hj
    rw [← h.apply_comm j v]
    exact (hrow j ((hmemN j).1 hj).1).1 ((hmemN j).1 hj).2
  have hNpos : ∀ j ∈ N, 0 < P j j := by
    intro j hj
    rcases (hdiag j).1.eq_or_lt with h0 | h0
    · have := zero_row h h0.symm v
      rw [hNcol j hj] at this
      linarith
    · exact h0
  have hSerase : S.erase v = N := by rw [hS, erase_insert hvN]
  have hNne : N.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hN0
    rw [hN0, card_empty, Nat.cast_zero, zero_mul, hσ] at hsum1
    linarith
  -- the deflation
  obtain ⟨hP', -⟩ := defl_isCenteredProj h hpv
  set P' := defl P v with hP'def
  have hP'out : ∀ i, i ∉ N → P' i i = 0 := by
    intro i hi
    by_cases hiv : i = v
    · rw [hiv, hP'def, defl_apply, mul_div_assoc, div_self hpv.ne', mul_one, sub_self]
    · have hiS : i ∉ S := by rw [hS, mem_insert, not_or]; exact ⟨hiv, hi⟩
      rw [hP'def, defl_apply, hout i hiS, zero_row h (hout i hiS) v]; ring
  have hP'N : ∀ i ∈ N, ∀ j ∈ N, P' i j = P i j - (P v v - 1) ^ 2 / P v v := by
    intro i hi j hj
    rw [hP'def, defl_apply, hNcol i hi, ← h.apply_comm v j, hNcol j hj]; ring
  have hgapN : ∀ i ∈ N, ∀ j ∈ N, gap P' i j = gap P i j := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij; rw [IsCenteredProj.gap_self, IsCenteredProj.gap_self]
    unfold gap; rw [hP'N i hi i hi, hP'N j hj j hj, hP'N i hi j hj]; ring
  have hsupp : ∀ i, 0 < P' i i → i ∈ N := by
    intro i hi
    by_contra hiN
    rw [hP'out i hiN] at hi
    exact lt_irrefl _ hi
  have hgapS : ∀ i, i ∉ S → ∀ j, gap P i j - 1 < 0 := fun i hi j =>
    gap_sub_one_neg_of_zero_row h (hout i hi) j
  refine ⟨v, S, mem_insert_self v N, by rw [hSerase]; exact hNne, ?_, hpv, ?_, ?_, ?_⟩
  · intro i hi
    rcases mem_insert.1 hi with rfl | hi
    · exact hpv
    · exact hNpos i hi
  · show ∀ i j, 1 - |gap P' i j - 1| = |P' i i - P' j j|
    intro i j
    by_cases hij : i = j
    · subst hij; simp [IsCenteredProj.gap_self]
    by_cases hi : i ∈ N
    · by_cases hj : j ∈ N
      · rw [hgapN i hi j hj, hP'N i hi i hi, hP'N j hj j hj, hc i j]
        congr 1; ring
      · rw [hP'.gap_comm j i, abs_sub_comm (P' i i)]
        exact cd_of_zero_row hP' (hP'out j hj) i
    · exact cd_of_zero_row hP' (hP'out i hi) j
  · show ∀ i, 0 < P' i i → i ∈ S.erase v
    intro i hi
    rw [hSerase]; exact hsupp i hi
  · show ∀ i j, i ≠ j → (0 < gap P i j - 1 ↔ star v S i j ∨ 0 < gap P' i j - 1)
    intro i j hij
    have hstar : star v S i j ↔ (i = v ∧ j ∈ N) ∨ (j = v ∧ i ∈ N) := by
      unfold star
      have : ∀ x, x ∈ S ∧ x ≠ v ↔ x ∈ N := by
        intro x
        rw [hS, mem_insert]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd h1 h2
          · exact h1
        · intro hx; exact ⟨Or.inr hx, fun h => hvN (h ▸ hx)⟩
      rw [this, this]
    rw [hstar]
    by_cases hi : i ∈ N
    · have hiv : i ≠ v := ((hmemN i).1 hi).1
      by_cases hj : j ∈ N
      · have hjv : j ≠ v := ((hmemN j).1 hj).1
        rw [hgapN i hi j hj]
        constructor
        · intro hpos; exact Or.inr hpos
        · rintro ((⟨h1, -⟩ | ⟨h1, -⟩) | h2)
          · exact absurd h1 hiv
          · exact absurd h1 hjv
          · exact h2
      · have h' : ¬ 0 < gap P' i j - 1 := by
          rw [hP'.gap_comm j i]
          exact not_lt.2 (gap_sub_one_neg_of_zero_row hP' (hP'out j hj) i).le
        by_cases hjv : j = v
        · constructor
          · intro _; exact Or.inl (Or.inr ⟨hjv, hi⟩)
          · intro _
            rw [hjv, h.gap_comm v i]
            exact ((hmemN i).1 hi).2
        · have hjS : j ∉ S := by rw [hS, mem_insert, not_or]; exact ⟨hjv, hj⟩
          constructor
          · intro hpos
            have := hgapS j hjS i
            rw [h.gap_comm i j] at this
            linarith
          · rintro ((⟨h1, -⟩ | ⟨h1, -⟩) | h2)
            · exact absurd h1 hiv
            · exact absurd h1 hjv
            · exact absurd h2 h'
    · have h' : ¬ 0 < gap P' i j - 1 :=
        not_lt.2 (gap_sub_one_neg_of_zero_row hP' (hP'out i hi) j).le
      by_cases hiv : i = v
      · have hjv : j ≠ v := fun h => hij (hiv.trans h.symm)
        constructor
        · intro hpos
          exact Or.inl (Or.inl ⟨hiv, (hmemN j).2 ⟨hjv, by rw [← hiv]; exact hpos⟩⟩)
        · rintro ((⟨-, hj⟩ | ⟨h1, -⟩) | h2)
          · rw [hiv]; exact ((hmemN j).1 hj).2
          · exact absurd h1 hjv
          · exact absurd h2 h'
      · have hiS : i ∉ S := by rw [hS, mem_insert, not_or]; exact ⟨hiv, hi⟩
        constructor
        · intro hpos; exact absurd hpos (not_lt.2 (hgapS i hiS j).le)
        · rintro ((⟨h1, -⟩ | ⟨-, h1⟩) | h2)
          · exact absurd h1 hiv
          · exact absurd h1 hi
          · exact absurd h2 h'

/-- **Peeling** (Theorem `thm:eq`, `Δ_P = 0 ⇒` chain, graph part): a centered projection of
trace `k` with `c = δ` determines a `k`-chain whose graph is `{ij : a_ij > 1}`. -/
theorem chain_of_cd (k : ℕ) : ∀ P : Matrix V V ℝ, IsCenteredProj P →
    (∀ i j, 1 - |gap P i j - 1| = |P i i - P j j|) → P.trace = k →
    ∃ S : Finset V, ∃ G : V → V → Prop, IsChain k S G ∧ (∀ i ∈ S, 0 < P i i) ∧
      ∀ i j, i ≠ j → (G i j ↔ 0 < gap P i j - 1) := by
  induction k with
  | zero =>
    intro P h _ htr
    have hd : ∀ i, P i i = 0 := by
      have h0 : ∑ i, P i i = 0 := by simpa [Matrix.trace, Matrix.diag] using htr
      intro i
      exact (sum_eq_zero_iff_of_nonneg (fun j _ => (diag_mem_Ico h j).1)).1 h0 i (mem_univ i)
    refine ⟨∅, _, IsChain.zero ∅, by simp, fun i j _ => ?_⟩
    show False ↔ _
    simp only [false_iff, not_lt]
    exact (gap_sub_one_neg_of_zero_row h (hd i) j).le
  | succ k ih =>
    intro P h hc htr
    obtain ⟨v, S, hvS, hSne, hSpos, hpv, hc', hsupp', hrel⟩ :=
      peel h hc (by rw [htr]; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    obtain ⟨hP', htr'⟩ := defl_isCenteredProj h hpv
    obtain ⟨T, G, hG, hTpos, hGrel⟩ := ih (defl P v) hP' hc' (by rw [htr', htr]; push_cast; ring)
    refine ⟨S, _, IsChain.succ v hvS hSne (fun i hi => hsupp' i (hTpos i hi)) hG, hSpos,
      fun i j hij => ?_⟩
    show star v S i j ∨ G i j ↔ _
    rw [hrel i j hij, hGrel i j hij]

/-- **Equality in weighted Brouwer** (Corollary `cor:eq`, necessity): if `W` has entries in
`[0,1]` and `λ₁ + ⋯ + λ_k = m_W + k(k+1)/2`, then `W` is the 0/1 adjacency matrix of the graph
`Γ` of a `k`-chain (by Lemma `lem:chain`(a), a threshold graph with clique number `k+1`). -/
theorem weighted_brouwer_eq_chain {W : Matrix V V ℝ} (hW : IsWeight W) (k : ℕ)
    (hk : k ≤ Fintype.card V)
    (heq : ∑ i : Fin k, (lap_isHermitian hW).eigenvalues₀ (Fin.castLE hk i) =
      (∑ u, ∑ v, W u v) / 2 + (k : ℝ) * (k + 1) / 2) :
    ∃ S : Finset V, ∃ G : V → V → Prop, IsChain k S G ∧
      (∀ u v, W u v = 0 ∨ W u v = 1) ∧ ∀ u v, u ≠ v → (W u v = 1 ↔ G u v) := by
  obtain ⟨P, hP, htr, hc, hW01⟩ := eq_proj hW k hk heq
  obtain ⟨S, G, hG, -, hGrel⟩ := chain_of_cd k P hP hc htr
  refine ⟨S, G, hG, weighted_brouwer_eq_zero_one hW k hk heq, fun u v huv => ?_⟩
  rcases hW01 u v huv with ⟨hpos, h1⟩ | ⟨hneg, h0⟩
  · rw [h1]; exact ⟨fun _ => (hGrel u v huv).2 hpos, fun _ => rfl⟩
  · rw [h0]
    exact ⟨fun h => absurd h zero_ne_one, fun h => absurd ((hGrel u v huv).1 h) (not_lt.2 hneg.le)⟩


/-! ### Sufficiency (Lemma `lem:chain`): chain graphs attain equality -/

/-- Threshold exchange: if `0 ≤ d ≤ 1`, `∑ d = |T|`, and `c` separates `f` on `T` from `f`
off `T`, then `∑ d f ≤ ∑_T f`. -/
lemma sum_mul_le_of_sep {ι : Type*} [Fintype ι] [DecidableEq ι] (d f : ι → ℝ) (T : Finset ι)
    (c : ℝ) (hd0 : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1) (hsum : ∑ i, d i = #T)
    (h1 : ∀ i ∈ T, c ≤ f i) (h2 : ∀ i ∉ T, f i ≤ c) :
    ∑ i, d i * f i ≤ ∑ i ∈ T, f i := by
  have hpt : ∀ i, d i * f i ≤ (if i ∈ T then f i else 0) + c * (d i - if i ∈ T then 1 else 0) := by
    intro i
    by_cases hi : i ∈ T
    · rw [if_pos hi, if_pos hi]
      nlinarith [mul_nonneg (sub_nonneg.2 (hd1 i)) (sub_nonneg.2 (h1 i hi))]
    · rw [if_neg hi, if_neg hi]
      nlinarith [mul_nonneg (hd0 i) (sub_nonneg.2 (h2 i hi))]
  have := sum_le_sum fun i (_ : i ∈ univ) => hpt i
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_ite_mem, univ_inter, sum_ite_mem,
    univ_inter, hsum, sum_const, nsmul_eq_mul, mul_one, sub_self, mul_zero, add_zero] at this
  exact this

/-- **Ky Fan's maximum principle** (lower-bound direction): for a symmetric idempotent `Q` of
trace `k`, `tr (Q A) ≤ λ₁ + ⋯ + λ_k`. -/
theorem trace_mul_le_sum_eigenvalues₀ {A : Matrix V V ℝ} (hA : A.IsHermitian) {Q : Matrix V V ℝ}
    (hQs : Qᵀ = Q) (hQi : Q * Q = Q) (k : ℕ) (hk : k ≤ Fintype.card V)
    (hQt : Q.trace = k) :
    (Q * A).trace ≤ ∑ i : Fin k, hA.eigenvalues₀ (Fin.castLE hk i) := by
  obtain ⟨hUU, hUU', hA'⟩ := spectral_real hA
  set U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  set ev := hA.eigenvalues
  set R : Matrix V V ℝ := Uᵀ * Q * U with hR
  have htr : (Q * A).trace = ∑ j, R j j * ev j := by
    rw [hA']
    calc (Q * (U * diagonal ev * Uᵀ)).trace = ((Q * U * diagonal ev) * Uᵀ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Uᵀ * (Q * U * diagonal ev)).trace := trace_mul_comm _ _
      _ = (R * diagonal ev).trace := by simp only [hR, Matrix.mul_assoc]
      _ = ∑ j, R j j * ev j := by simp [Matrix.trace, Matrix.diag, mul_diagonal]
  have hRs : ∀ i j, R j i = R i j := by
    have hT : Rᵀ = R := by
      simp only [hR, transpose_mul, transpose_transpose, hQs, Matrix.mul_assoc]
    intro i j
    have := congrFun (congrFun hT i) j
    simpa using this
  have hRi : R * R = R := by
    simp only [hR, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᵀ (Q * U), hUU', Matrix.one_mul, ← Matrix.mul_assoc Q Q U, hQi]
  have hRt : ∑ j, R j j = k := by
    have : R.trace = Q.trace := by
      rw [hR, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hUU', Matrix.mul_one]
    simpa [Matrix.trace] using this.trans hQt
  have hRdiag : ∀ j, 0 ≤ R j j ∧ R j j ≤ 1 := by
    intro j
    have hsq : ∑ l, R j l ^ 2 = R j j := by
      have := congrFun (congrFun hRi j) j
      rw [Matrix.mul_apply] at this
      rw [← this]
      exact sum_congr rfl fun l _ => by rw [hRs l j, sq]
    have h0 : 0 ≤ R j j := by rw [← hsq]; exact sum_nonneg fun _ _ => sq_nonneg _
    have h1 : R j j ^ 2 ≤ ∑ l, R j l ^ 2 :=
      single_le_sum (s := univ) (f := fun l => R j l ^ 2) (fun l _ => sq_nonneg (R j l))
        (mem_univ j)
    exact ⟨h0, by nlinarith⟩
  -- the first `k` eigen-indices
  set e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let f : Fin k ↪ V := ⟨fun i => e (Fin.castLE hk i),
    fun a b hab => Fin.castLE_injective hk (e.injective hab)⟩
  set T0 := univ.map f with hT0
  have hev : ∀ j, ev j = hA.eigenvalues₀ (e.symm j) := fun j => rfl
  have hsumT : ∑ j ∈ T0, ev j = ∑ i : Fin k, hA.eigenvalues₀ (Fin.castLE hk i) := by
    rw [hT0, sum_map]
    refine sum_congr rfl fun i _ => ?_
    rw [hev]
    show hA.eigenvalues₀ (e.symm (e (Fin.castLE hk i))) = _
    rw [e.symm_apply_apply]
  have hcardT : #T0 = k := by rw [hT0, card_map, card_univ, Fintype.card_fin]
  have hsep : ∀ j ∈ T0, ∀ j' ∉ T0, ev j' ≤ ev j := by
    intro j hj j' hj'
    obtain ⟨i, -, rfl⟩ := mem_map.1 hj
    have hge : k ≤ (e.symm j').val := by
      by_contra hlt
      push_neg at hlt
      apply hj'
      refine mem_map.2 ⟨⟨(e.symm j').val, hlt⟩, mem_univ _, ?_⟩
      show e (Fin.castLE hk _) = j'
      rw [show Fin.castLE hk ⟨(e.symm j').val, hlt⟩ = e.symm j' from Fin.ext rfl,
        e.apply_symm_apply]
    rw [hev, hev]
    show hA.eigenvalues₀ (e.symm j') ≤ hA.eigenvalues₀ (e.symm (e (Fin.castLE hk i)))
    rw [e.symm_apply_apply]
    apply hA.eigenvalues₀_antitone
    show (Fin.castLE hk i).val ≤ (e.symm j').val
    simp only [Fin.val_castLE]
    omega
  set c : ℝ := if h : T0.Nonempty then T0.inf' h ev else ∑ j, |ev j| with hc
  have hc1 : ∀ j ∈ T0, c ≤ ev j := by
    intro j hj
    rw [hc, dif_pos ⟨j, hj⟩]
    exact inf'_le _ hj
  have hc2 : ∀ j ∉ T0, ev j ≤ c := by
    intro j hj
    by_cases hne : T0.Nonempty
    · rw [hc, dif_pos hne]
      exact le_inf' _ _ fun j' hj' => hsep j' hj' j hj
    · rw [hc, dif_neg hne]
      exact (le_abs_self _).trans
        (single_le_sum (f := fun j => |ev j|) (fun _ _ => abs_nonneg _) (mem_univ j))
  rw [htr, ← hsumT]
  exact sum_mul_le_of_sep (fun j => R j j) ev T0 c (fun j => (hRdiag j).1)
    (fun j => (hRdiag j).2) (by rw [hRt, hcardT]) hc1 hc2

/-- Edges of a chain graph lie inside the chain's first set and avoid the diagonal. -/
lemma IsChain.mem {k : ℕ} {S : Finset V} {G : V → V → Prop} (hG : IsChain k S G) :
    ∀ a b, G a b → a ∈ S ∧ b ∈ S ∧ a ≠ b := by
  induction hG with
  | zero S => intro a b h; exact h.elim
  | succ v hvS _ hTS _ ih =>
    intro a b h
    rcases h with (⟨rfl, hb, hbv⟩ | ⟨rfl, ha, hav⟩) | h
    · exact ⟨hvS, hb, Ne.symm hbv⟩
    · exact ⟨ha, hvS, hav⟩
    · obtain ⟨ha, hb, hab⟩ := ih a b h
      exact ⟨mem_of_mem_erase (hTS ha), mem_of_mem_erase (hTS hb), hab⟩

lemma IsChain.symm {k : ℕ} {S : Finset V} {G : V → V → Prop} (hG : IsChain k S G) :
    ∀ a b, G a b → G b a := by
  induction hG with
  | zero S => intro a b h; exact h
  | succ v _ _ _ _ ih =>
    intro a b h
    rcases h with (h | h) | h
    · exact Or.inl (Or.inr ⟨h.1, h.2.1, h.2.2⟩)
    · exact Or.inl (Or.inl ⟨h.1, h.2.1, h.2.2⟩)
    · exact Or.inr (ih a b h)

open Classical in
/-- `∑_{i,j} [star v S](i,j) X i j = 2 ∑_{j ∈ S \ {v}} X v j` for symmetric `X`. -/
lemma sum_star (v : V) (S : Finset V) (X : V → V → ℝ) (hX : ∀ i j, X j i = X i j) :
    ∑ i, ∑ j, (if star v S i j then X i j else 0) = 2 * ∑ j ∈ S.erase v, X v j := by
  have hvv : v ∉ S.erase v := fun h => ne_of_mem_erase h rfl
  have hpt : ∀ i j, (if star v S i j then X i j else 0) =
      (if i = v then (if j ∈ S.erase v then X v j else 0) else 0) +
      (if j = v then (if i ∈ S.erase v then X v i else 0) else 0) := by
    intro i j
    by_cases hi : i = v
    · rw [if_pos hi, hi, if_neg hvv, ite_self, add_zero]
      by_cases hj : j ∈ S.erase v
      · rw [if_pos hj, if_pos (show star v S v j from Or.inl ⟨rfl, mem_of_mem_erase hj, ne_of_mem_erase hj⟩)]
      · rw [if_neg hj, if_neg]
        rintro (⟨-, hjS, hjv⟩ | ⟨-, -, hvv'⟩)
        · exact hj (mem_erase.2 ⟨hjv, hjS⟩)
        · exact hvv' rfl
    · rw [if_neg hi, zero_add]
      by_cases hj : j = v
      · rw [if_pos hj, hj]
        by_cases hiS : i ∈ S.erase v
        · rw [if_pos hiS, if_pos (show star v S i v from Or.inr ⟨rfl, mem_of_mem_erase hiS, hi⟩),
            hX v i]
        · rw [if_neg hiS, if_neg]
          rintro (⟨h1, -⟩ | ⟨-, hiS', hiv⟩)
          · exact hi h1
          · exact hiS (mem_erase.2 ⟨hiv, hiS'⟩)
      · rw [if_neg hj, if_neg]
        rintro (⟨h1, -⟩ | ⟨h1, -⟩)
        · exact hi h1
        · exact hj h1
  have hA : ∑ i, ∑ j, (if i = v then (if j ∈ S.erase v then X v j else 0) else 0) =
      ∑ j ∈ S.erase v, X v j := by
    rw [sum_eq_single v (fun i _ hi => by simp [hi]) (by simp)]
    simp only [eq_self_iff_true, if_true, sum_ite_mem, univ_inter]
  have hB : ∑ i, ∑ j, (if j = v then (if i ∈ S.erase v then X v i else 0) else 0) =
      ∑ j ∈ S.erase v, X v j := by
    simp only [sum_ite_eq', mem_univ, if_true, sum_ite_mem, univ_inter]
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => hpt i j]
  simp only [sum_add_distrib]
  rw [hA, hB]
  ring

open Classical in
/-- **Lemma `lem:chain`(b)–(d)**: a `k`-chain carries a centered projection `P` of rank `k`,
supported on `S`, with `½ ∑_{ij ∈ Γ} a_ij = e(Γ) + k(k+1)/2`. -/
theorem IsChain.exists_proj {k : ℕ} {S : Finset V} {G : V → V → Prop} (hG : IsChain k S G) :
    ∃ P : Matrix V V ℝ, IsCenteredProj P ∧ P.trace = k ∧ (∀ a, a ∉ S → P a a = 0) ∧
      ∀ W : V → V → ℝ, (∀ i j, (G i j → W i j = 1) ∧ (¬ G i j → W i j = 0)) →
        ∑ i, ∑ j, W i j * gap P i j = ∑ i, ∑ j, W i j + k * (k + 1) := by
  induction hG with
  | zero S =>
    refine ⟨0, ⟨by simp, by simp, by simp⟩, by simp, fun a _ => rfl, fun W hW => ?_⟩
    have : ∀ i j, W i j = 0 := fun i j => (hW i j).2 id
    simp [this]
  | @succ k S T G v hvS hne hTS hG ih =>
    obtain ⟨P', hP', htr', hsupp', hsum'⟩ := ih
    have hGmem := hG.mem
    set N := S.erase v with hN
    set s : ℝ := (#S : ℝ) with hs
    have hNcard : (#N : ℝ) = s - 1 := by
      rw [hN, card_erase_of_mem hvS, hs, Nat.cast_sub (card_pos.2 ⟨v, hvS⟩)]; simp
    have hs2 : (2 : ℝ) ≤ s := by
      have : 1 ≤ #N := card_pos.2 hne
      have : (1 : ℝ) ≤ #N := by exact_mod_cast this
      linarith
    have hs0 : s ≠ 0 := by linarith
    have hs1 : s - 1 ≠ 0 := by linarith
    set u : V → ℝ := fun a => (if a = v then 1 else 0) - (if a ∈ S then 1 / s else 0) with hu
    set cc : ℝ := s / (s - 1) with hcc
    -- facts about `P'`
    have hP'out : ∀ a, a ∉ T → P' a a = 0 := hsupp'
    have hvT : v ∉ T := fun h => ne_of_mem_erase (hTS h) rfl
    have hP'zero : ∀ a, a ∉ T → ∀ b, P' a b = 0 ∧ P' b a = 0 := by
      intro a ha b
      have h1 := zero_row hP' (hP'out a ha) b
      exact ⟨h1, by rw [← hP'.apply_comm b a]; exact h1⟩
    have hP'u : ∀ a, ∑ l, P' a l * u l = 0 := by
      intro a
      simp only [hu, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq',
        mem_univ, if_true, sum_ite_mem, univ_inter]
      rw [(hP'zero v hvT a).2, zero_sub, neg_eq_zero, ← sum_mul]
      have : ∑ l ∈ S, P' a l = ∑ l, P' a l := by
        rw [← sum_subset (subset_univ S)]
        intro l _ hl
        exact (hP'zero l (fun h => hl (mem_of_mem_erase (hTS h))) a).2
      rw [this, hP'.row_sum, zero_mul]
    have hu_sum : ∑ l, u l = 0 := by
      simp only [hu, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, sum_ite_mem, univ_inter,
        sum_const, nsmul_eq_mul, ← hs]
      field_simp
      ring
    have hu_out : ∀ a, a ∉ S → u a = 0 := by
      intro a ha
      have hav : a ≠ v := fun h => ha (h ▸ hvS)
      simp [hu, hav, ha]
    have hu_sq : ∑ l, u l * u l = (s - 1) / s := by
      have hSu : ∑ l ∈ S, u l = 0 := by
        rw [sum_subset (subset_univ S) (fun l _ hl => hu_out l hl)]; exact hu_sum
      have huv : u v = 1 - 1 / s := by simp [hu, hvS]
      have e : ∀ l, u l * u l =
          (if l = v then u l else 0) - (if l ∈ S then u l * (1 / s) else 0) := by
        intro l
        have : u l * u l = u l * ((if l = v then 1 else 0) - (if l ∈ S then 1 / s else 0)) := rfl
        rw [this, mul_sub, mul_ite, mul_ite, mul_one, mul_zero]
      simp only [e, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, sum_ite_mem, univ_inter,
        ← sum_mul, hSu, zero_mul, sub_zero, huv]
      field_simp
      try ring
    have hu_T : ∀ a ∈ T, u a = -(1 / s) := by
      intro a ha
      have := hTS ha
      simp only [hu, if_neg (ne_of_mem_erase this), if_pos (mem_of_mem_erase this)]
      ring
    -- the projection
    set P : Matrix V V ℝ := Matrix.of fun a b => cc * (u a * u b) + P' a b with hP
    have hPapp : ∀ a b, P a b = cc * (u a * u b) + P' a b := fun a b => rfl
    have hccu : cc * ∑ l, u l * u l = 1 := by rw [hu_sq, hcc]; field_simp
    have hPc : IsCenteredProj P := by
      refine ⟨?_, ?_, ?_⟩
      · ext a b
        simp only [transpose_apply, hPapp, hP'.apply_comm a b]; ring
      · ext a b
        rw [Matrix.mul_apply]
        simp only [hPapp]
        have e : ∀ l, (cc * (u a * u l) + P' a l) * (cc * (u l * u b) + P' l b) =
            cc * (u a * u b) * (cc * (u l * u l)) + cc * u a * (P' b l * u l)
              + cc * u b * (P' a l * u l) + P' a l * P' l b := by
          intro l; rw [hP'.apply_comm l b]; ring
        simp only [e, sum_add_distrib, ← mul_sum, hP'u, mul_zero, add_zero]
        rw [hccu, mul_one, hP'.mul_self_apply]
      · funext a
        simp only [mulVec, dotProduct, hPapp, Pi.one_apply, mul_one, sum_add_distrib,
          Pi.zero_apply]
        rw [hP'.row_sum, add_zero, ← mul_sum, ← mul_sum, hu_sum, mul_zero, mul_zero]
    -- gap decomposition
    have hgapP : ∀ a b, gap P a b = cc * (u a - u b) ^ 2 + gap P' a b := by
      intro a b; unfold gap; simp only [hPapp]; ring
    refine ⟨P, hPc, ?_, ?_, ?_⟩
    · simp only [Matrix.trace, Matrix.diag, hPapp, sum_add_distrib, ← mul_sum]
      rw [hccu]
      have : ∑ i, P' i i = k := by simpa [Matrix.trace] using htr'
      rw [this]; push_cast; ring
    · intro a ha
      rw [hPapp, hu_out a ha, hP'out a (fun h => ha (mem_of_mem_erase (hTS h)))]; ring
    · intro W hW
      have hdisj : ∀ i j, star v S i j → ¬ G i j := by
        intro i j hst hg
        obtain ⟨hi, hj, -⟩ := hGmem i j hg
        rcases hst with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact hvT hi
        · exact hvT hj
      set Wst : V → V → ℝ := fun i j => if star v S i j then 1 else 0 with hWst
      set W' : V → V → ℝ := fun i j => W i j - Wst i j with hW'
      have hW'spec : ∀ i j, (G i j → W' i j = 1) ∧ (¬ G i j → W' i j = 0) := by
        intro i j
        constructor
        · intro hg
          simp only [hW', hWst, if_neg (fun h => hdisj i j h hg), (hW i j).1 (Or.inr hg),
            sub_zero]
        · intro hg
          by_cases hst : star v S i j
          · simp only [hW', hWst, if_pos hst, (hW i j).1 (Or.inl hst), sub_self]
          · simp only [hW', hWst, if_neg hst, (hW i j).2 (fun h => h.elim hst hg), sub_zero]
      have hWdec : ∀ i j, W i j = Wst i j + W' i j := fun i j => by simp only [hW']; ring
      have hsumW : ∑ i, ∑ j, W i j = ∑ i, ∑ j, Wst i j + ∑ i, ∑ j, W' i j := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => hWdec i j
      have hsumWg : ∑ i, ∑ j, W i j * gap P i j =
          ∑ i, ∑ j, Wst i j * gap P i j + ∑ i, ∑ j, W' i j * gap P i j := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => by rw [hWdec i j, add_mul]
      -- the `G` part
      have hGpart : ∑ i, ∑ j, W' i j * gap P i j = ∑ i, ∑ j, W' i j * gap P' i j := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        by_cases hg : G i j
        · obtain ⟨hi, hj, -⟩ := hGmem i j hg
          rw [hgapP, hu_T i hi, hu_T j hj]; ring
        · rw [(hW'spec i j).2 hg, zero_mul, zero_mul]
      -- the star part
      have hst1 : ∑ i, ∑ j, Wst i j = 2 * (s - 1) := by
        have := sum_star v S (fun _ _ => (1 : ℝ)) (fun _ _ => rfl)
        simp only [sum_const, nsmul_eq_mul, mul_one] at this
        rw [← hN, hNcard] at this
        exact this
      have hst2 : ∑ i, ∑ j, Wst i j * gap P i j = 2 * ∑ j ∈ N, gap P v j := by
        have := sum_star v S (fun i j => gap P i j) (fun i j => hPc.gap_comm i j)
        rw [← hN] at this
        rw [← this]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        simp only [hWst, ite_mul, one_mul, zero_mul]
      have hstar : ∑ j ∈ N, gap P v j = s + (k : ℝ) := by
        have hpt : ∀ j ∈ N, gap P v j = cc + P' j j := by
          intro j hj
          rw [hgapP]
          have hjv : j ≠ v := ne_of_mem_erase hj
          have huv : u v - u j = 1 := by
            simp only [hu, if_pos rfl, if_neg hjv, if_pos hvS, if_pos (mem_of_mem_erase hj),
              ite_true]
            ring
          rw [huv]
          unfold gap
          rw [(hP'zero v hvT v).1, (hP'zero v hvT j).1]
          ring
        rw [sum_congr rfl hpt, sum_add_distrib, sum_const, nsmul_eq_mul, hNcard, hcc]
        have : ∑ j ∈ N, P' j j = ∑ j, P' j j := by
          rw [← sum_subset (subset_univ N)]
          intro l _ hl
          exact hP'out l (fun h => hl (hTS h))
        rw [this]
        have : ∑ i, P' i i = k := by simpa [Matrix.trace] using htr'
        rw [this]
        field_simp
        try ring
      rw [hsumWg, hsumW, hGpart, hsum' W' hW'spec, hst2, hstar, hst1]
      push_cast
      ring

/-- **Sufficiency** (Corollary `cor:eq`, Lemma `lem:chain`(d)): if `W` is the 0/1 adjacency
matrix of a `k`-chain graph, then `λ₁ + ⋯ + λ_k = m_W + k(k+1)/2`. -/
theorem weighted_brouwer_eq_of_chain {W : Matrix V V ℝ} (hW : IsWeight W) (k : ℕ)
    (hk : k ≤ Fintype.card V) {S : Finset V} {G : V → V → Prop} (hG : IsChain k S G)
    (hWG : ∀ u v, W u v = 1 ↔ G u v) (h01 : ∀ u v, W u v = 0 ∨ W u v = 1) :
    ∑ i : Fin k, (lap_isHermitian hW).eigenvalues₀ (Fin.castLE hk i) =
      (∑ u, ∑ v, W u v) / 2 + (k : ℝ) * (k + 1) / 2 := by
  refine le_antisymm (weighted_brouwer hW k hk) ?_
  obtain ⟨P, hP, htr, -, hsum⟩ := hG.exists_proj
  have hKF := trace_mul_le_sum_eigenvalues₀ (lap_isHermitian hW) hP.symm hP.idem k hk htr
  rw [trace_mul_lap hP.apply_comm hW.symm] at hKF
  have hspec : ∀ i j, (G i j → W i j = 1) ∧ (¬ G i j → W i j = 0) := by
    intro i j
    refine ⟨(hWG i j).2, fun hg => ?_⟩
    rcases h01 i j with h | h
    · exact h
    · exact absurd ((hWG i j).1 h) hg
  rw [hsum W hspec] at hKF
  linarith

/-- **Corollary `cor:eq`** (full characterization): for weights in `[0,1]` and `k ≤ n`,
`λ₁ + ⋯ + λ_k = m_W + k(k+1)/2` iff `W` is the 0/1 adjacency matrix of the graph `Γ` of a
`k`-chain (equivalently, by Lemma `lem:chain`(a), of a threshold graph with clique number
`k+1`). -/
theorem weighted_brouwer_eq_iff {W : Matrix V V ℝ} (hW : IsWeight W) (k : ℕ)
    (hk : k ≤ Fintype.card V) :
    ∑ i : Fin k, (lap_isHermitian hW).eigenvalues₀ (Fin.castLE hk i) =
        (∑ u, ∑ v, W u v) / 2 + (k : ℝ) * (k + 1) / 2 ↔
      ∃ S : Finset V, ∃ G : V → V → Prop, IsChain k S G ∧
        (∀ u v, W u v = 0 ∨ W u v = 1) ∧ ∀ u v, u ≠ v → (W u v = 1 ↔ G u v) := by
  constructor
  · exact weighted_brouwer_eq_chain hW k hk
  · rintro ⟨S, G, hG, h01, hWG⟩
    refine weighted_brouwer_eq_of_chain hW k hk hG (fun u v => ?_) h01
    by_cases huv : u = v
    · subst huv
      rw [hW.diag]
      exact ⟨fun h => absurd h zero_ne_one, fun h => absurd rfl (hG.mem u u h).2.2⟩
    · exact hWG u v huv

end Brouwer.Weighted
