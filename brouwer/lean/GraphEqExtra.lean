import GraphEqSplit

/-!
# Two further equality statements

* `weighted_brouwer_any_eq_clique` (Theorem `thm:anyw`, equality case): for `w = c ·` (edge set
  of `K_{k+1}` on a vertex set `T`, `|T| = k + 1`) plus isolated vertices,
  `λ₁ + ⋯ + λ_k = m_W + top_{C(k+1,2)}(w)`.
* `proj_eq_specProj`: if `λ_t ≥ c + 1` for `t ≤ k` and `λ_{k+1} ≤ c`, the only orthogonal
  projection `P` of trace `k` with `tr (P A) = λ₁ + ⋯ + λ_k` is the spectral projection
  `specProj hA c` of `A` onto the eigenvalues `> c`.
* `chain_proj_eq_spec` (Lemma `lem:chain`(c)): for the graph of a `k`-chain, the chain
  projection `P_Γ` of `IsChain.exists_proj` equals the spectral projection of `L_Γ` onto the
  eigenvalues `> k`; in fact every projection of trace `k` with
  `tr (P L_Γ) = e(Γ) + C(k+1,2)` equals it.
-/

open Finset Matrix

namespace Brouwer.Weighted

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Equality in `thm:anyw` for `c · K_{k+1}` -/

/-- **Theorem `thm:anyw`, equality case**: `w = c · E(K_{k+1})` on `T`, `|T| = k + 1`, `c ≥ 0`,
all other pairs `0`. Then `λ₁ + ⋯ + λ_k = m_W + top_{C(k+1,2)}(w)`. -/
theorem weighted_brouwer_any_eq_clique {W : Matrix V V ℝ} (hW : IsNNWeight W) (T : Finset V)
    (k : ℕ) (hT : #T = k + 1) (c : ℝ) (hc : 0 ≤ c)
    (hWT : ∀ u v, W u v = if u ∈ T ∧ v ∈ T ∧ u ≠ v then c else 0)
    (hk : k ≤ Fintype.card V) :
    ∑ i : Fin k, hW.isHermitian.eigenvalues₀ (Fin.castLE hk i) =
      (∑ u, ∑ v, W u v) / 2 + topSum W ((k + 1).choose 2) := by
  have hup := weighted_brouwer_any_topSum hW k hk
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  -- the total weight
  have hrow : ∀ u, ∑ v, W u v = if u ∈ T then c * k else 0 := by
    intro u
    by_cases hu : u ∈ T
    · rw [if_pos hu]
      have e : ∀ v, W u v = if v ∈ T.erase u then c else 0 := by
        intro v
        rw [hWT]
        by_cases hv : v ∈ T
        · by_cases huv : u = v
          · subst huv; simp
          · rw [if_pos ⟨hu, hv, huv⟩, if_pos (mem_erase.2 ⟨Ne.symm huv, hv⟩)]
        · rw [if_neg (fun h => hv h.2.1), if_neg (fun h => hv (mem_of_mem_erase h))]
      rw [sum_congr rfl fun v _ => e v, sum_ite_mem, univ_inter, sum_const,
        card_erase_of_mem hu, hT, nsmul_eq_mul]
      simp only [Nat.add_sub_cancel]
      ring
    · rw [if_neg hu]
      exact sum_eq_zero fun v _ => by rw [hWT, if_neg (fun h => hu h.1)]
  have hsum : ∑ u, ∑ v, W u v = ((k : ℝ) + 1) * (c * k) := by
    rw [sum_congr rfl fun u _ => hrow u, sum_ite_mem, univ_inter, sum_const, hT, nsmul_eq_mul]
    push_cast
    ring
  -- `top ≤ c · C(k+1,2)`
  have hch : (((k + 1).choose 2 : ℕ) : ℝ) = ((k : ℝ) + 1) * k / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  have htop : topSum W ((k + 1).choose 2) ≤ c * (((k + 1).choose 2 : ℕ) : ℝ) := by
    unfold topSum
    refine Finset.sup'_le _ _ fun s hs => ?_
    have hs' : #s ≤ (k + 1).choose 2 := (mem_filter.1 hs).2
    have h1 : ∀ e ∈ s, edgeWt W e ≤ c := by
      intro e _
      induction e using Sym2.ind with
      | _ a b =>
        rw [edgeWt_mk, hWT, hWT]
        split_ifs <;> linarith
    calc ∑ e ∈ s, edgeWt W e ≤ ∑ _e ∈ s, c := sum_le_sum h1
      _ = #s * c := by rw [sum_const, nsmul_eq_mul]
      _ ≤ c * (((k + 1).choose 2 : ℕ) : ℝ) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs') hc
  -- the projection `C_T = I_T - J_T/(k+1)`
  set a : ℝ := 1 / ((k : ℝ) + 1) with ha
  have ha1 : ((k : ℝ) + 1) * a = 1 := by rw [ha]; field_simp
  let Q : Matrix V V ℝ := Matrix.of fun i j =>
    if i ∈ T ∧ j ∈ T then (if i = j then 1 else 0) - a else 0
  have hQapp : ∀ i j, Q i j = if i ∈ T ∧ j ∈ T then (if i = j then 1 else 0) - a else 0 :=
    fun i j => rfl
  have hQsym : ∀ i j, Q j i = Q i j := by
    intro i j
    simp only [hQapp]
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;>
      simp only [hi, hj, and_true, true_and, and_false, false_and, if_true, if_false]
    by_cases hij : i = j
    · subst hij; rfl
    · rw [if_neg (Ne.symm hij), if_neg hij]
  have hQs : Qᵀ = Q := by ext i j; simp only [transpose_apply]; exact hQsym i j
  have hQQ : Q * Q = Q := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hij : i ∈ T ∧ j ∈ T
    · have pt : ∀ l, Q i l * Q l j = if l ∈ T then
          ((if l = i then (if i = j then 1 else 0) else 0) - a * (if l = i then 1 else 0) -
            a * (if l = j then 1 else 0) + a ^ 2) else 0 := by
        intro l
        by_cases hl : l ∈ T
        · simp only [hQapp, hij.1, hij.2, hl, and_self, if_true]
          by_cases h1 : l = i <;> by_cases h2 : l = j
          · subst h1; subst h2; simp; ring
          · subst h1
            simp only [if_true, if_neg h2, if_neg (Ne.symm h2)]; ring
          · subst h2
            simp only [if_true, if_neg h1, if_neg (Ne.symm h1)]; ring
          · simp only [if_neg h1, if_neg h2, if_neg (Ne.symm h1)]; ring
        · simp only [hQapp, hl, and_false, false_and, if_false, mul_zero]
      rw [sum_congr rfl fun l _ => pt l, sum_ite_mem, univ_inter]
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq', if_pos hij.1,
        if_pos hij.2, sum_const, hT, nsmul_eq_mul]
      simp only [hQapp, if_pos hij]
      have : ((k + 1 : ℕ) : ℝ) * a ^ 2 = a := by
        push_cast; rw [sq, ← mul_assoc, ha1, one_mul]
      rw [this]
      ring
    · simp only [hQapp, if_neg hij]
      refine sum_eq_zero fun l _ => ?_
      by_cases hi : i ∈ T
      · have hj : j ∉ T := fun hj => hij ⟨hi, hj⟩
        simp only [hj, and_false, if_false, mul_zero]
      · simp only [hi, false_and, if_false, zero_mul]
  have hQt : Q.trace = k := by
    simp only [Matrix.trace, Matrix.diag, hQapp, and_self, if_true, eq_self_iff_true]
    rw [sum_ite_mem, univ_inter, sum_const, hT, nsmul_eq_mul]
    push_cast
    linarith
  have hgap : ∀ i j, W i j * gap Q i j = 2 * W i j := by
    intro i j
    rw [hWT]
    by_cases h : i ∈ T ∧ j ∈ T ∧ i ≠ j
    · rw [if_pos h]
      simp only [gap, hQapp, h.1, h.2.1, and_self, if_true, if_neg h.2.2]
      ring
    · rw [if_neg h]; ring
  have hKF := trace_mul_le_sum_eigenvalues₀ hW.isHermitian hQs hQQ k hk hQt
  rw [trace_mul_lap hQsym hW.symm] at hKF
  simp only [hgap, ← mul_sum] at hKF
  rw [hsum] at hKF hup ⊢
  rw [hch] at htop
  apply le_antisymm hup
  nlinarith

/-! ### Uniqueness of the Ky Fan maximizer under a spectral gap -/

/-- The spectral projection of a real symmetric `A` onto its eigenvalues `> c`. -/
noncomputable def specProj {A : Matrix V V ℝ} (hA : A.IsHermitian) (c : ℝ) : Matrix V V ℝ :=
  (hA.eigenvectorUnitary : Matrix V V ℝ) *
    diagonal (fun j => if j ∈ univ.filter (fun j => c < hA.eigenvalues j) then (1 : ℝ) else 0) *
    (hA.eigenvectorUnitary : Matrix V V ℝ)ᵀ

/-- **Uniqueness of the spectral projection**: if `λ_t ≥ c + 1` for `t < k` and `λ_k ≤ c`
(0-indexed), then every orthogonal projection `P` of trace `k` with
`tr (P A) = λ₁ + ⋯ + λ_k` is the spectral projection onto the eigenvalues `> c`. -/
theorem proj_eq_specProj {A : Matrix V V ℝ} (hA : A.IsHermitian) (k : ℕ)
    (hk : k ≤ Fintype.card V) (c : ℝ)
    (hg1 : ∀ t : Fin k, c + 1 ≤ hA.eigenvalues₀ (Fin.castLE hk t))
    (hg2 : ∀ h : k < Fintype.card V, hA.eigenvalues₀ ⟨k, h⟩ ≤ c)
    {P : Matrix V V ℝ} (hPs : Pᵀ = P) (hPi : P * P = P) (hPt : P.trace = k)
    (hPA : (P * A).trace = ∑ i : Fin k, hA.eigenvalues₀ (Fin.castLE hk i)) :
    P = specProj hA c := by
  obtain ⟨hUU, hUU', hA'⟩ := spectral_real hA
  set U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ) with hUdef
  obtain ⟨hRs, hRi, hRt⟩ := proj_of_orthogonal hUU (univ.filter fun j => c < hA.eigenvalues j)
  set g : V → ℝ := fun j =>
    if j ∈ univ.filter (fun j => c < hA.eigenvalues j) then (1 : ℝ) else 0 with hgdef
  have hRdef : specProj hA c = U * diagonal g * Uᵀ := rfl
  rw [hRdef]
  set R := U * diagonal g * Uᵀ with hR
  -- the index set of the top `k` eigenvalues
  set e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hmem : ∀ j, j ∈ univ.filter (fun j => c < hA.eigenvalues j) ↔ (e.symm j).val < k := by
    intro j
    rw [mem_filter]
    simp only [mem_univ, true_and]
    show c < hA.eigenvalues₀ (e.symm j) ↔ _
    constructor
    · intro h
      by_contra hge
      push_neg at hge
      have hkn : k < Fintype.card V := lt_of_le_of_lt hge (e.symm j).isLt
      have := hA.eigenvalues₀_antitone
        (show (⟨k, hkn⟩ : Fin (Fintype.card V)) ≤ e.symm j from Fin.le_iff_val_le_val.2 hge)
      linarith [hg2 hkn]
    · intro h
      have h1 := hg1 ⟨(e.symm j).val, h⟩
      have heq : Fin.castLE hk ⟨(e.symm j).val, h⟩ = e.symm j := Fin.ext rfl
      rw [heq] at h1
      linarith
  have hlow : ∀ j, j ∈ univ.filter (fun j => c < hA.eigenvalues j) ↔
      e.symm j ∈ lowSet (Fintype.card V) k := by
    intro j
    rw [hmem]
    simp [lowSet]
  have hcard : #(univ.filter fun j => c < hA.eigenvalues j) = k := by
    rw [Finset.card_equiv e.symm hlow, card_lowSet hk]
  have hsumT : ∑ j ∈ univ.filter (fun j => c < hA.eigenvalues j), hA.eigenvalues j =
      ∑ i : Fin k, hA.eigenvalues₀ (Fin.castLE hk i) := by
    rw [Split.sum_castLE_eq_lowSet]
    exact Finset.sum_equiv e.symm hlow (fun j _ => rfl)
  -- the diagonal of `Uᵀ P U`
  set D : Matrix V V ℝ := Uᵀ * P * U with hD
  have htrf : ∀ f : V → ℝ, (P * (U * diagonal f * Uᵀ)).trace = ∑ j, D j j * f j := by
    intro f
    calc (P * (U * diagonal f * Uᵀ)).trace = ((P * U * diagonal f) * Uᵀ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Uᵀ * (P * U * diagonal f)).trace := trace_mul_comm _ _
      _ = (D * diagonal f).trace := by simp only [hD, Matrix.mul_assoc]
      _ = ∑ j, D j j * f j := by simp [Matrix.trace, Matrix.diag, mul_diagonal]
  have hDs : ∀ i j, D j i = D i j := by
    have hT : Dᵀ = D := by
      simp only [hD, transpose_mul, transpose_transpose, hPs, Matrix.mul_assoc]
    intro i j
    have := congrFun (congrFun hT i) j
    simpa using this
  have hDi : D * D = D := by
    simp only [hD, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᵀ (P * U), hUU', Matrix.one_mul, ← Matrix.mul_assoc P P U, hPi]
  have hDt : ∑ j, D j j = k := by
    have : D.trace = P.trace := by
      rw [hD, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hUU', Matrix.mul_one]
    simpa [Matrix.trace] using this.trans hPt
  have hD01 : ∀ j, 0 ≤ D j j ∧ D j j ≤ 1 := by
    intro j
    have hsq : ∑ l, D j l ^ 2 = D j j := by
      have := congrFun (congrFun hDi j) j
      rw [Matrix.mul_apply] at this
      rw [← this]
      exact sum_congr rfl fun l _ => by rw [hDs l j, sq]
    have h0 : 0 ≤ D j j := by rw [← hsq]; exact sum_nonneg fun _ _ => sq_nonneg _
    have h1 : D j j ^ 2 ≤ ∑ l, D j l ^ 2 :=
      single_le_sum (s := univ) (f := fun l => D j l ^ 2) (fun l _ => sq_nonneg (D j l))
        (mem_univ j)
    exact ⟨h0, by nlinarith⟩
  -- `tr (P A) = ∑ d_j λ_j`
  have hPA' : ∑ j, D j j * hA.eigenvalues j = ∑ i : Fin k, hA.eigenvalues₀ (Fin.castLE hk i) := by
    rw [← hPA, ← htrf]
    conv_rhs => rw [hA']
  have hind : ∀ f : V → ℝ, ∑ j, g j * f j =
      ∑ j ∈ univ.filter (fun j => c < hA.eigenvalues j), f j := by
    intro f
    simp only [hgdef, ite_mul, one_mul, zero_mul]
    rw [sum_ite_mem, univ_inter]
  -- `∑_{top} d_j = k`
  have hg01 : ∀ j, g j = 0 ∨ g j = 1 := fun j => by simp only [hgdef]; split_ifs <;> simp
  have hpt : ∀ j, (c + 1) * (g j - D j j) + D j j * (1 - g j) ≤
      g j * hA.eigenvalues j - D j j * hA.eigenvalues j := by
    intro j
    obtain ⟨d0, d1⟩ := hD01 j
    by_cases hj : j ∈ univ.filter (fun j => c < hA.eigenvalues j)
    · have hgj : g j = 1 := by simp only [hgdef]; rw [if_pos hj]
      have hev : c + 1 ≤ hA.eigenvalues j := by
        have := (hmem j).1 hj
        have h1 := hg1 ⟨(e.symm j).val, this⟩
        have heq : Fin.castLE hk ⟨(e.symm j).val, this⟩ = e.symm j := Fin.ext rfl
        rw [heq] at h1
        exact h1
      rw [hgj]
      nlinarith
    · have hgj : g j = 0 := by simp only [hgdef]; rw [if_neg hj]
      have hev : hA.eigenvalues j ≤ c := by
        rw [mem_filter] at hj
        push_neg at hj
        exact hj (mem_univ _)
      rw [hgj]
      nlinarith
  have hsumpt := sum_le_sum fun j (_ : j ∈ univ) => hpt j
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, mul_sub, mul_one] at hsumpt
  have hg_sum : ∑ j, g j = k := by
    have := hind (fun _ => 1)
    simp only [mul_one] at this
    rw [this, sum_const, hcard, nsmul_eq_mul, mul_one]
  have hgev : ∑ j, g j * hA.eigenvalues j = ∑ i : Fin k, hA.eigenvalues₀ (Fin.castLE hk i) := by
    rw [hind, hsumT]
  rw [hg_sum, hDt, hgev, hPA'] at hsumpt
  have hDg_le : ∑ j, D j j * g j ≤ k := by
    rw [← hDt]
    exact sum_le_sum fun j _ => by
      rcases hg01 j with h | h <;> rw [h] <;> nlinarith [(hD01 j).1]
  have hPR : (P * R).trace = k := by
    rw [hR, htrf]
    linarith
  -- Frobenius: `‖P - R‖² = tr P + tr R - 2 tr (P R) = 0`
  have hRP : (R * P).trace = k := by rw [trace_mul_comm, hPR]
  set M := P - R with hM
  have hMs : ∀ i j, M j i = M i j := by
    intro i j
    have h1 := congrFun (congrFun hPs i) j
    have h2 := congrFun (congrFun hRs i) j
    simp only [transpose_apply] at h1 h2
    simp only [hM, Matrix.sub_apply, h1, h2]
  have hMM : (M * M).trace = 0 := by
    have : M * M = P * P - P * R - R * P + R * R := by
      rw [hM]; simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [this, hPi, hRi, trace_add, trace_sub, trace_sub, hPt, hPR, hRP, hRt, hcard]
    ring
  have hzero : ∀ i j, M i j = 0 := by
    have h : ∑ i, ∑ j, M i j ^ 2 = 0 := by
      rw [← hMM]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hMs i j, sq]
    intro i j
    have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => sq_nonneg (M i j))).1
      h i (mem_univ i)
    have hij := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (M i j))).1 hi j (mem_univ j)
    exact (pow_eq_zero_iff two_ne_zero).1 hij
  have : M = 0 := by ext i j; exact hzero i j
  exact sub_eq_zero.1 this

open Classical in
/-- **Lemma `lem:chain`(c)**: for the 0/1 matrix `W` of the graph of a `k`-chain, every
orthogonal projection of trace `k` with `tr (P L_W) = e(Γ) + C(k+1,2)` equals the spectral
projection of `L_W` onto the eigenvalues `> k`; in particular the chain projection `P_Γ` of
`IsChain.exists_proj` (centered, trace `k`, supported on `S`, `∑ W a = ∑ W + k(k+1)`) is
that spectral projection. -/
theorem chain_proj_eq_spec {W : Matrix V V ℝ} (hW : IsWeight W) {k : ℕ} {S : Finset V}
    {G : V → V → Prop} (hG : IsChain k S G) (hWG : ∀ u v, W u v = if G u v then 1 else 0)
    (hk : k ≤ Fintype.card V) :
    (∀ P : Matrix V V ℝ, Pᵀ = P → P * P = P → P.trace = k →
        (P * lap W).trace = (∑ u, ∑ v, W u v) / 2 + (k : ℝ) * (k + 1) / 2 →
        P = specProj (lap_isHermitian hW) k) ∧
    ∃ P : Matrix V V ℝ, IsCenteredProj P ∧ P.trace = k ∧ (∀ a, a ∉ S → P a a = 0) ∧
      ∑ i, ∑ j, W i j * gap P i j = ∑ i, ∑ j, W i j + k * (k + 1) ∧
      P = specProj (lap_isHermitian hW) k := by
  obtain ⟨-, -, -, hlow, -, hhigh⟩ := chain_spectrum hW hG hWG hk
  have hWG' : ∀ u v, W u v = 1 ↔ G u v := by
    intro u v; rw [hWG]; split_ifs with h <;> simp [h]
  have h01 : ∀ u v, W u v = 0 ∨ W u v = 1 := by
    intro u v; rw [hWG]; split_ifs <;> simp
  have hS := weighted_brouwer_eq_of_chain hW k hk hG hWG' h01
  have key : ∀ P : Matrix V V ℝ, Pᵀ = P → P * P = P → P.trace = k →
      (P * lap W).trace = (∑ u, ∑ v, W u v) / 2 + (k : ℝ) * (k + 1) / 2 →
      P = specProj (lap_isHermitian hW) k := by
    intro P hPs hPi hPt hPL
    exact proj_eq_specProj (lap_isHermitian hW) k hk k (fun t => hlow t) hhigh hPs hPi hPt
      (by rw [hPL, hS])
  refine ⟨key, ?_⟩
  obtain ⟨P, hP, htr, hsupp, hsum⟩ := hG.exists_proj
  have hspec : ∀ i j, (G i j → W i j = 1) ∧ (¬ G i j → W i j = 0) := by
    intro i j
    refine ⟨(hWG' i j).2, fun hg => ?_⟩
    rw [hWG, if_neg hg]
  have hsumW := hsum W hspec
  refine ⟨P, hP, htr, hsupp, hsumW, key P hP.symm hP.idem htr ?_⟩
  rw [trace_mul_lap hP.apply_comm hW.symm, hsumW]
  ring

end Brouwer.Weighted
