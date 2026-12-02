import Duality
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Superlinear violations of `ε_k ≤ k + ν_k`: blow-ups of Paley graphs

Formalization of `brower/directions/11_second_pass.md` §4 (Theorem 4.2, Corollary 4.3).

For a finite simple graph `G` on `W` (`n = |W|`, `m = |E(G)|`):
* `topLap G k hk` = `S_k(L)`, the sum of the `k` largest Laplacian eigenvalues
  (Mathlib's antitone `eigenvalues₀`);
* `eps G k hk = S_k(L) - m` (= `ε_k`);
* `eIn G U` = number of edges of `G` with both ends in `U`;
* `nu G k = max_{|U| = k} eIn G U` (= `ν_k`).

Main results.
* `blowup_bound` (Theorem 4.2, test-subspace form): `Γ` `d`-regular on `N` vertices, `s ≥ 1`,
  `R` any orthogonal projection on `ℝ^V` of trace `j`, `G = Γ[K̄_s]`, `k + j = N s`:
  `ε_k(G) - k - ν_k(G) ≥ s (tr(R A_Γ) - N) - j(j-1)/2 + j`.
* `blowup_bound_eig` (Theorem 4.2): the same with `tr(R A_Γ)` replaced by `θ₁ + ⋯ + θ_j`,
  the `j` largest adjacency eigenvalues of `Γ` (no sign condition on `θ_j` is needed for
  the inequality).
* `paley_blowup` (Corollary 4.3): for a prime `q ≡ 1 (mod 4)`, the Paley graph `P(q)`,
  `s ≥ 1` and `k = q s - (q+1)/2`:
  `ε_k - k - ν_k ≥ s((q-1)(√q+1)/4 - q) - (q²-1)/8 + (q+1)/2`.
* `paley_eigenvalue`: every adjacency eigenvalue of `P(q)` is `(q-1)/2` or `(-1 ± √q)/2`;
  `paley_topSum_ge`: the `(q+1)/2` largest ones sum to at least `(q-1)(√q+1)/4`.
* `paley_explicit`: with `r = ⌊√q⌋ ≥ 2501`, `s = 2r`: `ε_k - k - ν_k ≥ 0.374 q² ≥ 0.148 k^{4/3}`.
* `exists_regular_k43`, `infinite_k43`: for infinitely many `k` there is a regular graph with
  `ε_k - k - ν_k ≥ 0.148 · k^{4/3}`.
-/

open Finset Matrix

namespace Brouwer.Paley

/-! ### Definitions and general tools -/

section General

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- `S_k(L)`: the sum of the `k` largest Laplacian eigenvalues. -/
noncomputable def topLap (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ)
    (hk : k ≤ Fintype.card W) : ℝ :=
  ∑ i : Fin k, (G.isHermitian_lapMatrix ℝ).eigenvalues₀ (Fin.castLE hk i)

/-- `ε_k = S_k(L) - m`. -/
noncomputable def eps (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ)
    (hk : k ≤ Fintype.card W) : ℝ :=
  topLap G k hk - #G.edgeFinset

/-- `e(G[U])`: the number of edges with both ends in `U`. -/
def eIn (G : SimpleGraph W) [DecidableRel G.Adj] (U : Finset W) : ℕ :=
  #(G.edgeFinset.filter (· ∈ U.sym2))

/-- `ν_k = max_{|U| = k} e(G[U])`. -/
def nu (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  ((univ : Finset W).powersetCard k).sup (eIn G)

/-- The edges of `G` inside `U`, as a graph on `W`. -/
def inside (G : SimpleGraph W) (U : Finset W) : SimpleGraph W where
  Adj u v := G.Adj u v ∧ u ∈ U ∧ v ∈ U
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

instance (G : SimpleGraph W) [DecidableRel G.Adj] (U : Finset W) :
    DecidableRel (inside G U).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ u ∈ U ∧ v ∈ U))

lemma inside_edgeFinset (G : SimpleGraph W) [DecidableRel G.Adj] (U : Finset W) :
    (inside G U).edgeFinset = G.edgeFinset.filter (· ∈ U.sym2) := by
  ext e
  induction e using Sym2.ind with
  | h x y =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_filter, mk_mem_sym2_iff]
    exact Iff.rfl

lemma adj_entry_symm (G : SimpleGraph W) [DecidableRel G.Adj] (u v : W) :
    G.adjMatrix ℝ u v = G.adjMatrix ℝ v u := by
  simp only [SimpleGraph.adjMatrix_apply, G.adj_comm]

lemma two_mul_eIn (G : SimpleGraph W) [DecidableRel G.Adj] (U : Finset W) :
    (2 * eIn G U : ℝ) = ∑ u ∈ U, ∑ v ∈ U, G.adjMatrix ℝ u v := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (inside G U).sum_degrees_eq_twice_card_edges
  rw [inside_edgeFinset] at h
  push_cast at h
  unfold eIn
  rw [← h]
  simp only [(inside G U).degree_eq_sum_if_adj (R := ℝ)]
  rw [← Fintype.sum_ite_mem U]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : u ∈ U
  · rw [if_pos hu, ← Fintype.sum_ite_mem U]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ U
    · rw [if_pos hv, SimpleGraph.adjMatrix_apply]
      by_cases huv : G.Adj u v
      · rw [if_pos huv, if_pos (show (inside G U).Adj u v from ⟨huv, hu, hv⟩)]
      · rw [if_neg huv, if_neg (show ¬ (inside G U).Adj u v from fun h => huv h.1)]
    · rw [if_neg hv, if_neg (show ¬ (inside G U).Adj u v from fun h => hv h.2.2)]
  · rw [if_neg hu]
    exact sum_eq_zero fun v _ => if_neg (show ¬ (inside G U).Adj u v from fun h => hu h.2.1)

lemma rowsum (G : SimpleGraph W) [DecidableRel G.Adj] {D : ℕ} (hG : G.IsRegularOfDegree D)
    (u : W) : ∑ v, G.adjMatrix ℝ u v = D := by
  have h1 : (D : ℝ) = (G.degree u : ℝ) := by rw [hG u]
  rw [h1, G.degree_eq_sum_if_adj (R := ℝ)]
  simp only [SimpleGraph.adjMatrix_apply]

lemma two_mul_card_edges (G : SimpleGraph W) [DecidableRel G.Adj] {D : ℕ}
    (hG : G.IsRegularOfDegree D) : (2 * #G.edgeFinset : ℝ) = Fintype.card W * D := by
  have h := congrArg (Nat.cast : ℕ → ℝ) G.sum_degrees_eq_twice_card_edges
  push_cast at h
  rw [← h]
  simp only [hG _, sum_const, card_univ, nsmul_eq_mul]

lemma sum_block_le (G : SimpleGraph W) [DecidableRel G.Adj] (X : Finset W) :
    ∑ u ∈ X, ∑ v ∈ X, G.adjMatrix ℝ u v ≤ (#X : ℝ) * (#X - 1) := by
  have h : ∀ u ∈ X, ∑ v ∈ X, G.adjMatrix ℝ u v ≤ (#X : ℝ) - 1 := by
    intro u hu
    rw [← sum_erase X (f := fun v => G.adjMatrix ℝ u v) (a := u)
      (by simp [SimpleGraph.adjMatrix_apply])]
    have h1 : 1 ≤ #X := card_pos.2 ⟨u, hu⟩
    calc ∑ v ∈ X.erase u, G.adjMatrix ℝ u v ≤ ∑ v ∈ X.erase u, (1 : ℝ) :=
          sum_le_sum fun v _ => by
            rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
      _ = (#X : ℝ) - 1 := by
          rw [sum_const, card_erase_of_mem hu, nsmul_eq_mul, mul_one, Nat.cast_sub h1,
            Nat.cast_one]
  calc _ ≤ ∑ u ∈ X, ((#X : ℝ) - 1) := sum_le_sum h
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- For a `D`-regular graph and `|Uᶜ| = j`: `e(U) ≤ m - jD + j(j-1)/2`. -/
lemma eIn_le (G : SimpleGraph W) [DecidableRel G.Adj] {D : ℕ} (hG : G.IsRegularOfDegree D)
    (U : Finset W) :
    (eIn G U : ℝ) ≤ #G.edgeFinset - (#Uᶜ : ℝ) * D + (#Uᶜ : ℝ) * (#Uᶜ - 1) / 2 := by
  have h2 := two_mul_eIn G U
  have hm := two_mul_card_edges G hG
  have hrow : ∀ u (X : Finset W), ∑ v ∈ X, G.adjMatrix ℝ u v =
      D - ∑ v ∈ Xᶜ, G.adjMatrix ℝ u v := by
    intro u X; rw [← rowsum G hG u, ← sum_add_sum_compl X]; ring
  have hA : ∑ u ∈ U, ∑ v ∈ U, G.adjMatrix ℝ u v
      = #U * D - ∑ v ∈ Uᶜ, ∑ u ∈ U, G.adjMatrix ℝ v u := by
    rw [sum_congr rfl fun u _ => hrow u U, sum_sub_distrib, sum_const, nsmul_eq_mul]
    congr 1
    exact sum_comm.trans (sum_congr rfl fun v _ => sum_congr rfl fun u _ => adj_entry_symm G u v)
  have hB : ∑ v ∈ Uᶜ, ∑ u ∈ U, G.adjMatrix ℝ v u
      = #Uᶜ * D - ∑ v ∈ Uᶜ, ∑ u ∈ Uᶜ, G.adjMatrix ℝ v u := by
    rw [sum_congr rfl fun v _ => hrow v U, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hS := sum_block_le G Uᶜ
  have hc : (#U : ℝ) + #Uᶜ = Fintype.card W := by
    exact_mod_cast card_add_card_compl U
  rw [← hc] at hm
  nlinarith

/-- For a `D`-regular graph and `k + j = n`: `ν_k ≤ m - jD + j(j-1)/2`. -/
lemma nu_le (G : SimpleGraph W) [DecidableRel G.Adj] {D : ℕ} (hG : G.IsRegularOfDegree D)
    {k j : ℕ} (hkj : k + j = Fintype.card W) :
    (nu G k : ℝ) ≤ #G.edgeFinset - (j : ℝ) * D + (j : ℝ) * (j - 1) / 2 := by
  obtain ⟨U, hU, hUeq⟩ := exists_mem_eq_sup ((univ : Finset W).powersetCard k)
    (powersetCard_nonempty.2 (by rw [card_univ]; omega)) (eIn G)
  unfold nu
  rw [hUeq]
  have hUc : #Uᶜ = j := by
    rw [card_compl]; rw [mem_powersetCard] at hU; omega
  have := eIn_le G hG U
  rw [hUc] at this
  exact this

/-- Ky Fan (test-subspace direction): for an orthogonal projection `K` of trace `k`,
`tr(K B) ≤ λ₁(B) + ⋯ + λ_k(B)`. -/
lemma trace_le_topSum {B : Matrix W W ℝ} (hB : B.IsHermitian) {K : Matrix W W ℝ} (hKs : Kᵀ = K)
    (hKi : K * K = K) (k : ℕ) (hk : k ≤ Fintype.card W) (hKt : K.trace = k) :
    (K * B).trace ≤ ∑ i : Fin k, hB.eigenvalues₀ (Fin.castLE hk i) := by
  have h := Simplicial.trace_mul_le_topSum hB K (Simplicial.qf_proj_nonneg hKs hKi)
    (Simplicial.qf_proj_le hKs hKi) k hk 0 le_rfl (by rw [hKt]; ring)
    (∑ j, |hB.eigenvalues₀ j|)
    (fun j => (le_abs_self _).trans
      (single_le_sum (f := fun j => |hB.eigenvalues₀ j|) (fun i _ => abs_nonneg _) (mem_univ j)))
  simpa using h

end General

/-! ### Blow-ups `Γ[K̄_s]` -/

section Blowup

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Γ[K̄_s]`: every vertex of `Γ` replaced by `s` independent copies. -/
def blowup (Γ : SimpleGraph V) (s : ℕ) : SimpleGraph (V × Fin s) where
  Adj p p' := Γ.Adj p.1 p'.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => Γ.irrefl h⟩

instance (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (s : ℕ) : DecidableRel (blowup Γ s).Adj :=
  fun p p' => inferInstanceAs (Decidable (Γ.Adj p.1 p'.1))

lemma blowup_adjMatrix (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (s : ℕ) (p p' : V × Fin s) :
    (blowup Γ s).adjMatrix ℝ p p' = Γ.adjMatrix ℝ p.1 p'.1 := by
  simp only [SimpleGraph.adjMatrix_apply]
  rfl

lemma blowup_regular (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {d : ℕ}
    (hΓ : Γ.IsRegularOfDegree d) (s : ℕ) : (blowup Γ s).IsRegularOfDegree (d * s) := by
  intro p
  have h : ((blowup Γ s).degree p : ℝ) = ((d * s : ℕ) : ℝ) := by
    rw [(blowup Γ s).degree_eq_sum_if_adj (R := ℝ), Fintype.sum_prod_type]
    have h1 : ∀ b, ∑ y : Fin s, (if (blowup Γ s).Adj p (b, y) then (1 : ℝ) else 0) =
        s * (if Γ.Adj p.1 b then 1 else 0) := by
      intro b
      show ∑ _y : Fin s, (if Γ.Adj p.1 b then (1 : ℝ) else 0) = _
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sum_congr rfl fun b _ => h1 b, ← mul_sum, ← Γ.degree_eq_sum_if_adj (R := ℝ), hΓ p.1]
    push_cast; ring
  exact_mod_cast h

/-- The lifted projection `Q = R ⊗ J_s / s`. -/
noncomputable def liftProj (s : ℕ) (R : Matrix V V ℝ) : Matrix (V × Fin s) (V × Fin s) ℝ :=
  Matrix.of fun p p' => R p.1 p'.1 / s

lemma liftProj_transpose {s : ℕ} {R : Matrix V V ℝ} (hRs : Rᵀ = R) :
    (liftProj s R)ᵀ = liftProj s R := by
  ext p p'
  simp only [liftProj, transpose_apply, of_apply]
  have := congrFun (congrFun hRs p.1) p'.1
  simp only [transpose_apply] at this
  rw [this]

lemma liftProj_idem {s : ℕ} (hs : 0 < s) {R : Matrix V V ℝ} (hRi : R * R = R) :
    liftProj s R * liftProj s R = liftProj s R := by
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  ext p p'
  have h := congrFun (congrFun hRi p.1) p'.1
  rw [Matrix.mul_apply] at h
  simp only [liftProj, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← h, sum_div]
  refine sum_congr rfl fun c _ => ?_
  field_simp

lemma liftProj_trace {s : ℕ} (hs : 0 < s) (R : Matrix V V ℝ) :
    (liftProj s R).trace = R.trace := by
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  simp only [Matrix.trace, Matrix.diag, liftProj, of_apply, Fintype.sum_prod_type, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine sum_congr rfl fun a _ => ?_
  field_simp

lemma trace_liftProj_mul_adj (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {s : ℕ} (hs : 0 < s)
    (R : Matrix V V ℝ) :
    (liftProj s R * (blowup Γ s).adjMatrix ℝ).trace = s * (R * Γ.adjMatrix ℝ).trace := by
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, liftProj, of_apply, blowup_adjMatrix,
    Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  field_simp

/-- **Theorem 4.2, test-subspace form.** `Γ` `d`-regular on `N` vertices, `s ≥ 1`, `R` an
orthogonal projection of trace `j`, `k + j = N s`. Then for `G = Γ[K̄_s]`:
`ε_k(G) - k - ν_k(G) ≥ s (tr(R A_Γ) - N) - j(j-1)/2 + j`. -/
theorem blowup_bound (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {d : ℕ}
    (hΓ : Γ.IsRegularOfDegree d) {s : ℕ} (hs : 0 < s) {R : Matrix V V ℝ} (hRs : Rᵀ = R)
    (hRi : R * R = R) {j : ℕ} (hRt : R.trace = j) {k : ℕ}
    (hk : k ≤ Fintype.card (V × Fin s)) (hkj : k + j = Fintype.card V * s) :
    (s : ℝ) * ((R * Γ.adjMatrix ℝ).trace - Fintype.card V) - (j : ℝ) * (j - 1) / 2 + j ≤
      eps (blowup Γ s) k hk - k - nu (blowup Γ s) k := by
  have hG := blowup_regular Γ hΓ s
  have hcard : Fintype.card (V × Fin s) = Fintype.card V * s := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hQs := liftProj_transpose (s := s) hRs
  have hQi := liftProj_idem hs hRi
  have hQt : (liftProj s R).trace = j := by rw [liftProj_trace hs, hRt]
  obtain ⟨hKs, hKi⟩ := Simplicial.one_sub_proj hQs hQi
  have hkj' : (k : ℝ) + j = Fintype.card V * s := by exact_mod_cast hkj
  have hKt : (1 - liftProj s R).trace = k := by
    rw [trace_sub, trace_one, hQt, hcard]; push_cast; linarith
  have hKF := trace_le_topSum ((blowup Γ s).isHermitian_lapMatrix ℝ) hKs hKi k hk hKt
  have hL : (blowup Γ s).lapMatrix ℝ =
      ((d * s : ℕ) : ℝ) • (1 : Matrix (V × Fin s) (V × Fin s) ℝ) - (blowup Γ s).adjMatrix ℝ := by
    ext p p'
    rw [SimpleGraph.lapMatrix, Matrix.sub_apply, Matrix.sub_apply, SimpleGraph.degMatrix,
      diagonal_apply]
    by_cases h : p = p'
    · subst h; simp [hG p]
    · simp [h]
  have htr : ((1 - liftProj s R) * (blowup Γ s).lapMatrix ℝ).trace =
      ((d * s : ℕ) : ℝ) * (Fintype.card V * s - j) + s * (R * Γ.adjMatrix ℝ).trace := by
    rw [hL, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      trace_sub, trace_sub, trace_sub, trace_smul, trace_smul, trace_one,
      SimpleGraph.trace_adjMatrix, hQt, trace_liftProj_mul_adj Γ hs, hcard]
    simp only [smul_eq_mul]
    push_cast; ring
  have hm := two_mul_card_edges (blowup Γ s) hG
  rw [hcard] at hm
  have hnu := nu_le (blowup Γ s) hG (k := k) (j := j) (by rw [hcard]; exact hkj)
  unfold eps topLap
  rw [htr] at hKF
  push_cast at hm hnu hKF ⊢
  nlinarith

/-- **Theorem 4.2.** With `θ₁ ≥ ⋯ ≥ θ_N` the adjacency eigenvalues of the `d`-regular graph
`Γ`, `s ≥ 1`, `j ≤ N`, `k + j = N s`, and `G = Γ[K̄_s]`:
`ε_k(G) - k - ν_k(G) ≥ s (θ₁ + ⋯ + θ_j - N) - j(j-1)/2 + j`. -/
theorem blowup_bound_eig (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {d : ℕ}
    (hΓ : Γ.IsRegularOfDegree d) {s : ℕ} (hs : 0 < s) {j : ℕ} (hj : j ≤ Fintype.card V)
    {k : ℕ} (hk : k ≤ Fintype.card (V × Fin s)) (hkj : k + j = Fintype.card V * s) :
    (s : ℝ) * (∑ i : Fin j, (Γ.isHermitian_adjMatrix ℝ).eigenvalues₀ (Fin.castLE hj i) -
        Fintype.card V) - (j : ℝ) * (j - 1) / 2 + j ≤
      eps (blowup Γ s) k hk - k - nu (blowup Γ s) k := by
  set hA := Γ.isHermitian_adjMatrix ℝ
  set A := Γ.adjMatrix ℝ
  obtain ⟨hUU, -, hAU⟩ := spectral_real hA
  set U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  set ev := hA.eigenvalues
  set e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let f : Fin j ↪ V := ⟨fun i => e (Fin.castLE hj i),
    fun a b hab => Fin.castLE_injective hj (e.injective hab)⟩
  set T := univ.map f
  obtain ⟨hPs, hPi, hPt⟩ := proj_of_orthogonal hUU T
  set dd : V → ℝ := fun i => if i ∈ T then (1 : ℝ) else 0 with hdd
  set P := U * diagonal dd * Uᵀ with hP
  have htrPA : (P * A).trace = ∑ i ∈ T, ev i := by
    conv_lhs => rw [hP, hAU]
    have : U * diagonal dd * Uᵀ * (U * diagonal ev * Uᵀ) =
        U * (diagonal dd * diagonal ev) * Uᵀ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ U, hUU, Matrix.one_mul]
    rw [this, trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, diagonal_mul_diagonal,
      trace_diagonal]
    simp only [hdd, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  have hsum : ∑ i ∈ T, ev i = ∑ i : Fin j, hA.eigenvalues₀ (Fin.castLE hj i) := by
    rw [sum_map]
    refine sum_congr rfl fun i _ => ?_
    simp only [ev, Matrix.IsHermitian.eigenvalues]
    show hA.eigenvalues₀ (e.symm (e (Fin.castLE hj i))) = _
    rw [e.symm_apply_apply]
  have hPt' : P.trace = j := by rw [hPt, card_map, card_univ, Fintype.card_fin]
  have := blowup_bound Γ hΓ hs hPs hPi hPt' hk hkj
  rw [htrPA, hsum] at this
  exact this

end Blowup

/-! ### Paley graphs -/

section Paley

variable (q : ℕ) [Fact q.Prime]

lemma ringChar_ne_two (hq : q % 4 = 1) : ringChar (ZMod q) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; omega

lemma isSquare_neg_one (hq : q % 4 = 1) : IsSquare (-1 : ZMod q) := by
  rw [FiniteField.isSquare_neg_one_iff, ZMod.card]; omega

/-- The Paley graph `P(q)`: `a ~ b` iff `a - b` is a nonzero square in `𝔽_q`. -/
def paley (hq : q % 4 = 1) : SimpleGraph (ZMod q) where
  Adj a b := a ≠ b ∧ IsSquare (a - b)
  symm := ⟨fun a b h => ⟨h.1.symm, by
    have e : b - a = -1 * (a - b) := by ring
    rw [e]; exact (isSquare_neg_one q hq).mul h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance (hq : q % 4 = 1) : DecidableRel (paley q hq).Adj := Classical.decRel _

lemma chi_neg_one (hq : q % 4 = 1) : quadraticChar (ZMod q) (-1) = 1 :=
  (quadraticChar_one_iff_isSquare (neg_ne_zero.2 one_ne_zero)).2 (isSquare_neg_one q hq)

/-- The quadratic-character matrix `C a b = χ(a - b)`. -/
noncomputable def Cm : Matrix (ZMod q) (ZMod q) ℝ :=
  Matrix.of fun a b => ((quadraticChar (ZMod q) (a - b) : ℤ) : ℝ)

lemma Cm_symm (hq : q % 4 = 1) (a b : ZMod q) : Cm q b a = Cm q a b := by
  simp only [Cm, of_apply]
  have e : b - a = -1 * (a - b) := by ring
  rw [e, map_mul, chi_neg_one q hq, one_mul]

lemma Cm_diag (a : ZMod q) : Cm q a a = 0 := by
  simp [Cm, quadraticChar_zero]

lemma Cm_row (hq : q % 4 = 1) (a : ZMod q) : ∑ b, Cm q a b = 0 := by
  simp only [Cm, of_apply]
  rw [← Int.cast_sum]
  rw [show ∑ b, quadraticChar (ZMod q) (a - b) = ∑ x, quadraticChar (ZMod q) x from
    Fintype.sum_equiv (Equiv.subLeft a) _ _ (fun _ => rfl)]
  rw [quadraticChar_sum_zero (ringChar_ne_two q hq)]
  simp

lemma Cm_col (hq : q % 4 = 1) (b : ZMod q) : ∑ a, Cm q a b = 0 := by
  rw [sum_congr rfl fun a _ => Cm_symm q hq b a]
  exact Cm_row q hq b

lemma chi_sum_mul (hq : q % 4 = 1) (a b : ZMod q) :
    ∑ c, quadraticChar (ZMod q) (a - c) * quadraticChar (ZMod q) (c - b) =
      if a = b then (q : ℤ) - 1 else -1 := by
  split_ifs with hab
  · subst hab
    have h : ∀ c, quadraticChar (ZMod q) (a - c) * quadraticChar (ZMod q) (c - a) =
        1 - if c = a then 1 else 0 := by
      intro c
      split_ifs with hc
      · subst hc; simp [quadraticChar_zero]
      · have e : c - a = -1 * (a - c) := by ring
        rw [e, map_mul, chi_neg_one q hq, one_mul, ← sq,
          quadraticChar_sq_one (sub_ne_zero.2 (Ne.symm hc))]
        ring
    rw [sum_congr rfl fun c _ => h c, sum_sub_distrib]
    simp [ZMod.card]
  · have ht : a - b ≠ 0 := sub_ne_zero.2 hab
    have hre : ∑ c, quadraticChar (ZMod q) (a - c) * quadraticChar (ZMod q) (c - b) =
        ∑ y, quadraticChar (ZMod q) ((a - b) * y) *
          quadraticChar (ZMod q) ((a - b) * (1 - y)) := by
      refine (Fintype.sum_equiv ((Equiv.mulLeft₀ (a - b) ht).trans (Equiv.subLeft a)) _ _
        fun y => ?_).symm
      show _ = quadraticChar (ZMod q) (a - (a - (a - b) * y)) *
        quadraticChar (ZMod q) (a - (a - b) * y - b)
      rw [show a - (a - (a - b) * y) = (a - b) * y by ring,
        show a - (a - b) * y - b = (a - b) * (1 - y) by ring]
    have h2 : ∀ y, quadraticChar (ZMod q) ((a - b) * y) *
        quadraticChar (ZMod q) ((a - b) * (1 - y)) =
        quadraticChar (ZMod q) y * quadraticChar (ZMod q) (1 - y) := by
      intro y
      have hsq := quadraticChar_sq_one ht
      rw [map_mul, map_mul]
      linear_combination (quadraticChar (ZMod q) y * quadraticChar (ZMod q) (1 - y)) * hsq
    rw [hre, sum_congr rfl fun y _ => h2 y]
    change jacobiSum (quadraticChar (ZMod q)) (quadraticChar (ZMod q)) = -1
    nth_rewrite 2 [← (quadraticChar_isQuadratic (ZMod q)).inv]
    rw [jacobiSum_nontrivial_inv (quadraticChar_ne_one (ringChar_ne_two q hq)),
      chi_neg_one q hq]

lemma Cm_sq (hq : q % 4 = 1) (a b : ZMod q) :
    ∑ c, Cm q a c * Cm q c b = if a = b then (q : ℝ) - 1 else -1 := by
  have h := chi_sum_mul q hq a b
  simp only [Cm, of_apply]
  by_cases hab : a = b
  · rw [if_pos hab] at h ⊢; exact_mod_cast h
  · rw [if_neg hab] at h ⊢; exact_mod_cast h

lemma paley_adj_entry (hq : q % 4 = 1) (a b : ZMod q) :
    (paley q hq).adjMatrix ℝ a b = (Cm q a b + 1 - (if a = b then 1 else 0)) / 2 := by
  rw [SimpleGraph.adjMatrix_apply]
  by_cases hab : a = b
  · subst hab
    rw [if_neg ((paley q hq).irrefl), Cm_diag, if_pos rfl]; norm_num
  · have hne : a - b ≠ 0 := sub_ne_zero.2 hab
    by_cases hsq : IsSquare (a - b)
    · have h1 : (paley q hq).Adj a b := ⟨hab, hsq⟩
      rw [if_pos h1, if_neg hab]
      simp only [Cm, of_apply, (quadraticChar_one_iff_isSquare hne).2 hsq]
      norm_num
    · have h1 : ¬ (paley q hq).Adj a b := fun h => hsq h.2
      rw [if_neg h1, if_neg hab]
      simp only [Cm, of_apply, quadraticChar_neg_one_iff_not_isSquare.2 hsq]
      norm_num

lemma paley_degree (hq : q % 4 = 1) (a : ZMod q) :
    ((paley q hq).degree a : ℝ) = ((q : ℝ) - 1) / 2 := by
  rw [(paley q hq).degree_eq_sum_if_adj (R := ℝ)]
  have h : ∀ b, (if (paley q hq).Adj a b then (1 : ℝ) else 0) = (paley q hq).adjMatrix ℝ a b :=
    fun b => (SimpleGraph.adjMatrix_apply _ _ _).symm
  rw [sum_congr rfl fun b _ => h b, sum_congr rfl fun b _ => paley_adj_entry q hq a b, ← sum_div,
    sum_sub_distrib, sum_add_distrib, Cm_row q hq]
  simp [ZMod.card]

lemma paley_regular (hq : q % 4 = 1) :
    (paley q hq).IsRegularOfDegree ((paley q hq).degree 0) := by
  intro a
  have h1 := paley_degree q hq a
  have h0 := paley_degree q hq 0
  exact_mod_cast h1.trans h0.symm

/-- The projection onto the span of `1` and the `(-1+√q)/2`-eigenspace:
`R = (I + J/q + C/√q) / 2`. -/
noncomputable def Rp : Matrix (ZMod q) (ZMod q) ℝ :=
  Matrix.of fun a b => ((if a = b then 1 else 0) + 1 / q + Cm q a b / Real.sqrt q) / 2

lemma Rp_transpose (hq : q % 4 = 1) : (Rp q)ᵀ = Rp q := by
  ext a b
  simp only [transpose_apply, Rp, of_apply]
  rw [Cm_symm q hq a b]
  rcases eq_or_ne a b with h | h
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma Rp_idem (hq : q % 4 = 1) : Rp q * Rp q = Rp q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hq0' : (q : ℝ) ≠ 0 := hq0.ne'
  have hr0 : (0 : ℝ) < Real.sqrt q := Real.sqrt_pos.2 hq0
  have hr0' : Real.sqrt q ≠ 0 := hr0.ne'
  ext a b
  set δ : ZMod q → ZMod q → ℝ := fun x y => if x = y then 1 else 0 with hδ
  have key : ∀ c, Rp q a c * Rp q c b =
      (1 / 4) * (δ a c * δ c b) + (1 / (4 * q)) * δ a c + (1 / (4 * q)) * δ c b
      + (1 / (4 * Real.sqrt q)) * (δ a c * Cm q c b)
      + (1 / (4 * Real.sqrt q)) * (Cm q a c * δ c b) + (1 / (4 * q ^ 2)) * 1
      + (1 / (4 * q * Real.sqrt q)) * Cm q c b + (1 / (4 * q * Real.sqrt q)) * Cm q a c
      + (1 / (4 * Real.sqrt q ^ 2)) * (Cm q a c * Cm q c b) := by
    intro c
    simp only [Rp, of_apply, hδ]
    field_simp
    ring
  rw [Matrix.mul_apply, sum_congr rfl fun c _ => key c]
  simp only [sum_add_distrib, ← mul_sum]
  have s1 : ∑ c, δ a c * δ c b = δ a b := by simp [hδ]
  have s2 : ∑ c, δ a c = 1 := by simp [hδ]
  have s3 : ∑ c, δ c b = 1 := by simp [hδ]
  have s4 : ∑ c, δ a c * Cm q c b = Cm q a b := by simp [hδ]
  have s5 : ∑ c, Cm q a c * δ c b = Cm q a b := by simp [hδ]
  have s6 : ∑ _c : ZMod q, (1 : ℝ) = q := by simp [ZMod.card]
  rw [s1, s2, s3, s4, s5, s6, Cm_col q hq, Cm_row q hq, Cm_sq q hq, Real.sq_sqrt hq0.le]
  simp only [Rp, of_apply, hδ]
  split_ifs
  · field_simp; ring
  · field_simp; ring

lemma Rp_trace (hq : q % 4 = 1) : (Rp q).trace = ((q : ℝ) + 1) / 2 := by
  have hq0' : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  simp only [Matrix.trace, Matrix.diag, Rp, of_apply, Cm_diag, if_true, ↓reduceIte, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul]
  field_simp
  ring

lemma Rp_trace_adj (hq : q % 4 = 1) :
    (Rp q * (paley q hq).adjMatrix ℝ).trace = ((q : ℝ) - 1) * (Real.sqrt q + 1) / 4 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hq0' : (q : ℝ) ≠ 0 := hq0.ne'
  have hr0 : (0 : ℝ) < Real.sqrt q := Real.sqrt_pos.2 hq0
  have hr0' : Real.sqrt q ≠ 0 := hr0.ne'
  set δ : ZMod q → ZMod q → ℝ := fun x y => if x = y then 1 else 0 with hδ
  have key : ∀ a c, Rp q a c * (paley q hq).adjMatrix ℝ c a =
      (1 / 4) * (δ a c * Cm q c a) + (1 / 4) * δ a c - (1 / 4) * (δ a c * δ c a)
      + (1 / (4 * q)) * Cm q c a + (1 / (4 * q)) * 1 - (1 / (4 * q)) * δ c a
      + (1 / (4 * Real.sqrt q)) * (Cm q a c * Cm q c a)
      + (1 / (4 * Real.sqrt q)) * Cm q a c
      - (1 / (4 * Real.sqrt q)) * (Cm q a c * δ c a) := by
    intro a c
    rw [paley_adj_entry]
    simp only [Rp, of_apply, hδ]
    field_simp
    ring
  have inner : ∀ a, ∑ c, Rp q a c * (paley q hq).adjMatrix ℝ c a =
      1 / 4 - 1 / (4 * q) + ((q : ℝ) - 1) / (4 * Real.sqrt q) := by
    intro a
    rw [sum_congr rfl fun c _ => key a c]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have s1 : ∑ c, δ a c * Cm q c a = 0 := by simp [hδ, Cm_diag]
    have s2 : ∑ c, δ a c = 1 := by simp [hδ]
    have s3 : ∑ c, δ a c * δ c a = 1 := by simp [hδ]
    have s4 : ∑ c, δ c a = 1 := by simp [hδ]
    have s5 : ∑ c, Cm q a c * δ c a = 0 := by simp [hδ, Cm_diag]
    have s6 : ∑ _c : ZMod q, (1 : ℝ) = q := by simp [ZMod.card]
    have s7 : ∑ c, Cm q a c * Cm q c a = (q : ℝ) - 1 := by rw [Cm_sq q hq, if_pos rfl]
    rw [s1, s2, s3, s4, s5, s6, s7, Cm_col q hq, Cm_row q hq]
    field_simp
    ring
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [sum_congr rfl fun a _ => inner a, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have hrr : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
  set r := Real.sqrt (q : ℝ)
  rw [← hrr]
  field_simp
  ring

/-- **Paley spectrum.** Every adjacency eigenvalue of `P(q)` is `(q-1)/2` or `(-1 ± √q)/2`. -/
theorem paley_eigenvalue (hq : q % 4 = 1) {μ : ℝ} {v : ZMod q → ℝ} (hv0 : v ≠ 0)
    (hv : (paley q hq).adjMatrix ℝ *ᵥ v = μ • v) :
    μ = ((q : ℝ) - 1) / 2 ∨ μ = (-1 + Real.sqrt q) / 2 ∨ μ = (-1 - Real.sqrt q) / 2 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  set σ := ∑ b, v b with hσ
  -- (E1): `C v = (2μ + 1) v - σ 1`
  have E1 : ∀ a, ∑ b, Cm q a b * v b = (2 * μ + 1) * v a - σ := by
    intro a
    have h := congrFun hv a
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    simp only [paley_adj_entry] at h
    have h' : ∑ b, (Cm q a b + 1 - (if a = b then 1 else 0)) / 2 * v b =
        (∑ b, Cm q a b * v b + σ - v a) / 2 := by
      have e : ∀ b, (Cm q a b + 1 - (if a = b then (1 : ℝ) else 0)) / 2 * v b =
          (1 / 2) * (Cm q a b * v b) + (1 / 2) * v b -
            (1 / 2) * ((if a = b then (1 : ℝ) else 0) * v b) := fun b => by ring
      have hd : ∑ b, (if a = b then (1 : ℝ) else 0) * v b = v a := by simp
      rw [sum_congr rfl fun b _ => e b, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
        ← mul_sum, hd, hσ]
      ring
    rw [h'] at h
    linarith
  -- summing (E1): `σ (q - 1 - 2μ) = 0`
  have hsumC : ∑ a, ∑ b, Cm q a b * v b = 0 := by
    rw [sum_comm]
    simp only [← sum_mul, Cm_col q hq, zero_mul, sum_const_zero]
  have hS : σ * ((q : ℝ) - 1 - 2 * μ) = 0 := by
    have := sum_congr rfl fun a (_ : a ∈ univ) => E1 a
    rw [hsumC, sum_sub_distrib, ← mul_sum, ← hσ, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul] at this
    linarith
  rcases mul_eq_zero.1 hS with h0 | h1
  · -- `σ = 0`: `C v = (2μ+1) v` and `C² = q I - J` give `(2μ+1)² = q`
    right
    have E2 : ∀ a, ∑ b, Cm q a b * v b = (2 * μ + 1) * v a := fun a => by rw [E1, h0]; ring
    have E3 : ∀ a, ((2 * μ + 1) ^ 2 - q) * v a = 0 := by
      intro a
      have hCC : ∑ b, Cm q a b * ∑ c, Cm q b c * v c = q * v a := by
        simp only [mul_sum]
        rw [sum_comm]
        have : ∀ c, ∑ b, Cm q a b * (Cm q b c * v c) =
            (if a = c then (q : ℝ) - 1 else -1) * v c := by
          intro c
          rw [← Cm_sq q hq a c, sum_mul]
          exact sum_congr rfl fun b _ => by ring
        rw [sum_congr rfl fun c _ => this c]
        have : ∀ c, (if a = c then (q : ℝ) - 1 else -1) * v c =
            q * (if a = c then v c else 0) - v c := by
          intro c; split_ifs <;> ring
        rw [sum_congr rfl fun c _ => this c, sum_sub_distrib, ← mul_sum, ← hσ, h0]
        simp
      have hCC' : ∑ b, Cm q a b * ∑ c, Cm q b c * v c =
          (2 * μ + 1) * ∑ b, Cm q a b * v b := by
        rw [mul_sum]
        exact sum_congr rfl fun b _ => by rw [E2 b]; ring
      rw [hCC', E2 a] at hCC
      linear_combination hCC
    obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv0 (funext h)
    have h2 : (2 * μ + 1) ^ 2 = q := by
      have := E3 a
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h ha
    have hr : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
    have : (2 * μ + 1 - Real.sqrt q) * (2 * μ + 1 + Real.sqrt q) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  · left; linarith

/-- The `(q+1)/2` largest adjacency eigenvalues of `P(q)` sum to at least `(q-1)(√q+1)/4`. -/
theorem paley_topSum_ge (hq : q % 4 = 1) (hj : (q + 1) / 2 ≤ Fintype.card (ZMod q)) :
    ((q : ℝ) - 1) * (Real.sqrt q + 1) / 4 ≤
      ∑ i : Fin ((q + 1) / 2), ((paley q hq).isHermitian_adjMatrix ℝ).eigenvalues₀
        (Fin.castLE hj i) := by
  have hj2 : (((q + 1) / 2 : ℕ) : ℝ) = ((q : ℝ) + 1) / 2 := by
    rw [eq_div_iff two_ne_zero]
    have : (q + 1) / 2 * 2 = q + 1 := by omega
    exact_mod_cast this
  rw [← Rp_trace_adj q hq]
  exact trace_le_topSum _ (Rp_transpose q hq) (Rp_idem q hq) _ hj (by rw [Rp_trace q hq, hj2])

/-- **Corollary 4.3.** For a prime `q ≡ 1 (mod 4)`, `s ≥ 1` and `k = q s - (q+1)/2`, the
blow-up `G = P(q)[K̄_s]` (regular of degree `s (q-1)/2`) satisfies
`ε_k - k - ν_k ≥ s((q-1)(√q+1)/4 - q) - (q²-1)/8 + (q+1)/2`. -/
theorem paley_blowup (hq : q % 4 = 1) {s : ℕ} (hs : 0 < s) {k : ℕ}
    (hk : k ≤ Fintype.card (ZMod q × Fin s)) (hkj : k + (q + 1) / 2 = q * s) :
    (s : ℝ) * (((q : ℝ) - 1) * (Real.sqrt q + 1) / 4 - q) - ((q : ℝ) ^ 2 - 1) / 8 +
        ((q : ℝ) + 1) / 2 ≤
      eps (blowup (paley q hq) s) k hk - k - nu (blowup (paley q hq) s) k := by
  have hj2 : (((q + 1) / 2 : ℕ) : ℝ) = ((q : ℝ) + 1) / 2 := by
    rw [eq_div_iff two_ne_zero]
    have : (q + 1) / 2 * 2 = q + 1 := by omega
    exact_mod_cast this
  have h := blowup_bound (paley q hq) (paley_regular q hq) hs (Rp_transpose q hq)
    (Rp_idem q hq) (j := (q + 1) / 2) (by rw [Rp_trace q hq, hj2]) hk
    (by rw [ZMod.card]; exact hkj)
  rw [Rp_trace_adj q hq, ZMod.card, hj2] at h
  have e : ((q : ℝ) + 1) / 2 * (((q : ℝ) + 1) / 2 - 1) / 2 = ((q : ℝ) ^ 2 - 1) / 8 := by ring
  rw [e] at h
  exact h

/-- **Explicit form of the `k^{4/3}` bound.** With `r = ⌊√q⌋ ≥ 2501`, `s = 2r` and
`k = 2 r q - (q+1)/2`: `ε_k - k - ν_k ≥ 0.374 q² ≥ 0.148 k^{4/3}`. -/
theorem paley_explicit (hq : q % 4 = 1) (hr : 2501 ≤ Nat.sqrt q) {k : ℕ}
    (hk : k ≤ Fintype.card (ZMod q × Fin (2 * Nat.sqrt q)))
    (hkj : k + (q + 1) / 2 = q * (2 * Nat.sqrt q)) :
    (187 / 500 : ℝ) * (q : ℝ) ^ 2 ≤
        eps (blowup (paley q hq) (2 * Nat.sqrt q)) k hk - k -
          nu (blowup (paley q hq) (2 * Nat.sqrt q)) k ∧
      (0.148 : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 3) ≤
        eps (blowup (paley q hq) (2 * Nat.sqrt q)) k hk - k -
          nu (blowup (paley q hq) (2 * Nat.sqrt q)) k := by
  set r := Nat.sqrt q with hrdef
  have hs : 0 < 2 * r := by omega
  have hmain := paley_blowup q hq hs hk hkj
  set Dv := eps (blowup (paley q hq) (2 * r)) k hk - k - nu (blowup (paley q hq) (2 * r)) k
  -- real bounds on `r`
  have hr2 : r * r ≤ q := Nat.sqrt_le q
  have hr3 : q < (r + 1) * (r + 1) := Nat.lt_succ_sqrt q
  have hR : (2501 : ℝ) ≤ r := by exact_mod_cast hr
  have hRQ : (r : ℝ) * r ≤ q := by exact_mod_cast hr2
  have hQR : (q : ℝ) + 1 ≤ ((r : ℝ) + 1) * (r + 1) := by exact_mod_cast hr3
  have hsq : (r : ℝ) ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
  have hQ1 : (1 : ℝ) ≤ q := by nlinarith
  -- the closed-form bound is at least `0.374 q²`
  have hB : (187 / 500 : ℝ) * (q : ℝ) ^ 2 ≤
      ((2 * r : ℕ) : ℝ) * (((q : ℝ) - 1) * (Real.sqrt q + 1) / 4 - q) - ((q : ℝ) ^ 2 - 1) / 8 +
        ((q : ℝ) + 1) / 2 := by
    push_cast
    have h1 : ((q : ℝ) - 1) * ((r : ℝ) + 1) ≤ ((q : ℝ) - 1) * (Real.sqrt q + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : ((q : ℝ) - 1) * ((q : ℝ) - r) ≤ ((q : ℝ) - 1) * ((r : ℝ) * (r + 1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have h3 : 2500 * (r : ℝ) * q ≤ (q : ℝ) * q := by nlinarith
    nlinarith
  refine ⟨hB.trans hmain, ?_⟩
  -- `0.148 k^{4/3} ≤ 0.374 q²`
  have hk2 : (k : ℝ) ≤ 2 * r * q := by
    have : k ≤ q * (2 * r) := by omega
    have : (k : ℝ) ≤ (q : ℝ) * (2 * r) := by exact_mod_cast this
    linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set y := (0.148 : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 3) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy3 : y ^ 3 = (0.148 : ℝ) ^ 3 * (k : ℝ) ^ 4 := by
    rw [hy, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ ((4 : ℝ) / 3)) 3,
      ← Real.rpow_mul hk0, show (4 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hk4 : (k : ℝ) ^ 4 ≤ (2 * r * q : ℝ) ^ 4 := pow_le_pow_left₀ hk0 hk2 4
  have hR4 : ((r : ℝ) * r) ^ 2 ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hRQ 2
  have hpow : y ^ 3 ≤ ((187 / 500 : ℝ) * (q : ℝ) ^ 2) ^ 3 := by
    rw [hy3]
    have hq4 : (0 : ℝ) ≤ (q : ℝ) ^ 4 := by positivity
    calc (0.148 : ℝ) ^ 3 * (k : ℝ) ^ 4 ≤ (0.148 : ℝ) ^ 3 * (2 * r * q : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_left hk4 (by norm_num)
      _ = (0.148 : ℝ) ^ 3 * 16 * ((r : ℝ) * r) ^ 2 * (q : ℝ) ^ 4 := by ring
      _ ≤ (0.148 : ℝ) ^ 3 * 16 * (q : ℝ) ^ 2 * (q : ℝ) ^ 4 := by
          apply mul_le_mul_of_nonneg_right _ hq4
          exact mul_le_mul_of_nonneg_left hR4 (by norm_num)
      _ ≤ ((187 / 500 : ℝ) * (q : ℝ) ^ 2) ^ 3 := by
          have : (0 : ℝ) ≤ (q : ℝ) ^ 6 := by positivity
          nlinarith
  have hyle : y ≤ (187 / 500 : ℝ) * (q : ℝ) ^ 2 :=
    le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
  exact hyle.trans (hB.trans hmain)

end Paley

/-! ### Infinitely many `k` -/

/-- The statement "some regular graph has `ε_k - k - ν_k ≥ 0.148 k^{4/3}`". -/
def HasK43Witness (k : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W) (_ : DecidableRel G.Adj)
    (D : ℕ) (hk : k ≤ Fintype.card W), G.IsRegularOfDegree D ∧
      (0.148 : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 3) ≤ eps G k hk - k - nu G k

/-- **`sup_G (ε_k - ν_k) ≥ k + 0.148 k^{4/3}` for arbitrarily large `k`**, witnessed by
regular graphs (Paley blow-ups). -/
theorem exists_regular_k43 (K₀ : ℕ) : ∃ k, K₀ ≤ k ∧ HasK43Witness k := by
  obtain ⟨p, hp, hpgt, hpmod⟩ := Nat.exists_prime_gt_modEq_one (K₀ + 2501 * 2501) (k := 4)
    (by norm_num)
  haveI : Fact p.Prime := ⟨hp⟩
  have hq : p % 4 = 1 := hpmod
  set r := Nat.sqrt p with hrdef
  have hr : 2501 ≤ r := Nat.le_sqrt.2 (by omega)
  have hm : 2 * p ≤ p * (2 * r) := by nlinarith
  have hj : (p + 1) / 2 ≤ p * (2 * r) := by omega
  refine ⟨p * (2 * r) - (p + 1) / 2, by omega, ?_⟩
  have hkj : p * (2 * r) - (p + 1) / 2 + (p + 1) / 2 = p * (2 * r) := Nat.sub_add_cancel hj
  have hk : p * (2 * r) - (p + 1) / 2 ≤ Fintype.card (ZMod p × Fin (2 * r)) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]; omega
  exact ⟨ZMod p × Fin (2 * r), inferInstance, inferInstance, blowup (paley p hq) (2 * r),
    inferInstance, _, hk, blowup_regular _ (paley_regular p hq) _,
    (paley_explicit p hq hr hk hkj).2⟩

theorem infinite_k43 : {k : ℕ | HasK43Witness k}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨k, hk, hW⟩ := exists_regular_k43 (a + 1)
  exact ⟨k, hW, by omega⟩

end Brouwer.Paley
