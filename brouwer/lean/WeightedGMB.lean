import Unconditional
import GMB

/-!
# Weighted Grone–Merris, and Grone–Merris (Bai's theorem)

For a symmetric weight matrix `W` with zero diagonal and entries in `[0,1]`, weighted degrees
`d_v = ∑_u W v u` and weighted Laplacian `L_W = diag(d) - W`,

  `λ₁ + ⋯ + λ_k ≤ ∑_v min(d_v, k)`        (`Brouwer.Weighted.weighted_gmb`).

Proof (paper, Corollary 2; Kothari–Tudose §4 with weights): put `K = {v : d_v > k}`, `r = |K|`.
Split `W = W_H + W_S - W_C` (clique on `K` plus the cut weights; the weights inside `Kᶜ`; the
missing weights `1 - w` inside `K`). With `P` the spectral projection of `L_W` for eigenvalues
`> r`,
  `∑ (λ_i - r)₊ = tr P (L_W - r) ≤ tr P (L_H - r) + tr L_S ≤ E(K,Kᶜ) + tr L_S = ∑_{v ∉ K} d_v`,
using Theorem A (`Brouwer.Split.theoremA`) for the first and positive semidefiniteness of
`L_S`, `L_C` for the rest. Then `S_k ≤ k r + ∑ (λ_i - r)₊ = ∑_v min(d_v, k)`.

Corollaries: `Brouwer.Weighted.groneMerris` (Bai's theorem: `S_t ≤ d'_1 + ⋯ + d'_t` for every
simple graph) and `Brouwer.Weighted.gmbSplit : GMBSplit V`.
-/

open Finset Matrix

namespace Brouwer.Weighted

open Brouwer.Split Brouwer.Riccati

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weighted degree. -/
def deg (W : Matrix V V ℝ) (v : V) : ℝ := ∑ u, W v u

/-- Weighted Laplacian `diag(d) - W`. -/
def lap (W : Matrix V V ℝ) : Matrix V V ℝ := diagonal (deg W) - W

/-- Admissible edge weights: symmetric, zero diagonal, values in `[0,1]`. -/
structure IsWeight (W : Matrix V V ℝ) : Prop where
  symm : ∀ u v, W v u = W u v
  diag : ∀ v, W v v = 0
  nonneg : ∀ u v, 0 ≤ W u v
  le_one : ∀ u v, W u v ≤ 1

lemma lap_apply (W : Matrix V V ℝ) (u v : V) :
    lap W u v = (if u = v then deg W u else 0) - W u v := by
  simp only [lap, Matrix.sub_apply, Matrix.diagonal_apply]

lemma lap_mulVec_apply (W : Matrix V V ℝ) (x : V → ℝ) (u : V) :
    (lap W *ᵥ x) u = ∑ v, W u v * (x u - x v) := by
  rw [lap, sub_mulVec, Pi.sub_apply, mulVec_diagonal]
  simp only [deg, mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

lemma lap_isHermitian {W : Matrix V V ℝ} (hW : IsWeight W) : (lap W).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial]
  ext u v
  rw [transpose_apply, lap_apply, lap_apply, hW.symm u v]
  by_cases h : u = v
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma lap_add_sub (A B C : Matrix V V ℝ) : lap (A + B - C) = lap A + lap B - lap C := by
  ext u v
  simp only [lap_apply, Matrix.add_apply, Matrix.sub_apply, deg, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  split_ifs <;> ring

lemma trace_lap (W : Matrix V V ℝ) : (lap W).trace = ∑ u, deg W u - ∑ u, W u u := by
  simp [Matrix.trace, lap_apply, Finset.sum_sub_distrib]

/-- `xᵀ L_M x = ½ ∑ M_uv (x_u - x_v)² ≥ 0` for symmetric nonnegative `M`. -/
lemma quad_nonneg {M : Matrix V V ℝ} (hs : ∀ u v, M v u = M u v) (hn : ∀ u v, 0 ≤ M u v)
    (x : V → ℝ) : 0 ≤ x ⬝ᵥ (lap M *ᵥ x) := by
  have hS : x ⬝ᵥ (lap M *ᵥ x) = ∑ u, ∑ v, M u v * (x u * (x u - x v)) := by
    simp only [dotProduct, lap_mulVec_apply, Finset.mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have hS' : ∑ u, ∑ v, M u v * (x u * (x u - x v)) =
      ∑ u, ∑ v, M u v * (x v * (x v - x u)) := by
    calc ∑ u, ∑ v, M u v * (x u * (x u - x v))
        = ∑ v, ∑ u, M u v * (x u * (x u - x v)) := Finset.sum_comm
      _ = ∑ u, ∑ v, M u v * (x v * (x v - x u)) :=
          sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hs a b]
  have h2 : 2 * (x ⬝ᵥ (lap M *ᵥ x)) = ∑ u, ∑ v, M u v * (x u - x v) ^ 2 := by
    rw [two_mul]
    nth_rewrite 2 [hS.trans hS']
    rw [hS, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  have h3 : 0 ≤ ∑ u, ∑ v, M u v * (x u - x v) ^ 2 :=
    sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (hn u v) (sq_nonneg _)
  linarith

/-- `tr (P M) ≥ 0` for an orthogonal projection `P` and a positive semidefinite `M`. -/
lemma trace_proj_mul_nonneg {P M : Matrix V V ℝ} (hPs : Pᵀ = P) (hPi : P * P = P)
    (hM : ∀ x, 0 ≤ x ⬝ᵥ (M *ᵥ x)) : 0 ≤ (P * M).trace := by
  have hsym : ∀ a b, P a b = P b a := fun a b => by
    have := congrFun (congrFun hPs b) a
    exact this
  have e1 : (P * M).trace = (P * M * P).trace := by
    rw [Matrix.trace_mul_comm (P * M) P, ← Matrix.mul_assoc, hPi]
  have h : (P * M).trace = ∑ i, (fun l => P l i) ⬝ᵥ (M *ᵥ fun l => P l i) := by
    rw [e1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, mulVec, Finset.sum_mul,
      Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by rw [hsym i l, mul_assoc]
  rw [h]
  exact sum_nonneg fun i _ => hM _

/-- `tr (P M) ≤ tr M` for an orthogonal projection `P` and a positive semidefinite `M`. -/
lemma trace_proj_mul_le_trace {P M : Matrix V V ℝ} (hPs : Pᵀ = P) (hPi : P * P = P)
    (hM : ∀ x, 0 ≤ x ⬝ᵥ (M *ᵥ x)) : (P * M).trace ≤ M.trace := by
  have h1 : (1 - P)ᵀ = 1 - P := by rw [transpose_sub, transpose_one, hPs]
  have h2 : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPi]
    abel
  have := trace_proj_mul_nonneg h1 h2 hM
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub] at this
  linarith

lemma sum_ite_compl (K : Finset V) (f g : V → ℝ) :
    ∑ v, (if v ∈ K then f v else g v) = ∑ v ∈ K, f v + ∑ v ∈ Kᶜ, g v := by
  rw [← Finset.sum_add_sum_compl K]
  exact congrArg₂ (· + ·) (sum_congr rfl fun v hv => if_pos hv)
    (sum_congr rfl fun v hv => if_neg (mem_compl.1 hv))

/-! ### The split `W = W_H + W_S - W_C` -/

section Split

variable (K : Finset V) (W : Matrix V V ℝ)

/-- Clique on `K`, the weights of `W` between `K` and `Kᶜ`, nothing inside `Kᶜ`. -/
def WH : Matrix V V ℝ := Matrix.of fun u v =>
  if u ∈ K then (if v ∈ K then (if u = v then 0 else 1) else W u v)
  else (if v ∈ K then W u v else 0)

/-- The weights of `W` inside `Kᶜ`. -/
def WS : Matrix V V ℝ := Matrix.of fun u v => if u ∈ K then 0 else if v ∈ K then 0 else W u v

/-- The missing weights `1 - w` inside `K`. -/
def WC : Matrix V V ℝ := Matrix.of fun u v =>
  if u ∈ K then (if v ∈ K then (if u = v then 0 else 1 - W u v) else 0) else 0

variable {W}

lemma W_split (hW : IsWeight W) : W = WH K W + WS K W - WC K W := by
  ext u v
  simp only [WH, WS, WC, of_apply, Matrix.add_apply, Matrix.sub_apply]
  by_cases hu : u ∈ K <;> by_cases hv : v ∈ K <;> by_cases h : u = v <;>
    simp [hu, hv, h, hW.diag] <;> ring

lemma WS_symm (hW : IsWeight W) : ∀ u v, WS K W v u = WS K W u v := by
  intro u v
  by_cases hu : u ∈ K <;> by_cases hv : v ∈ K <;> simp [WS, hu, hv, hW.symm u v]

lemma WS_nonneg (hW : IsWeight W) : ∀ u v, 0 ≤ WS K W u v := by
  intro u v
  by_cases hu : u ∈ K <;> by_cases hv : v ∈ K <;> simp [WS, hu, hv, hW.nonneg u v]

lemma WC_symm (hW : IsWeight W) : ∀ u v, WC K W v u = WC K W u v := by
  intro u v
  by_cases h : u = v
  · subst h; rfl
  · by_cases hu : u ∈ K <;> by_cases hv : v ∈ K <;>
      simp [WC, hu, hv, h, Ne.symm h, hW.symm u v]

lemma WC_nonneg (hW : IsWeight W) : ∀ u v, 0 ≤ WC K W u v := by
  intro u v
  by_cases hu : u ∈ K <;> by_cases hv : v ∈ K <;> by_cases h : u = v <;>
    simp [WC, hu, hv, h, hW.le_one u v]

lemma deg_WS (u : V) : deg (WS K W) u = if u ∈ K then 0 else ∑ v ∈ Kᶜ, W u v := by
  by_cases hu : u ∈ K
  · simp [deg, WS, hu]
  · rw [if_neg hu]
    simp only [deg, WS, of_apply, hu, if_false]
    exact (sum_ite_compl K (fun _ => (0 : ℝ)) (fun v => W u v)).trans (by simp)

/-- `tr L_S + E(K, Kᶜ) = ∑_{v ∉ K} d_v`. -/
lemma trace_lap_WS (hW : IsWeight W) :
    (lap (WS K W)).trace + ∑ u ∈ K, ∑ v ∈ Kᶜ, W u v = ∑ v ∈ Kᶜ, deg W v := by
  have hdiag : ∑ u, WS K W u u = 0 :=
    sum_eq_zero fun u _ => by by_cases hu : u ∈ K <;> simp [WS, hu, hW.diag]
  rw [trace_lap, hdiag, sub_zero, Finset.sum_congr rfl fun u _ => deg_WS K u,
    sum_ite_compl K (fun _ => (0 : ℝ)) (fun u => ∑ v ∈ Kᶜ, W u v)]
  simp only [Finset.sum_const_zero, zero_add]
  rw [add_comm, Finset.sum_add_sum_compl K (fun u => ∑ v ∈ Kᶜ, W u v)]
  exact Finset.sum_comm.trans (sum_congr rfl fun v _ => sum_congr rfl fun u _ => hW.symm v u)

end Split

/-! ### Theorem A on the vertex type -/

/-- Theorem A, read on `V`: `tr P (L_{W_H} - |K|) ≤ E(K, Kᶜ)` for centered projections `P`. -/
theorem trace_WH_le {W : Matrix V V ℝ} (hW : IsWeight W) (K : Finset V) {P : Matrix V V ℝ}
    (hP : IsCenteredProj P) :
    (P * (lap (WH K W) - (#K : ℝ) • (1 : Matrix V V ℝ))).trace ≤ ∑ u ∈ K, ∑ v ∈ Kᶜ, W u v := by
  classical
  let κ := {v // v ∈ K}
  let σ := {v // v ∉ K}
  let e : κ ⊕ σ ≃ V := Equiv.sumCompl (· ∈ K)
  let A : Matrix κ σ ℝ := Matrix.of fun i j => W i.1 j.1
  have hA : Weights A :=
    ⟨fun i j => by simp only [A, of_apply]; exact hW.nonneg _ _,
     fun i j => by simp only [A, of_apply]; exact hW.le_one _ _⟩
  have hNK : Nr κ = (#K : ℝ) := by simp [Nr, κ]
  have he1 : ∀ i : κ, e (Sum.inl i) = i.1 := fun _ => rfl
  have he2 : ∀ j : σ, e (Sum.inr j) = j.1 := fun _ => rfl
  have hneKS : ∀ (i : κ) (j : σ), i.1 ≠ j.1 := fun i j h => j.2 (h ▸ i.2)
  have hdeg : ∀ v : V, deg (WH K W) v = ∑ i : κ, WH K W v i.1 + ∑ j : σ, WH K W v j.1 := by
    intro v
    rw [deg, ← e.sum_comp, Fintype.sum_sum_type]
    rfl
  have hWkk : ∀ i i' : κ, WH K W i.1 i'.1 = if i = i' then 0 else 1 := by
    intro i i'
    by_cases h : i = i'
    · subst h; simp [WH, i.2]
    · have hne : i.1 ≠ i'.1 := fun h' => h (Subtype.ext h')
      simp [WH, i.2, i'.2, h, hne]
  have hWks : ∀ (i : κ) (j : σ), WH K W i.1 j.1 = W i.1 j.1 := by
    intro i j; simp [WH, i.2, j.2]
  have hWsk : ∀ (j : σ) (i : κ), WH K W j.1 i.1 = W j.1 i.1 := by
    intro j i; simp [WH, i.2, j.2]
  have hWss : ∀ (j j' : σ), WH K W j.1 j'.1 = 0 := by
    intro j j'; simp [WH, j.2, j'.2]
  have hsumK : ∀ i : κ, ∑ i' : κ, WH K W i.1 i'.1 = Nr κ - 1 := by
    intro i
    have h1 : ∀ i' : κ, (if i = i' then (0 : ℝ) else 1) = 1 - if i = i' then 1 else 0 :=
      fun i' => by split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun i' _ => (hWkk i i').trans (h1 i')]
    simp [Finset.sum_sub_distrib, Nr]
  have hlap : (lap (WH K W)).submatrix e e = splitLap A := by
    ext (i | j) (i' | j')
    · rw [submatrix_apply, lap_apply, he1, he1]
      by_cases h : i = i'
      · subst h
        rw [hdeg, hsumK, hWkk]
        simp [splitLap, Jm, dK, A, hWks, Matrix.one_apply, Matrix.diagonal_apply]
        try ring
      · have hne : i.1 ≠ i'.1 := fun h' => h (Subtype.ext h')
        rw [hWkk]
        simp [splitLap, Jm, hne, h, Matrix.one_apply, Matrix.diagonal_apply]
    · rw [submatrix_apply, lap_apply, he1, he2, hWks]
      simp [splitLap, A, hneKS i j']
    · rw [submatrix_apply, lap_apply, he2, he1, hWsk, hW.symm i'.1 j.1]
      simp [splitLap, A, (hneKS i' j).symm]
    · rw [submatrix_apply, lap_apply, he2, he2]
      by_cases h : j = j'
      · subst h
        rw [hdeg, hWss]
        simp [splitLap, dS, A, hWsk, hWss, hW.symm, Matrix.diagonal_apply]
      · have hne : j.1 ≠ j'.1 := fun h' => h (Subtype.ext h')
        simp [splitLap, hne, h, hWss, Matrix.diagonal_apply]
  have hP' : IsCenteredProj (P.submatrix e e) := by
    refine ⟨by rw [transpose_submatrix, hP.symm], by rw [submatrix_mul_equiv, hP.idem], ?_⟩
    ext x
    have := congrFun hP.one (e x)
    simp only [mulVec, dotProduct, submatrix_apply, Pi.one_apply, mul_one, Pi.zero_apply] at this ⊢
    rw [← this]
    exact e.sum_comp (fun w => P (e x) w)
  have hT := theoremA hA hP'
  have htr : (P.submatrix e e * (splitLap A - Nr κ • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ))).trace =
      (P * (lap (WH K W) - (#K : ℝ) • (1 : Matrix V V ℝ))).trace := by
    have hone : ((#K : ℝ) • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ)) =
        ((#K : ℝ) • (1 : Matrix V V ℝ)).submatrix e e := by
      ext u v; simp only [submatrix_apply, Matrix.smul_apply, Matrix.one_apply, e.injective.eq_iff]
    have hsub : (lap (WH K W)).submatrix e e - ((#K : ℝ) • (1 : Matrix V V ℝ)).submatrix e e =
        (lap (WH K W) - (#K : ℝ) • (1 : Matrix V V ℝ)).submatrix e e := by
      ext u v; simp only [submatrix_apply, Matrix.sub_apply]
    rw [← hlap, hNK, hone, hsub, submatrix_mul_equiv]
    simp only [Matrix.trace, Matrix.diag, submatrix_apply]
    exact e.sum_comp (fun w => (P * (lap (WH K W) - (#K : ℝ) • 1)) w w)
  have hwt : wt A = ∑ u ∈ K, ∑ v ∈ Kᶜ, W u v := by
    simp only [wt, A, of_apply]
    rw [Finset.sum_coe_sort K (fun i => ∑ j : σ, W i j.1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    first
      | (rw [Finset.sum_subtype Kᶜ (p := fun v => v ∉ K) (fun v => by simp)]; rfl)
      | exact (Finset.sum_subtype Kᶜ (p := fun v => v ∉ K) (fun v => by simp)
          (fun x => W i x)).symm
  rw [← htr, ← hwt]
  exact hT

/-! ### Weighted Grone–Merris -/

/-- **Weighted Grone–Merris.** For weights `W` in `[0,1]` (symmetric, zero diagonal) and any
Hermitian `M = L_W`, the `k` largest eigenvalues sum to at most `∑_v min(d_v, k)`. -/
theorem weighted_gmb {W : Matrix V V ℝ} (hW : IsWeight W) {M : Matrix V V ℝ}
    (hM : M.IsHermitian) (hMW : M = lap W) (k : ℕ) (hk : k ≤ Fintype.card V) :
    ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i) ≤ ∑ v, min (deg W v) (k : ℝ) := by
  classical
  set K := univ.filter fun v => (k : ℝ) < deg W v with hKdef
  have hr0 : (0 : ℝ) ≤ (#K : ℝ) := Nat.cast_nonneg _
  obtain ⟨hUU, hUU', hA⟩ := spectral_real hM
  set U : Matrix V V ℝ := (hM.eigenvectorUnitary : Matrix V V ℝ)
  set ev := hM.eigenvalues
  set T := univ.filter (fun j => (#K : ℝ) < ev j) with hT
  set d : V → ℝ := fun j => if j ∈ T then (1 : ℝ) else 0 with hd
  obtain ⟨hPs, hPi, -⟩ := proj_of_orthogonal hUU T
  set P := U * diagonal d * Uᵀ with hP
  -- `P` is centered
  have hUL : Uᵀ * M = diagonal ev * Uᵀ := by
    conv_lhs => rw [hA]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hM1 : M *ᵥ (1 : V → ℝ) = 0 := by
    rw [hMW]; funext u; rw [lap_mulVec_apply]; simp
  have hP1 : P *ᵥ 1 = 0 := by
    have hw : ∀ j, ev j * (Uᵀ *ᵥ 1) j = 0 := by
      intro j
      have := congrFun (congrArg (fun X => X *ᵥ (1 : V → ℝ)) hUL) j
      simp only [← mulVec_mulVec, hM1, mulVec_zero, Pi.zero_apply, mulVec_diagonal] at this
      exact this.symm
    have hdw : diagonal d *ᵥ (Uᵀ *ᵥ 1) = 0 := by
      funext j
      rw [mulVec_diagonal, Pi.zero_apply]
      simp only [hd]
      split_ifs with hj
      · have hpos : 0 < ev j := lt_of_le_of_lt hr0 (mem_filter.1 hj).2
        rw [one_mul]
        exact (mul_eq_zero.1 (hw j)).resolve_left hpos.ne'
      · simp
    rw [hP, ← mulVec_mulVec, ← mulVec_mulVec, hdw, mulVec_zero]
  have hcp : IsCenteredProj P := ⟨hPs, hPi, hP1⟩
  -- `tr P (M - r) = ∑ (λ - r)₊`
  have hB : M - (#K : ℝ) • (1 : Matrix V V ℝ) = U * diagonal (fun j => ev j - #K) * Uᵀ := by
    have hdg : diagonal (fun j => ev j - (#K : ℝ)) =
        diagonal ev - (#K : ℝ) • (1 : Matrix V V ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [diagonal_apply, one_apply, hij]
    rw [hdg, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hUU', ← hA]
  have htr : (P * (M - (#K : ℝ) • (1 : Matrix V V ℝ))).trace = ∑ j ∈ T, (ev j - #K) := by
    rw [hB, hP]
    have : U * diagonal d * Uᵀ * (U * diagonal (fun j => ev j - (#K : ℝ)) * Uᵀ) =
        U * (diagonal d * diagonal (fun j => ev j - (#K : ℝ))) * Uᵀ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ U, hUU, Matrix.one_mul]
    rw [this, trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, diagonal_mul_diagonal,
      trace_diagonal]
    simp only [hd, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  have hpos : ∑ j, max (ev j - #K) 0 = ∑ j ∈ T, (ev j - #K) := by
    rw [← sum_filter_add_sum_filter_not univ (fun j => (#K : ℝ) < ev j)]
    have h0 : ∑ i ∈ univ.filter (fun j => ¬ (#K : ℝ) < ev j), max (ev i - #K) 0 = 0 :=
      sum_eq_zero fun i hi => max_eq_right (by linarith [not_lt.1 (mem_filter.1 hi).2])
    rw [h0, add_zero]
    exact sum_congr rfl fun i hi => max_eq_left (by linarith [(mem_filter.1 hi).2])
  -- the split bound `tr P (M - r) ≤ ∑_{v ∉ K} d_v`
  have hsplit := W_split K hW
  have hLsplit : M - (#K : ℝ) • (1 : Matrix V V ℝ) =
      (lap (WH K W) - (#K : ℝ) • (1 : Matrix V V ℝ)) + lap (WS K W) - lap (WC K W) := by
    rw [hMW]
    conv_lhs => rw [hsplit]
    rw [lap_add_sub]
    abel
  have h1 := trace_WH_le hW K hcp
  have h2 := trace_proj_mul_le_trace hPs hPi (quad_nonneg (WS_symm K hW) (WS_nonneg K hW))
  have h3 := trace_proj_mul_nonneg hPs hPi (quad_nonneg (WC_symm K hW) (WC_nonneg K hW))
  have h4 := trace_lap_WS K hW
  have hmain : (P * (M - (#K : ℝ) • (1 : Matrix V V ℝ))).trace ≤ ∑ v ∈ Kᶜ, deg W v := by
    rw [hLsplit, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add]
    linarith
  -- `S_k ≤ k r + ∑ (λ - r)₊`
  set f := hM.eigenvalues₀
  let g : Fin k ↪ Fin (Fintype.card V) := ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
  have hstep1 : ∑ i : Fin k, f (Fin.castLE hk i) ≤
      k * (#K : ℝ) + ∑ i : Fin k, max (f (Fin.castLE hk i) - #K) 0 := by
    have hle : ∀ i : Fin k, f (Fin.castLE hk i) ≤ (#K : ℝ) + max (f (Fin.castLE hk i) - #K) 0 :=
      fun i => by have := le_max_left (f (Fin.castLE hk i) - #K) 0; linarith
    calc ∑ i : Fin k, f (Fin.castLE hk i)
        ≤ ∑ i : Fin k, ((#K : ℝ) + max (f (Fin.castLE hk i) - #K) 0) :=
          sum_le_sum fun i _ => hle i
      _ = k * (#K : ℝ) + ∑ i : Fin k, max (f (Fin.castLE hk i) - #K) 0 := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hstep2 : ∑ i : Fin k, max (f (Fin.castLE hk i) - #K) 0 ≤ ∑ i, max (f i - #K) 0 := by
    have : ∑ i : Fin k, max (f (Fin.castLE hk i) - #K) 0 =
        ∑ i ∈ univ.map g, max (f i - #K) 0 := by
      rw [sum_map]; rfl
    rw [this]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => le_max_right _ _
  have hre : ∑ j, max (ev j - #K) 0 = ∑ i, max (f i - #K) 0 := by
    set e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
    rw [← e.sum_comp]
    refine sum_congr rfl fun i _ => ?_
    simp [f, e, ev, Matrix.IsHermitian.eigenvalues]
  -- `∑ min(d_v, k) = k r + ∑_{v ∉ K} d_v`
  have hmin : ∑ v, min (deg W v) (k : ℝ) = k * (#K : ℝ) + ∑ v ∈ Kᶜ, deg W v := by
    rw [← Finset.sum_add_sum_compl K]
    have hK1 : ∑ v ∈ K, min (deg W v) (k : ℝ) = k * (#K : ℝ) := by
      rw [Finset.sum_congr rfl fun v hv => min_eq_right (mem_filter.1 hv).2.le, sum_const,
        nsmul_eq_mul, mul_comm]
    have hK2 : ∑ v ∈ Kᶜ, min (deg W v) (k : ℝ) = ∑ v ∈ Kᶜ, deg W v := by
      refine Finset.sum_congr rfl fun v hv => min_eq_left ?_
      have hv' : v ∉ K := mem_compl.1 hv
      by_contra hlt
      exact hv' (mem_filter.2 ⟨mem_univ _, lt_of_not_ge hlt⟩)
    rw [hK1, hK2]
  linarith

/-- The `[0,1]`-weighted form with the canonical Hermitian proof. -/
theorem weighted_gmb' {W : Matrix V V ℝ} (hW : IsWeight W) (k : ℕ) (hk : k ≤ Fintype.card V) :
    ∑ i : Fin k, (lap_isHermitian hW).eigenvalues₀ (Fin.castLE hk i) ≤
      ∑ v, min (deg W v) (k : ℝ) :=
  weighted_gmb hW (lap_isHermitian hW) rfl k hk

/-! ### Grone–Merris (Bai's theorem) -/

/-- **Grone–Merris conjecture (Bai's theorem)**: for every simple graph and every `t ≤ n`,
`λ₁ + ⋯ + λ_t ≤ d'_1 + ⋯ + d'_t`, with `d'_i = #{v : deg v ≥ i}` the conjugate degrees. -/
theorem groneMerris (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (ht : t ≤ Fintype.card V) :
    ∑ i : Fin t, (G.isHermitian_lapMatrix ℝ).eigenvalues₀ (Fin.castLE ht i) ≤
      ∑ i ∈ Icc 1 t, (#(univ.filter (fun v => i ≤ G.degree v)) : ℝ) := by
  have hW : IsWeight (G.adjMatrix ℝ) :=
    ⟨fun u v => by simp [SimpleGraph.adjMatrix_apply, G.adj_comm],
     fun v => by simp,
     fun u v => by rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num,
     fun u v => by rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num⟩
  have hdeg : deg (G.adjMatrix ℝ) = fun v => (G.degree v : ℝ) := by
    funext v
    rw [G.degree_eq_sum_if_adj (R := ℝ)]
    rfl
  have hlap : G.lapMatrix ℝ = lap (G.adjMatrix ℝ) := by
    rw [lap, hdeg]; rfl
  have h := weighted_gmb hW (G.isHermitian_lapMatrix ℝ) hlap t ht
  rw [sum_conj_degree]
  refine h.trans (le_of_eq ?_)
  refine sum_congr rfl fun v _ => ?_
  simp [hdeg, Nat.cast_min]

/-- Bai's theorem for split graphs, the hypothesis of `GMB.lean`, now proved. -/
theorem gmbSplit : GMBSplit V := fun H _ _ _ _ t ht => groneMerris H t ht

end Brouwer.Weighted
