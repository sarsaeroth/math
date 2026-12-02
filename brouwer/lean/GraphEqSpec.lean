import GraphEqThreshold

/-!
# The spectrum of chain (threshold) graphs (Corollary `cor:eq`, spectral part)

For the graph `Γ` of a `k`-chain (equivalently, by `isChain_iff_threshold`, a threshold graph with
clique number `k + 1`), with Laplacian eigenvalues `λ₁ ≥ ⋯ ≥ λ_n` (`eigenvalues₀`, 0-indexed):

* `chain_spectrum`: there are distinct vertices `c₁, …, c_k` (the chain centres) with
  `λ_t = deg c_t + 1` for `t ≤ k`, every other vertex has degree `≤ k`, `λ_t ≥ k + 1` for
  `t ≤ k`, and `λ_{k+1} ≤ k`.
* `threshold_spectrum`: the same, stated for a threshold graph with clique number `k + 1`.
* `weighted_brouwer_eq_iff_threshold` (Corollary `cor:eq`, clean form): for weights in `[0,1]`,
  `λ₁ + ⋯ + λ_k = ∑ W / 2 + C(k+1, 2)` iff `W` is the adjacency matrix of a threshold graph with
  clique number `k + 1`.

General tools: projections `oproj u s` onto spans of orthogonal families, Ky Fan's lower bound
for them, and an upper bound for Ky Fan sums from a quadratic-form inequality
(`sum_eig_le_of_quad`).
-/

open Finset Matrix

namespace Brouwer.Weighted

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Elementary sums -/

lemma sum3_rot {α β γ : Type*} [Fintype α] [Fintype β] (s : Finset γ) (f : α → β → γ → ℝ) :
    ∑ i, ∑ j, ∑ r ∈ s, f i j r = ∑ r ∈ s, ∑ i, ∑ j, f i j r := by
  calc ∑ i, ∑ j, ∑ r ∈ s, f i j r = ∑ i, ∑ r ∈ s, ∑ j, f i j r :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ r ∈ s, ∑ i, ∑ j, f i j r := sum_comm

/-- The first `t` indices of `Fin m`. -/
def lowSet (m t : ℕ) : Finset (Fin m) := univ.filter (fun r : Fin m => r.val < t)

lemma card_lowSet {m t : ℕ} (h : t ≤ m) : #(lowSet m t) = t := by
  have := Fin.card_filter_val_lt (n := m) (m := t)
  unfold lowSet
  rw [this]; omega

lemma lowSet_succ {m t : ℕ} (h : t < m) : lowSet m (t + 1) = insert ⟨t, h⟩ (lowSet m t) := by
  ext r
  simp only [lowSet, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, Fin.val_mk]
  omega

lemma notMem_lowSet {m t : ℕ} (h : t < m) : (⟨t, h⟩ : Fin m) ∉ lowSet m t := by
  simp [lowSet]

lemma lowSet_of_le {m t : ℕ} (h : m ≤ t) : lowSet m t = univ := by
  ext r; simp only [lowSet, mem_filter, mem_univ, true_and, iff_true]; omega

lemma lowSet_mono {m t t' : ℕ} (h : t' ≤ t) : lowSet m t' ⊆ lowSet m t := by
  intro r; simp only [lowSet, mem_filter, mem_univ, true_and]; omega

lemma sum_castLE_succ {n : ℕ} (f : Fin n → ℝ) (t : ℕ) (h : t + 1 ≤ n) :
    ∑ i : Fin (t + 1), f (Fin.castLE h i) =
      ∑ i : Fin t, f (Fin.castLE (by omega) i) + f ⟨t, by omega⟩ := by
  rw [Fin.sum_univ_castSucc]
  rfl

/-! ### Sorted fractional knapsack -/

/-- For antitone nonnegative values `a` and fractions `C ∈ [0,1]` of total `≤ p`,
`∑ a C ≤ a₀ + ⋯ + a_{p-1}`. -/
lemma knapsack_sorted {m : ℕ} (a C : Fin m → ℝ) (ha : Antitone a) (ha0 : ∀ r, 0 ≤ a r)
    (hC0 : ∀ r, 0 ≤ C r) (hC1 : ∀ r, C r ≤ 1) (p : ℕ) (hp : ∑ r, C r ≤ p) :
    ∑ r, a r * C r ≤ ∑ r ∈ lowSet m p, a r := by
  by_cases hpm : m ≤ p
  · rw [lowSet_of_le hpm]
    exact sum_le_sum fun r _ => by nlinarith [ha0 r, hC1 r]
  · push_neg at hpm
    set θ := a ⟨p, hpm⟩ with hθ
    have hθ0 : 0 ≤ θ := ha0 _
    have hpt : ∀ r, a r * C r ≤
        (if r.val < p then a r else 0) + θ * (C r - if r.val < p then 1 else 0) := by
      intro r
      by_cases hr : r.val < p
      · rw [if_pos hr, if_pos hr]
        have : θ ≤ a r := ha (Fin.le_iff_val_le_val.2 (by simp only [Fin.val_mk]; omega))
        nlinarith [hC1 r]
      · rw [if_neg hr, if_neg hr]
        have : a r ≤ θ := ha (Fin.le_iff_val_le_val.2 (by simp only [Fin.val_mk]; omega))
        nlinarith [hC0 r]
    have hsum := sum_le_sum fun r (_ : r ∈ univ) => hpt r
    have e1 : ∑ r, (if r.val < p then a r else 0) = ∑ r ∈ lowSet m p, a r := by
      rw [lowSet, sum_filter]
    have e2 : ∑ r : Fin m, (if r.val < p then (1 : ℝ) else 0) = p := by
      rw [sum_boole]; exact_mod_cast card_lowSet hpm.le
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, e1, e2] at hsum
    nlinarith

/-! ### Orthogonal families and their projections -/

section Orth

variable {m : ℕ}

/-- `β_r(y) = (u_r · y)² / ‖u_r‖²`. -/
noncomputable def beta (u : Fin m → V → ℝ) (r : Fin m) (y : V → ℝ) : ℝ :=
  (u r ⬝ᵥ y) ^ 2 / (u r ⬝ᵥ u r)

/-- `∑_{r ∈ s} u_r u_rᵀ / ‖u_r‖²`, the projection onto `span {u_r : r ∈ s}` for orthogonal
`u`. -/
noncomputable def oproj (u : Fin m → V → ℝ) (s : Finset (Fin m)) : Matrix V V ℝ :=
  Matrix.of fun i j => ∑ r ∈ s, u r i * u r j / (u r ⬝ᵥ u r)

variable {u : Fin m → V → ℝ}

lemma oproj_symm (s : Finset (Fin m)) (i j : V) : oproj u s j i = oproj u s i j := by
  simp only [oproj, of_apply]
  exact sum_congr rfl fun r _ => by ring

lemma oproj_transpose (s : Finset (Fin m)) : (oproj u s)ᵀ = oproj u s := by
  ext i j
  exact oproj_symm s i j

lemma oproj_mul_self (horth : ∀ r r', r ≠ r' → u r ⬝ᵥ u r' = 0)
    (hpos : ∀ r, u r ⬝ᵥ u r ≠ 0) (s : Finset (Fin m)) :
    oproj u s * oproj u s = oproj u s := by
  ext i j
  simp only [Matrix.mul_apply, oproj, of_apply]
  have e1 : ∀ l, (∑ r ∈ s, u r i * u r l / (u r ⬝ᵥ u r)) *
      (∑ r' ∈ s, u r' l * u r' j / (u r' ⬝ᵥ u r')) =
      ∑ r ∈ s, ∑ r' ∈ s, u r i * u r' j / ((u r ⬝ᵥ u r) * (u r' ⬝ᵥ u r')) * (u r l * u r' l) := by
    intro l
    rw [sum_mul_sum]
    exact sum_congr rfl fun r _ => sum_congr rfl fun r' _ => by ring
  calc ∑ l, (∑ r ∈ s, u r i * u r l / (u r ⬝ᵥ u r)) *
        (∑ r' ∈ s, u r' l * u r' j / (u r' ⬝ᵥ u r'))
      = ∑ l, ∑ r ∈ s, ∑ r' ∈ s,
          u r i * u r' j / ((u r ⬝ᵥ u r) * (u r' ⬝ᵥ u r')) * (u r l * u r' l) :=
        sum_congr rfl fun l _ => e1 l
    _ = ∑ r ∈ s, ∑ l, ∑ r' ∈ s,
          u r i * u r' j / ((u r ⬝ᵥ u r) * (u r' ⬝ᵥ u r')) * (u r l * u r' l) := sum_comm
    _ = ∑ r ∈ s, ∑ r' ∈ s, ∑ l,
          u r i * u r' j / ((u r ⬝ᵥ u r) * (u r' ⬝ᵥ u r')) * (u r l * u r' l) :=
        sum_congr rfl fun r _ => sum_comm
    _ = ∑ r ∈ s, ∑ r' ∈ s, u r i * u r' j / ((u r ⬝ᵥ u r) * (u r' ⬝ᵥ u r')) * (u r ⬝ᵥ u r') := by
        simp only [dotProduct, mul_sum]
    _ = ∑ r ∈ s, u r i * u r j / (u r ⬝ᵥ u r) := by
        refine sum_congr rfl fun r hr => ?_
        rw [sum_eq_single r]
        · field_simp [hpos r]
        · intro r' _ hne
          rw [horth r r' (Ne.symm hne)]
          ring
        · intro h
          exact absurd hr h

lemma oproj_trace (hpos : ∀ r, u r ⬝ᵥ u r ≠ 0) (s : Finset (Fin m)) :
    (oproj u s).trace = #s := by
  simp only [Matrix.trace, Matrix.diag, oproj, of_apply]
  rw [sum_comm]
  simp only [← sum_div]
  rw [sum_congr rfl fun r _ =>
    (show (∑ i, u r i * u r i) / (u r ⬝ᵥ u r) = 1 from div_self (hpos r))]
  simp

lemma trace_oproj_mul {A : Matrix V V ℝ} (hA : ∀ i j, A j i = A i j) (s : Finset (Fin m)) :
    (oproj u s * A).trace = ∑ r ∈ s, (u r ⬝ᵥ (A *ᵥ u r)) / (u r ⬝ᵥ u r) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, oproj, of_apply, dotProduct, mulVec, sum_mul,
    mul_sum, sum_div]
  rw [sum3_rot]
  refine sum_congr rfl fun r _ => ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hA i j]
  ring

lemma quad_oproj (s : Finset (Fin m)) (y : V → ℝ) :
    y ⬝ᵥ (oproj u s *ᵥ y) = ∑ r ∈ s, beta u r y := by
  simp only [dotProduct, mulVec, oproj, of_apply, sum_mul, mul_sum]
  rw [sum3_rot]
  refine sum_congr rfl fun r _ => ?_
  simp only [beta, dotProduct, sq, sum_mul_sum, sum_div]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end Orth

/-! ### Projections: quadratic forms -/

lemma dot_mulVec_symm {P : Matrix V V ℝ} (hPs : ∀ i j, P j i = P i j) (y z : V → ℝ) :
    (P *ᵥ y) ⬝ᵥ z = y ⬝ᵥ (P *ᵥ z) := by
  simp only [dotProduct, mulVec, sum_mul, mul_sum]
  calc ∑ i, ∑ j, P i j * y j * z i = ∑ j, ∑ i, P i j * y j * z i := sum_comm
    _ = ∑ j, ∑ i, y j * (P j i * z i) :=
        sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hPs i j]; ring

lemma quad_proj {P : Matrix V V ℝ} (hPs : ∀ i j, P j i = P i j) (hPi : P * P = P)
    (x : V → ℝ) : x ⬝ᵥ (P *ᵥ x) = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
  rw [dot_mulVec_symm hPs, mulVec_mulVec, hPi]

lemma quad_proj_le {P : Matrix V V ℝ} (hPs : ∀ i j, P j i = P i j) (hPi : P * P = P)
    (x : V → ℝ) : x ⬝ᵥ (P *ᵥ x) ≤ x ⬝ᵥ x := by
  have h1 := quad_proj hPs hPi x
  have h2 : 0 ≤ (x - P *ᵥ x) ⬝ᵥ (x - P *ᵥ x) :=
    sum_nonneg fun i _ => mul_self_nonneg _
  have h3 : (x - P *ᵥ x) ⬝ᵥ (x - P *ᵥ x) = x ⬝ᵥ x - x ⬝ᵥ (P *ᵥ x) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, ← h1, dotProduct_comm (P *ᵥ x) x]
    ring
  linarith

lemma quad_proj_nonneg {P : Matrix V V ℝ} (hPs : ∀ i j, P j i = P i j) (hPi : P * P = P)
    (x : V → ℝ) : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
  rw [quad_proj hPs hPi]
  exact sum_nonneg fun i _ => mul_self_nonneg _

/-- `tr (P A) = ∑_j (P e_j)ᵀ A (P e_j)` for an orthogonal projection `P`. -/
lemma trace_proj_mul_eq_sum_quad {P A : Matrix V V ℝ} (hPs : ∀ i j, P j i = P i j)
    (hPi : P * P = P) (hA : ∀ i j, A j i = A i j) :
    (P * A).trace = ∑ j, (fun i => P i j) ⬝ᵥ (A *ᵥ fun i => P i j) := by
  have hmul : ∀ a b, ∑ l, P a l * P l b = P a b := fun a b => by
    have := congrFun (congrFun hPi a) b
    rwa [Matrix.mul_apply] at this
  simp only [dotProduct, mulVec, mul_sum]
  rw [(sum3_rot univ (fun a b j => P a j * (A a b * P b j))).symm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have : ∑ j, P a j * (A a b * P b j) = A a b * ∑ l, P a l * P l b := by
    rw [mul_sum]; exact sum_congr rfl fun l _ => by rw [hPs b l]; ring
  rw [this, hmul, hA a b]
  ring

/-! ### Ky Fan bounds from an orthogonal family -/

section KyFan

variable {m : ℕ} {u : Fin m → V → ℝ}

/-- **Ky Fan, lower bound**: `∑_{r < t} u_rᵀ A u_r / ‖u_r‖² ≤ λ₁ + ⋯ + λ_t`. -/
theorem sum_eig_ge_of_orth {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (horth : ∀ r r', r ≠ r' → u r ⬝ᵥ u r' = 0) (hpos : ∀ r, u r ⬝ᵥ u r ≠ 0)
    {t : ℕ} (htm : t ≤ m) (htn : t ≤ Fintype.card V) :
    ∑ r ∈ lowSet m t, (u r ⬝ᵥ (A *ᵥ u r)) / (u r ⬝ᵥ u r) ≤
      ∑ i : Fin t, hA.eigenvalues₀ (Fin.castLE htn i) := by
  have hAs : ∀ i j, A j i = A i j := fun i j => by simpa using hA.apply i j
  have h := trace_mul_le_sum_eigenvalues₀ hA (oproj_transpose (u := u) (lowSet m t))
    (oproj_mul_self horth hpos _) t htn (by rw [oproj_trace hpos, card_lowSet htm])
  rwa [trace_oproj_mul hAs] at h

/-- **Ky Fan, upper bound from a quadratic-form inequality**: if
`yᵀ A y ≤ ∑_r μ_r β_r(y) + c (‖y‖² - ∑_r β_r(y))` for all `y`, with `μ` antitone and
`μ ≥ c ≥ 0`, then `λ₁ + ⋯ + λ_t ≤ ∑_{r < t} (μ_r - c) + c t`. -/
theorem sum_eig_le_of_quad {A : Matrix V V ℝ} (hA : A.IsHermitian) (h1 : A *ᵥ (1 : V → ℝ) = 0)
    (horth : ∀ r r', r ≠ r' → u r ⬝ᵥ u r' = 0) (hpos : ∀ r, 0 < u r ⬝ᵥ u r)
    (μ : Fin m → ℝ) (hμ : Antitone μ) (c : ℝ) (hc0 : 0 ≤ c) (hμc : ∀ r, c ≤ μ r)
    (hq : ∀ y, y ⬝ᵥ (A *ᵥ y) ≤ ∑ r, μ r * beta u r y + c * (y ⬝ᵥ y - ∑ r, beta u r y))
    (t : ℕ) (htn : t ≤ Fintype.card V) :
    ∑ i : Fin t, hA.eigenvalues₀ (Fin.castLE htn i) ≤ ∑ r ∈ lowSet m t, (μ r - c) + c * t := by
  have hAs : ∀ i j, A j i = A i j := fun i j => by simpa using hA.apply i j
  have hpos' : ∀ r, u r ⬝ᵥ u r ≠ 0 := fun r => (hpos r).ne'
  obtain ⟨P, hP, t', ht', hPt, hle⟩ := exists_centered_proj₀ hA h1 t htn
  have hPs : ∀ i j, P j i = P i j := hP.apply_comm
  set y : V → V → ℝ := fun j i => P i j with hy
  -- the columns
  have htr := trace_proj_mul_eq_sum_quad hPs hP.idem hAs
  have hT : ∑ j, y j ⬝ᵥ y j = t' := by
    have : ∀ j, y j ⬝ᵥ y j = P j j := by
      intro j
      rw [← hP.sum_sq_row j]
      simp only [hy, dotProduct, sq]
      exact sum_congr rfl fun i _ => by rw [hPs j i]
    simp only [this]
    simpa [Matrix.trace] using hPt
  set C : Fin m → ℝ := fun r => ∑ j, beta u r (y j) with hC
  have hCeq : ∀ r, C r = (u r ⬝ᵥ (P *ᵥ u r)) / (u r ⬝ᵥ u r) := by
    intro r
    have hcol : ∀ j, u r ⬝ᵥ y j = (P *ᵥ u r) j := by
      intro j
      simp only [hy, dotProduct, mulVec]
      exact sum_congr rfl fun i _ => by rw [hPs i j]; ring
    simp only [hC, beta, hcol, ← sum_div]
    rw [quad_proj hPs hP.idem]
    simp [dotProduct, sq]
  have hC0 : ∀ r, 0 ≤ C r := fun r => by
    rw [hCeq]; exact div_nonneg (quad_proj_nonneg hPs hP.idem _) (hpos r).le
  have hC1 : ∀ r, C r ≤ 1 := fun r => by
    rw [hCeq, div_le_one (hpos r)]; exact quad_proj_le hPs hP.idem _
  have hCsum : ∑ r, C r ≤ t' := by
    simp only [hC]
    rw [sum_comm, ← hT]
    refine sum_le_sum fun j _ => ?_
    rw [← quad_oproj]
    exact quad_proj_le (oproj_symm (u := u) univ) (oproj_mul_self horth hpos' univ) _
  -- the bound
  have hstep : (P * A).trace ≤ ∑ r, (μ r - c) * C r + c * t' := by
    rw [htr, ← hT]
    calc ∑ j, y j ⬝ᵥ (A *ᵥ y j)
        ≤ ∑ j, (∑ r, μ r * beta u r (y j) + c * (y j ⬝ᵥ y j - ∑ r, beta u r (y j))) :=
          sum_le_sum fun j _ => hq (y j)
      _ = ∑ j, (∑ r, (μ r - c) * beta u r (y j) + c * (y j ⬝ᵥ y j)) := by
          refine sum_congr rfl fun j _ => ?_
          simp only [sub_mul, sum_sub_distrib, mul_sub, mul_sum]
          ring
      _ = ∑ r, (μ r - c) * C r + c * ∑ j, y j ⬝ᵥ y j := by
          rw [sum_add_distrib, ← mul_sum]
          congr 1
          rw [sum_comm]
          simp only [hC, mul_sum]
  have hks := knapsack_sorted (fun r => μ r - c) C (fun r r' h => by linarith [hμ h])
    (fun r => by linarith [hμc r]) hC0 hC1 t' hCsum
  have hmono : ∑ r ∈ lowSet m t', (μ r - c) ≤ ∑ r ∈ lowSet m t, (μ r - c) :=
    sum_le_sum_of_subset_of_nonneg (lowSet_mono ht') fun r _ _ => by linarith [hμc r]
  have htt : (t' : ℝ) ≤ t := by exact_mod_cast ht'
  have := mul_le_mul_of_nonneg_left htt hc0
  linarith

end KyFan

/-! ### Quadratic forms of relations -/

open Classical in
/-- The Laplacian quadratic form `½ ∑_{a,b : G a b} (y_a - y_b)²` of a relation `G`. -/
noncomputable def qf (G : V → V → Prop) (y : V → ℝ) : ℝ :=
  (∑ a, ∑ b, if G a b then (y a - y b) ^ 2 else 0) / 2

open Classical in
/-- The degree `#{b : G a b}` of a vertex in a relation. -/
noncomputable def rdeg (G : V → V → Prop) (a : V) : ℕ := #(univ.filter (G a))

open Classical in
lemma qf_or (P Q : V → V → Prop) (hdisj : ∀ a b, P a b → ¬ Q a b) (y : V → ℝ) :
    qf (fun a b => P a b ∨ Q a b) y = qf P y + qf Q y := by
  unfold qf
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases hP : P a b
  · rw [if_pos (Or.inl hP), if_pos hP, if_neg (hdisj a b hP), add_zero]
  · by_cases hQ : Q a b
    · rw [if_pos (Or.inr hQ), if_neg hP, if_pos hQ, zero_add]
    · rw [if_neg (by tauto), if_neg hP, if_neg hQ, add_zero]

open Classical in
lemma qf_congr (G : V → V → Prop) {y z : V → ℝ} (h : ∀ a b, G a b → y a - y b = z a - z b) :
    qf G y = qf G z := by
  unfold qf
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases hG : G a b
  · rw [if_pos hG, if_pos hG, h a b hG]
  · rw [if_neg hG, if_neg hG]

open Classical in
lemma qf_star (v : V) (S : Finset V) (y : V → ℝ) :
    qf (star v S) y = ∑ b ∈ S.erase v, (y v - y b) ^ 2 := by
  unfold qf
  set F : V → ℝ := fun b => if b ∈ S.erase v then (y v - y b) ^ 2 else 0 with hF
  have h : ∀ a b, (if star v S a b then (y a - y b) ^ 2 else 0) =
      (if a = v then F b else 0) + (if b = v then F a else 0) := by
    intro a b
    by_cases ha : a = v
    · rw [if_pos ha]
      by_cases hb : b = v
      · rw [if_pos hb]
        have h1 : ¬ star v S a b := by rw [ha, hb]; simp [star]
        have h2 : b ∉ S.erase v := by rw [hb]; simp
        have h3 : a ∉ S.erase v := by rw [ha]; simp
        simp only [hF, if_neg h1, if_neg h2, if_neg h3]; ring
      · rw [if_neg hb, add_zero]
        have hs : star v S a b ↔ b ∈ S.erase v := by rw [ha]; simp [star, mem_erase, hb]
        by_cases hm : b ∈ S.erase v
        · rw [if_pos (hs.2 hm), hF]; simp only [if_pos hm, ha]
        · rw [if_neg (fun h => hm (hs.1 h)), hF]; simp only [if_neg hm]
    · rw [if_neg ha, zero_add]
      by_cases hb : b = v
      · rw [if_pos hb]
        have hs : star v S a b ↔ a ∈ S.erase v := by rw [hb]; simp [star, mem_erase, ha]
        by_cases hm : a ∈ S.erase v
        · rw [if_pos (hs.2 hm), hF]; simp only [if_pos hm, hb]; ring
        · rw [if_neg (fun h => hm (hs.1 h)), hF]; simp only [if_neg hm]
      · rw [if_neg hb]
        have : ¬ star v S a b := by simp [star, ha, hb]
        rw [if_neg this]
  simp only [h, sum_add_distrib]
  have e1 : ∑ a, ∑ b, (if a = v then F b else 0) = ∑ b, F b := by
    rw [sum_comm]; simp
  have e2 : ∑ a, ∑ b, (if b = v then F a else 0) = ∑ a, F a := by simp
  rw [e1, e2]
  simp only [hF, sum_ite_mem, univ_inter]
  ring

open Classical in
/-- `yᵀ L_W y = qf G y` when `W` is the 0/1 adjacency matrix of a symmetric relation `G`. -/
lemma quad_lap_eq_qf {W : Matrix V V ℝ} (hs : ∀ u v, W v u = W u v) {G : V → V → Prop}
    (hWG : ∀ u v, W u v = if G u v then 1 else 0) (y : V → ℝ) :
    y ⬝ᵥ (lap W *ᵥ y) = qf G y := by
  have hS : y ⬝ᵥ (lap W *ᵥ y) = ∑ u, ∑ v, W u v * (y u * (y u - y v)) := by
    simp only [dotProduct, lap_mulVec_apply, Finset.mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have hS' : ∑ u, ∑ v, W u v * (y u * (y u - y v)) =
      ∑ u, ∑ v, W u v * (y v * (y v - y u)) := by
    calc ∑ u, ∑ v, W u v * (y u * (y u - y v))
        = ∑ v, ∑ u, W u v * (y u * (y u - y v)) := Finset.sum_comm
      _ = ∑ u, ∑ v, W u v * (y v * (y v - y u)) :=
          sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hs a b]
  have h2 : 2 * (y ⬝ᵥ (lap W *ᵥ y)) = ∑ u, ∑ v, W u v * (y u - y v) ^ 2 := by
    rw [two_mul]
    nth_rewrite 2 [hS.trans hS']
    rw [hS, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  have h3 : ∑ u, ∑ v, W u v * (y u - y v) ^ 2 =
      ∑ a, ∑ b, if G a b then (y a - y b) ^ 2 else 0 := by
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [hWG]
    by_cases hG : G a b
    · rw [if_pos hG, if_pos hG, one_mul]
    · rw [if_neg hG, if_neg hG, zero_mul]
  unfold qf
  rw [← h3, ← h2]
  ring

/-! ### Spectral data of chains -/

/-- Sums of functions supported on `S`. -/
lemma sum_eq_add_sum_erase {S : Finset V} {v : V} (hvS : v ∈ S) (f : V → ℝ)
    (hf : ∀ a, a ∉ S → f a = 0) : ∑ a, f a = f v + ∑ a ∈ S.erase v, f a := by
  rw [add_sum_erase S f hvS]
  exact (sum_subset (subset_univ S) fun a _ ha => hf a ha).symm

open Classical in
/-- **Lemma `lem:chain`(b)–(c), in quadratic-form form**: a `k`-chain carries orthogonal
vectors `u_1, …, u_k` with Rayleigh quotients `μ_t = deg(c_t) + 1` (`c_t` the chain centres),
`μ` antitone, `μ_t ≥ k + 1`, and `yᵀ L_Γ y ≤ ∑_t μ_t β_t(y) + k (‖y‖² - ∑_t β_t(y))` for all `y`. -/
theorem IsChain.spec {k : ℕ} {S : Finset V} {G : V → V → Prop} (hG : IsChain k S G) :
    ∃ (u : Fin k → V → ℝ) (μ : Fin k → ℝ) (c : Fin k → V),
      (∀ r r', r ≠ r' → u r ⬝ᵥ u r' = 0) ∧ (∀ r, 0 < u r ⬝ᵥ u r) ∧
      (∀ r a, a ∉ S → u r a = 0) ∧ (∀ r, ∑ a, u r a = 0) ∧
      (∀ r, qf G (u r) = μ r * (u r ⬝ᵥ u r)) ∧
      (∀ y, qf G y ≤ ∑ r, μ r * beta u r y + k * (y ⬝ᵥ y - ∑ r, beta u r y)) ∧
      Antitone μ ∧ (∀ r, (k : ℝ) + 1 ≤ μ r) ∧ (∀ r, μ r ≤ #S) ∧ (0 < k → k + 1 ≤ #S) ∧
      Function.Injective c ∧ (∀ r, c r ∈ S) ∧ (∀ r, μ r = rdeg G (c r) + 1) ∧
      (∀ x, x ∉ Set.range c → rdeg G x ≤ k) := by
  induction hG with
  | zero S =>
    refine ⟨fun r => r.elim0, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0,
      fun r => r.elim0, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0, ?_,
      by intro a; exact a.elim0, fun r => r.elim0, fun r => r.elim0,
      fun h => absurd h (lt_irrefl 0),
      by intro a; exact a.elim0, fun r => r.elim0, fun r => r.elim0, ?_⟩
    · intro y; simp [qf]
    · intro x _
      simp only [rdeg]
      rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      intro _ _ h
      exact h
  | @succ k S T G v hvS hne hTS hG ih =>
    obtain ⟨u', μ', c', horth', hpos', hsupp', hsum', hqf', hq', hanti', hlow', hup', hsize',
      hinj', hmem', hdeg', hdeg2'⟩ := ih
    have hGmem := hG.mem
    have hvT : v ∉ T := fun h => notMem_erase v S (hTS h)
    have hTS' : ∀ a ∈ T, a ∈ S ∧ a ≠ v := fun a ha => by
      have := hTS ha; rw [mem_erase] at this; exact ⟨this.2, this.1⟩
    have hsupp'' : ∀ r a, u' r a ≠ 0 → a ∈ T := fun r a h => by
      by_contra ha; exact h (hsupp' r a ha)
    set s : ℝ := (#S : ℝ) with hs
    have hS1 : 1 ≤ #S := card_pos.2 ⟨v, hvS⟩
    have hEcard : (#(S.erase v) : ℝ) = s - 1 := by
      rw [card_erase_of_mem hvS, Nat.cast_sub hS1]; simp [hs]
    have hS2 : (2 : ℝ) ≤ s := by
      have : 1 ≤ #(S.erase v) := card_pos.2 hne
      have : (1 : ℝ) ≤ #(S.erase v) := by exact_mod_cast this
      linarith
    have hTcard : #T ≤ #S - 1 := by
      have := card_le_card hTS; rw [card_erase_of_mem hvS] at this; exact this
    have hs0 : s ≠ 0 := by linarith
    have hs1 : s - 1 ≠ 0 := by linarith
    -- the new vector
    set u1 : V → ℝ := fun a => (if a = v then 1 else 0) - (if a ∈ S then 1 / s else 0) with hu1
    have hu1v : u1 v = 1 - 1 / s := by simp [hu1, hvS]
    have hu1E : ∀ a ∈ S.erase v, u1 a = -(1 / s) := by
      intro a ha
      rw [mem_erase] at ha
      simp [hu1, ha.1, ha.2]
    have hu1out : ∀ a, a ∉ S → u1 a = 0 := by
      intro a ha
      have : a ≠ v := fun h => ha (h ▸ hvS)
      simp [hu1, ha, this]
    have hu1T : ∀ a ∈ T, u1 a = -(1 / s) := fun a ha => hu1E a (hTS ha)
    set n1 : ℝ := u1 ⬝ᵥ u1 with hn1
    have hn1v : n1 = (s - 1) / s := by
      rw [hn1, dotProduct, sum_eq_add_sum_erase hvS (fun a => u1 a * u1 a)
        (fun a ha => by simp [hu1out a ha])]
      rw [sum_congr rfl fun a ha => by rw [hu1E a ha], sum_const, nsmul_eq_mul, hEcard, hu1v]
      field_simp
      ring
    have hn1pos : 0 < n1 := by rw [hn1v]; exact div_pos (by linarith) (by linarith)
    have hsum1 : ∑ a, u1 a = 0 := by
      rw [sum_eq_add_sum_erase hvS u1 hu1out, sum_congr rfl hu1E, sum_const, nsmul_eq_mul,
        hEcard, hu1v]
      field_simp
      ring
    have horth1 : ∀ r, u1 ⬝ᵥ u' r = 0 := by
      intro r
      have : ∀ a, u1 a * u' r a = -(1 / s) * u' r a := by
        intro a
        by_cases h : u' r a = 0
        · rw [h]; ring
        · rw [hu1T a (hsupp'' r a h)]
      simp only [dotProduct, this, ← mul_sum, hsum' r, mul_zero]
    have hu'v : ∀ r, u' r v = 0 := fun r => hsupp' r v hvT
    -- quadratic forms
    have hdisj : ∀ a b, star v S a b → ¬ G a b := by
      intro a b hst hg
      obtain ⟨ha, hb, -⟩ := hGmem a b hg
      rcases hst with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hvT ha
      · exact hvT hb
    have hqf_or : ∀ y, qf (fun a b => star v S a b ∨ G a b) y = qf (star v S) y + qf G y :=
      qf_or _ _ hdisj
    have hqG_shift : ∀ (y : V → ℝ) (α : ℝ), qf G y = qf G (fun a => y a - α * u1 a) := by
      intro y α
      refine qf_congr G fun a b hab => ?_
      obtain ⟨ha, hb, -⟩ := hGmem a b hab
      rw [hu1T a ha, hu1T b hb]
      ring
    have hqG1 : qf G u1 = 0 := by
      rw [hqG_shift u1 1]
      have : (fun a => u1 a - 1 * u1 a) = fun _ => (0 : ℝ) := by funext a; ring
      rw [this]; simp [qf]
    have hqs1 : qf (star v S) u1 = s - 1 := by
      rw [qf_star, sum_congr rfl fun b hb => by rw [hu1E b hb, hu1v], sum_const, nsmul_eq_mul,
        hEcard]
      ring
    have hqs' : ∀ r, qf (star v S) (u' r) = u' r ⬝ᵥ u' r := by
      intro r
      rw [qf_star, dotProduct, sum_eq_add_sum_erase hvS (fun a => u' r a * u' r a)
        (fun a ha => by rw [hsupp' r a (fun h => ha (hTS' a h).1)]; ring)]
      rw [hu'v]
      simp only [zero_sub, mul_zero, zero_add]
      exact sum_congr rfl fun b _ => by ring
    -- the star bound
    have hstar_le : ∀ y : V → ℝ, qf (star v S) y ≤ (s - 1) * ((u1 ⬝ᵥ y) ^ 2 / n1) + y ⬝ᵥ y := by
      intro y
      have hq : qf (star v S) y = (s - 1) * y v ^ 2 - 2 * y v * (∑ b ∈ S.erase v, y b) +
          ∑ b ∈ S.erase v, y b ^ 2 := by
        rw [qf_star]
        have : ∀ b, (y v - y b) ^ 2 = y v ^ 2 - 2 * y v * y b + y b ^ 2 := fun b => by ring
        simp only [this, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hEcard,
          ← mul_sum]
        all_goals ring
      have hdot : u1 ⬝ᵥ y = (1 - 1 / s) * y v - (∑ b ∈ S.erase v, y b) / s := by
        rw [dotProduct, sum_eq_add_sum_erase hvS (fun b => u1 b * y b)
          (fun b hb => by simp [hu1out b hb]), hu1v,
          sum_congr rfl fun b hb => by rw [hu1E b hb], ← mul_sum]
        ring
      have hyy : y v ^ 2 + ∑ b ∈ S.erase v, y b ^ 2 ≤ y ⬝ᵥ y := by
        have h1 : ∑ b ∈ S, y b ^ 2 ≤ ∑ b, y b ^ 2 :=
          sum_le_univ_sum_of_nonneg fun b => sq_nonneg _
        rw [← add_sum_erase S (fun b => y b ^ 2) hvS] at h1
        have h2 : y ⬝ᵥ y = ∑ b, y b ^ 2 := by simp [dotProduct, sq]
        rw [h2]; exact h1
      have key : ∀ a σ τ : ℝ, (s - 1) * (((1 - 1 / s) * a - σ / s) ^ 2 / ((s - 1) / s)) +
          (a ^ 2 + τ) - ((s - 1) * a ^ 2 - 2 * a * σ + τ) = (a + σ) ^ 2 / s := by
        intro a σ τ
        field_simp
        ring
      have hk := key (y v) (∑ b ∈ S.erase v, y b) (∑ b ∈ S.erase v, y b ^ 2)
      have hnn : 0 ≤ (y v + ∑ b ∈ S.erase v, y b) ^ 2 / s := div_nonneg (sq_nonneg _) (by linarith)
      rw [hq, hdot, hn1v]
      linarith
    -- assemble
    refine ⟨Fin.cons u1 u', Fin.cons s (fun r => μ' r + 1), Fin.cons v c', ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- orthogonality
      intro r r' hrr'
      induction r using Fin.cases with
      | zero =>
        induction r' using Fin.cases with
        | zero => exact absurd rfl hrr'
        | succ r' => simpa using horth1 r'
      | succ r =>
        induction r' using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [dotProduct_comm]; exact horth1 r
        | succ r' =>
          simp only [Fin.cons_succ]
          exact horth' r r' fun h => hrr' (by rw [h])
    · intro r
      induction r using Fin.cases with
      | zero => simpa using hn1pos
      | succ r => simpa using hpos' r
    · intro r a ha
      induction r using Fin.cases with
      | zero => simpa using hu1out a ha
      | succ r => simpa using hsupp' r a (fun h => ha (hTS' a h).1)
    · intro r
      induction r using Fin.cases with
      | zero => simpa using hsum1
      | succ r => simpa using hsum' r
    · intro r
      induction r using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        rw [hqf_or, hqs1, hqG1, ← hn1, hn1v]
        field_simp
        ring
      | succ r =>
        simp only [Fin.cons_succ]
        rw [hqf_or, hqs', hqf' r]
        ring
    · -- the quadratic-form bound
      intro y
      set α := (u1 ⬝ᵥ y) / n1 with hα
      set y' : V → ℝ := fun a => y a - α * u1 a with hy'
      have hb' : ∀ r, beta u' r y' = beta u' r y := by
        intro r
        have : u' r ⬝ᵥ y' = u' r ⬝ᵥ y := by
          have e : y' = y - α • u1 := by funext a; simp [hy']
          rw [e, dotProduct_sub, dotProduct_smul, dotProduct_comm (u' r) u1, horth1 r]
          simp
        simp only [beta, this]
      have hyy' : y' ⬝ᵥ y' = y ⬝ᵥ y - (u1 ⬝ᵥ y) ^ 2 / n1 := by
        have e : y' = y - α • u1 := by funext a; simp [hy']
        have hn1ne : n1 ≠ 0 := hn1pos.ne'
        rw [e]
        simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [dotProduct_comm y u1, ← hn1, hα]
        field_simp
        ring
      have hIH := hq' y'
      rw [show qf G y' = qf G y from (hqG_shift y α).symm] at hIH
      simp only [hb', hyy'] at hIH
      rw [hqf_or, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hst := hstar_le y
      have hbeta0 : beta (Fin.cons u1 u' : Fin (k + 1) → V → ℝ) 0 y = (u1 ⬝ᵥ y) ^ 2 / n1 := by
        simp [beta, hn1]
      have hbetas : ∀ r, beta (Fin.cons u1 u' : Fin (k + 1) → V → ℝ) r.succ y = beta u' r y := by
        intro r; simp [beta]
      rw [hbeta0]
      simp only [hbetas, add_mul, sum_add_distrib, one_mul]
      push_cast
      linarith
    · -- antitone
      intro r r' hle
      induction r using Fin.cases with
      | zero =>
        induction r' using Fin.cases with
        | zero => exact le_rfl
        | succ r' =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          have h1 := hup' r'
          have h2 : (#T : ℝ) ≤ s - 1 := by
            rw [hs]; have := hTcard
            have h3 : ((#S - 1 : ℕ) : ℝ) = (#S : ℝ) - 1 := by rw [Nat.cast_sub hS1]; simp
            rw [← h3]; exact_mod_cast this
          linarith
      | succ r =>
        induction r' using Fin.cases with
        | zero => exact absurd hle (not_le.2 (Fin.succ_pos r))
        | succ r' =>
          simp only [Fin.cons_succ]
          have := hanti' (Fin.succ_le_succ_iff.1 hle)
          linarith
    · -- lower bound
      intro r
      induction r using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        push_cast
        rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk; push_cast; linarith
        · have h1 := hsize' hk
          have h2 : k + 2 ≤ #S := by omega
          have h3 : ((k + 2 : ℕ) : ℝ) ≤ s := by rw [hs]; exact_mod_cast h2
          push_cast at h3
          linarith
      | succ r =>
        simp only [Fin.cons_succ]
        push_cast
        linarith [hlow' r]
    · -- upper bound
      intro r
      induction r using Fin.cases with
      | zero => simp [hs]
      | succ r =>
        simp only [Fin.cons_succ]
        have h1 := hup' r
        have h3 : ((#S - 1 : ℕ) : ℝ) = (#S : ℝ) - 1 := by rw [Nat.cast_sub hS1]; simp
        have h2 : (#T : ℝ) ≤ (#S : ℝ) - 1 := by rw [← h3]; exact_mod_cast hTcard
        linarith
    · -- size
      intro _
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        have : 1 ≤ #(S.erase v) := card_pos.2 hne
        rw [card_erase_of_mem hvS] at this
        omega
      · have := hsize' hk
        omega
    · -- injective
      rw [Fin.cons_injective_iff]
      refine ⟨fun ⟨r, hr⟩ => hvT (hr ▸ hmem' r), hinj'⟩
    · intro r
      induction r using Fin.cases with
      | zero => simpa using hvS
      | succ r => simpa using (hTS' _ (hmem' r)).1
    · -- degrees of centres
      intro r
      induction r using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        have : univ.filter (fun b => star v S v b ∨ G v b) = S.erase v := by
          ext b
          rw [mem_filter, mem_erase]
          constructor
          · rintro ⟨-, (⟨-, hb, hbv⟩ | ⟨rfl, -, h⟩) | hg⟩
            · exact ⟨hbv, hb⟩
            · exact absurd rfl h
            · exact absurd (hGmem v b hg).1 hvT
          · rintro ⟨hbv, hb⟩
            exact ⟨mem_univ _, Or.inl (Or.inl ⟨rfl, hb, hbv⟩)⟩
        simp only [rdeg, this, hEcard]
        ring
      | succ r =>
        simp only [Fin.cons_succ]
        have hcT := hmem' r
        have hcv : c' r ≠ v := fun h => hvT (h ▸ hcT)
        have : univ.filter (fun b => star v S (c' r) b ∨ G (c' r) b) =
            insert v (univ.filter (G (c' r))) := by
          ext b
          rw [mem_filter, mem_insert, mem_filter]
          constructor
          · rintro ⟨-, (⟨h, -⟩ | ⟨rfl, -⟩) | hg⟩
            · exact absurd h hcv
            · exact Or.inl rfl
            · exact Or.inr ⟨mem_univ _, hg⟩
          · rintro (rfl | ⟨-, hg⟩)
            · exact ⟨mem_univ _, Or.inl (Or.inr ⟨rfl, (hTS' _ hcT).1, hcv⟩)⟩
            · exact ⟨mem_univ _, Or.inr hg⟩
        have hvn : v ∉ univ.filter (G (c' r)) := by
          rw [mem_filter]
          exact fun ⟨_, hg⟩ => hvT (hGmem _ _ hg).2.1
        simp only [rdeg, this, card_insert_of_notMem hvn]
        rw [hdeg' r]
        simp only [rdeg]
        push_cast
        ring
    · -- other degrees
      intro x hx
      have hxv : x ≠ v := fun h => hx ⟨0, by simp [h]⟩
      have hx' : x ∉ Set.range c' := fun ⟨r, hr⟩ => hx ⟨r.succ, by simp [hr]⟩
      have hsub : univ.filter (fun b => star v S x b ∨ G x b) ⊆
          insert v (univ.filter (G x)) := by
        intro b
        rw [mem_filter, mem_insert, mem_filter]
        rintro ⟨-, (⟨h, -⟩ | ⟨rfl, -⟩) | hg⟩
        · exact absurd h hxv
        · exact Or.inl rfl
        · exact Or.inr ⟨mem_univ _, hg⟩
      have h1 := card_le_card hsub
      have h2 := card_insert_le v (univ.filter (G x))
      have h3 := hdeg2' x hx'
      simp only [rdeg] at h3 ⊢
      omega

/-! ### The spectrum of a chain graph -/

open Classical in
/-- **Corollary `cor:eq`, spectral part** (and Lemma `lem:chain`(c)): if `W` is the 0/1
adjacency matrix of the graph of a `k`-chain, then there are distinct vertices `c₀, …, c_{k-1}`
(the chain centres) with `λ_t = deg c_t + 1` and `λ_t ≥ k + 1` for `t < k`, every other vertex
has degree at most `k`, and `λ_k ≤ k` (0-indexed: `λ_t = eigenvalues₀ t`). -/
theorem chain_spectrum {W : Matrix V V ℝ} (hW : IsWeight W) {k : ℕ} {S : Finset V}
    {G : V → V → Prop} (hG : IsChain k S G) (hWG : ∀ u v, W u v = if G u v then 1 else 0)
    (hk : k ≤ Fintype.card V) :
    ∃ c : Fin k → V, Function.Injective c ∧
      (∀ t : Fin k, (lap_isHermitian hW).eigenvalues₀ (Fin.castLE hk t) = deg W (c t) + 1) ∧
      (∀ t : Fin k, (k : ℝ) + 1 ≤ (lap_isHermitian hW).eigenvalues₀ (Fin.castLE hk t)) ∧
      (∀ x, x ∉ Set.range c → deg W x ≤ k) ∧
      ∀ h : k < Fintype.card V, (lap_isHermitian hW).eigenvalues₀ ⟨k, h⟩ ≤ k := by
  obtain ⟨u, μ, c, horth, hpos, -, -, hqf, hq, hanti, hlow, -, -, hinj, -, hdeg, hdeg2⟩ :=
    hG.spec
  set hA := lap_isHermitian hW
  set ev := hA.eigenvalues₀
  have hpos' : ∀ r, u r ⬝ᵥ u r ≠ 0 := fun r => (hpos r).ne'
  have hquad : ∀ y, y ⬝ᵥ (lap W *ᵥ y) = qf G y := quad_lap_eq_qf hW.symm hWG
  have hdegW : ∀ x, deg W x = rdeg G x := by
    intro x
    simp only [deg, hWG, rdeg]
    rw [sum_boole]
  have hq' : ∀ y, y ⬝ᵥ (lap W *ᵥ y) ≤
      ∑ r, μ r * beta u r y + (k : ℝ) * (y ⬝ᵥ y - ∑ r, beta u r y) := fun y => by
    rw [hquad]; exact hq y
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hμk : ∀ r, (k : ℝ) ≤ μ r := fun r => by linarith [hlow r]
  -- Ky Fan sums
  have hlowS : ∀ t (htk : t ≤ k) (htn : t ≤ Fintype.card V),
      ∑ r ∈ lowSet k t, μ r ≤ ∑ i : Fin t, ev (Fin.castLE htn i) := by
    intro t htk htn
    have := sum_eig_ge_of_orth hA horth hpos' htk htn
    have e : ∀ r, (u r ⬝ᵥ (lap W *ᵥ u r)) / (u r ⬝ᵥ u r) = μ r := fun r => by
      rw [hquad, hqf r, mul_div_assoc, div_self (hpos' r), mul_one]
    rwa [sum_congr rfl fun r _ => e r] at this
  have hupS : ∀ t (htn : t ≤ Fintype.card V),
      ∑ i : Fin t, ev (Fin.castLE htn i) ≤ ∑ r ∈ lowSet k t, (μ r - k) + k * t :=
    fun t htn => sum_eig_le_of_quad hA (lap_mulVec_one W) horth hpos μ hanti k hk0 hμk hq' t htn
  have hS : ∀ t (htk : t ≤ k) (htn : t ≤ Fintype.card V),
      ∑ i : Fin t, ev (Fin.castLE htn i) = ∑ r ∈ lowSet k t, μ r := by
    intro t htk htn
    have h1 := hlowS t htk htn
    have h2 := hupS t htn
    rw [sum_sub_distrib, sum_const, card_lowSet htk, nsmul_eq_mul] at h2
    linarith
  have hev : ∀ t : Fin k, ev (Fin.castLE hk t) = μ t := by
    intro t
    have ht1 : t.val + 1 ≤ Fintype.card V := t.isLt.trans_le hk
    have h1 := hS (t.val + 1) t.isLt ht1
    have h0 := hS t.val t.isLt.le (t.isLt.le.trans hk)
    rw [sum_castLE_succ, lowSet_succ t.isLt, sum_insert (notMem_lowSet t.isLt)] at h1
    rw [h0] at h1
    have : (⟨t.val, by omega⟩ : Fin (Fintype.card V)) = Fin.castLE hk t := Fin.ext rfl
    rw [this] at h1
    have : (⟨t.val, t.isLt⟩ : Fin k) = t := Fin.ext rfl
    rw [this] at h1
    linarith
  refine ⟨c, hinj, fun t => by rw [hev t, hdeg t, hdegW], fun t => by rw [hev t]; exact hlow t,
    fun x hx => by rw [hdegW]; exact_mod_cast hdeg2 x hx, fun h => ?_⟩
  have h1 := hupS (k + 1) h
  have h0 := hS k le_rfl hk
  rw [sum_castLE_succ, lowSet_of_le (m := k) (t := k + 1) (by omega), h0,
    lowSet_of_le (m := k) (t := k) le_rfl, sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast at h1
  linarith

open Classical in
/-- **Corollary `cor:eq`, spectral part, for threshold graphs**: if `W` is the adjacency matrix
of a threshold graph `Γ` with clique number `k + 1`, then `λ_t = deg c_t + 1 ≥ k + 1` for
`t < k` (distinct vertices `c_t`; all other vertices have degree `≤ k`) and `λ_k ≤ k`. -/
theorem threshold_spectrum [Nonempty V] {W : Matrix V V ℝ} (hW : IsWeight W) (Γ : SimpleGraph V)
    (hT : IsThreshold Γ) {k : ℕ} (hω : Γ.cliqueNum = k + 1)
    (hWΓ : ∀ u v, W u v = if Γ.Adj u v then 1 else 0) (hk : k ≤ Fintype.card V) :
    ∃ c : Fin k → V, Function.Injective c ∧
      (∀ t : Fin k, (lap_isHermitian hW).eigenvalues₀ (Fin.castLE hk t) = deg W (c t) + 1) ∧
      (∀ t : Fin k, (k : ℝ) + 1 ≤ (lap_isHermitian hW).eigenvalues₀ (Fin.castLE hk t)) ∧
      (∀ x, x ∉ Set.range c → deg W x ≤ k) ∧
      ∀ h : k < Fintype.card V, (lap_isHermitian hW).eigenvalues₀ ⟨k, h⟩ ≤ k := by
  obtain ⟨S, hS⟩ := (isChain_iff_threshold Γ k).2 ⟨hT, hω⟩
  exact chain_spectrum hW hS hWΓ hk

open Classical in
/-- **Corollary `cor:eq`** (clean form): for weights in `[0,1]` and `k ≤ n`,
`λ₁ + ⋯ + λ_k = ∑_e w_e + C(k+1, 2)` iff `W` is the adjacency matrix of a threshold graph with
clique number `k + 1`. -/
theorem weighted_brouwer_eq_iff_threshold [Nonempty V] {W : Matrix V V ℝ} (hW : IsWeight W)
    (k : ℕ) (hk : k ≤ Fintype.card V) :
    ∑ i : Fin k, (lap_isHermitian hW).eigenvalues₀ (Fin.castLE hk i) =
        (∑ u, ∑ v, W u v) / 2 + (k : ℝ) * (k + 1) / 2 ↔
      ∃ Γ : SimpleGraph V, IsThreshold Γ ∧ Γ.cliqueNum = k + 1 ∧
        ∀ u v, W u v = if Γ.Adj u v then 1 else 0 := by
  rw [weighted_brouwer_eq_iff hW k hk]
  constructor
  · rintro ⟨S, G, hG, h01, hWG⟩
    let Γ : SimpleGraph V :=
      { Adj := G
        symm := ⟨fun a b h => hG.symm a b h⟩
        loopless := ⟨fun a h => (hG.mem a a h).2.2 rfl⟩ }
    obtain ⟨hT, hω⟩ := (isChain_iff_threshold Γ k).1 ⟨S, hG⟩
    refine ⟨Γ, hT, hω, fun u v => ?_⟩
    by_cases huv : u = v
    · subst huv
      rw [hW.diag]
      have : ¬ Γ.Adj u u := Γ.irrefl
      rw [if_neg this]
    · by_cases hg : G u v
      · have : Γ.Adj u v := hg
        rw [if_pos this]; exact (hWG u v huv).2 hg
      · have : ¬ Γ.Adj u v := hg
        rw [if_neg this]
        rcases h01 u v with h | h
        · exact h
        · exact absurd ((hWG u v huv).1 h) hg
  · rintro ⟨Γ, hT, hω, hWΓ⟩
    obtain ⟨S, hS⟩ := (isChain_iff_threshold Γ k).2 ⟨hT, hω⟩
    refine ⟨S, Γ.Adj, hS, fun u v => ?_, fun u v _ => ?_⟩
    · rw [hWΓ]; split_ifs <;> simp
    · rw [hWΓ]; split_ifs with h <;> simp [h]

end Brouwer.Weighted
