import Mathlib
import ConfWeighing

/-!
# Signed equitable partitions: the quotient theorem, two orbits, symmetric equality

Notes: `work/lean_conf/notes.md`; paper §9 Theorem `thm:quot`,
Corollary `cor:twoorb`, Proposition `prop:symeq`; `work/wang_adapt/notes.md` Lemmas 1.1–1.2 (this is
also the algebra of Wang's Boolean liftings `T f (x) = ε(x) f(φ(x))`, Theorem 2.2).

A signed partition is a map `cell : ι → κ` (onto) with signs `ε : ι → R`, `ε_v² = 1`; its matrix is
`U v i = ε v` if `cell v = i` and `0` otherwise (columns: disjoint `±1` vectors covering `ι`).

* `sgnPart_mul_apply`, `sgnPart_mulVec` : `(U Π) v j = ε_v Π_{cell v, j}`, `(U σ)_v = ε_v σ_{cell v}`.
* `sgnPart_cancel`  : `U A = U B ⇒ A = B`.
* `quot_entry`      : `C U = U Π ⇒ Π_{cell v, j} = ε_v (C U)_{v j}`.
* `quot_int`        : `C` integral, `ε = ±1` ⇒ `Π` integral.
* `quot_sq`         : `C² = d I ⇒ Π² = d I`.
* `sgnPart_gram`    : `Uᵀ U = K = diag(k_i)` (`k_i` = cell sizes).
* `quot_gram`, `quot_K_symm` : `Uᵀ C U = K Π`, and `k_i Π_ij = k_j Π_ji` for symmetric `C`.
* `quot_form`       : `(Uσ)ᵀ C (Uσ) = σᵀ K Π σ`.
* `quot_field`      : the local field of `Uσ` at `v` is the local field `σ_i (Πσ)_i` of `σ` at `cell v`.
* `quot_sum_field`  : `Σ_v F(s_v) = Σ_i k_i F(s̃_i)`; `quot_deficit`: `Σ_i k_i (s̃_i − t)² = 2 n d − 2t σᵀKΠσ`.
* `cell_size_eq`    : Wang's "isometry is automatic": `Π` symmetric, `Π_ij ≠ 0` ⇒ `k_i = k_j`.
* `diag_comm_const` : a diagonal matrix commuting with `C` (nonzero off-diagonal) is scalar
  (used for `S^k = ±I` in Cor. twoorb).
* `two_orbit`, `two_orbit_symm`, `two_orbit_value` : the `2×2` arithmetic of Cor. twoorb.
* `switch_*`        : switching `C_x = D_x C D_x` keeps the hypotheses; its row sums are the fields.
* `symeq_iff`       : the Momihara–Suda bound is attained at `x` iff `C_x` has row sums in `{a, a+2}`.
* `symeq_rowsum`, `symeq_count`, `symeq_parity`, `symeq_quotient_sq`, `no_symeq_four_sq_add_one`:
  Prop. symeq.
-/

open Matrix Finset

namespace Quadratic.Conference

section Partition

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [CommRing R]

/-- The matrix of a signed partition. -/
def sgnPart (cell : ι → κ) (ε : ι → R) : Matrix ι κ R :=
  Matrix.of fun v i => if cell v = i then ε v else 0

variable (cell : ι → κ) (ε : ι → R)

theorem sgnPart_mul_apply {ο : Type*} (P : Matrix κ ο R) (v : ι) (j : ο) :
    (sgnPart cell ε * P) v j = ε v * P (cell v) j := by
  simp [sgnPart, Matrix.mul_apply, ite_mul, sum_ite_eq]

theorem sgnPart_mulVec (σ : κ → R) (v : ι) : (sgnPart cell ε *ᵥ σ) v = ε v * σ (cell v) := by
  simp [sgnPart, mulVec, dotProduct, ite_mul, sum_ite_eq]

variable {cell ε}

theorem sgnPart_cancel {ο : Type*} (hε : ∀ v, ε v * ε v = 1) (hcell : Function.Surjective cell)
    {A B : Matrix κ ο R} (h : sgnPart cell ε * A = sgnPart cell ε * B) : A = B := by
  ext i j
  obtain ⟨v, rfl⟩ := hcell i
  have h1 := congrFun (congrFun h v) j
  rw [sgnPart_mul_apply, sgnPart_mul_apply] at h1
  calc A (cell v) j = (ε v * ε v) * A (cell v) j := by rw [hε v, one_mul]
    _ = ε v * (ε v * A (cell v) j) := by ring
    _ = ε v * (ε v * B (cell v) j) := by rw [h1]
    _ = B (cell v) j := by rw [← mul_assoc, hε v, one_mul]

variable (C : Matrix ι ι R) (P : Matrix κ κ R)

/-- Entry formula: `Π_{cell v, j} = ε_v (C U)_{v j}` for every `v`. -/
theorem quot_entry (hε : ∀ v, ε v * ε v = 1) (hCU : C * sgnPart cell ε = sgnPart cell ε * P)
    (v : ι) (j : κ) : P (cell v) j = ε v * (C * sgnPart cell ε) v j := by
  rw [hCU, sgnPart_mul_apply, ← mul_assoc, hε v, one_mul]

/-- `Π² = d I`. -/
theorem quot_sq (hε : ∀ v, ε v * ε v = 1) (hcell : Function.Surjective cell) (d : R)
    (hC : C * C = d • 1) (hCU : C * sgnPart cell ε = sgnPart cell ε * P) : P * P = d • 1 := by
  apply sgnPart_cancel hε hcell
  calc sgnPart cell ε * (P * P) = (sgnPart cell ε * P) * P := (Matrix.mul_assoc _ _ _).symm
    _ = (C * sgnPart cell ε) * P := by rw [hCU]
    _ = C * (sgnPart cell ε * P) := Matrix.mul_assoc _ _ _
    _ = C * (C * sgnPart cell ε) := by rw [hCU]
    _ = (C * C) * sgnPart cell ε := (Matrix.mul_assoc _ _ _).symm
    _ = sgnPart cell ε * (d • (1 : Matrix κ κ R)) := by
        rw [hC, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]

/-- Cell sizes. -/
def cellSize (cell : ι → κ) (i : κ) : ℕ := (univ.filter fun v => cell v = i).card

/-- `Uᵀ U = diag(k)`. -/
theorem sgnPart_gram (hε : ∀ v, ε v * ε v = 1) :
    (sgnPart cell ε)ᵀ * sgnPart cell ε = diagonal fun i => (cellSize cell i : R) := by
  ext i j
  rw [Matrix.mul_apply, diagonal_apply]
  have e : ∀ v, (sgnPart cell ε)ᵀ i v * sgnPart cell ε v j =
      if cell v = i then (if i = j then 1 else 0) else 0 := fun v => by
    simp only [transpose_apply, sgnPart, of_apply]
    by_cases h1 : cell v = i
    · subst h1
      by_cases h2 : cell v = j
      · subst h2; simp [hε v]
      · simp [h2]
    · simp [h1]
  simp only [e]
  rw [← sum_filter]
  simp only [sum_const, cellSize, nsmul_eq_mul]
  split_ifs <;> simp

/-- `Uᵀ C U = K Π`. -/
theorem quot_gram (hε : ∀ v, ε v * ε v = 1) (hCU : C * sgnPart cell ε = sgnPart cell ε * P) :
    (sgnPart cell ε)ᵀ * C * sgnPart cell ε = diagonal (fun i => (cellSize cell i : R)) * P := by
  rw [Matrix.mul_assoc, hCU, ← Matrix.mul_assoc, sgnPart_gram hε]

/-- `K Π` is symmetric: `k_i Π_ij = k_j Π_ji`. -/
theorem quot_K_symm (hε : ∀ v, ε v * ε v = 1) (hS : Cᵀ = C)
    (hCU : C * sgnPart cell ε = sgnPart cell ε * P) (i j : κ) :
    (cellSize cell i : R) * P i j = (cellSize cell j : R) * P j i := by
  have h := quot_gram C P hε hCU
  have hT : ((sgnPart cell ε)ᵀ * C * sgnPart cell ε)ᵀ = (sgnPart cell ε)ᵀ * C * sgnPart cell ε := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hS, Matrix.mul_assoc]
  rw [h] at hT
  have := congrFun (congrFun hT j) i
  simp only [transpose_apply, diagonal_mul] at this
  exact this

/-- Quadratic forms on cell-constant vectors: `(Uσ)ᵀ C (Uσ) = σᵀ K Π σ`. -/
theorem quot_form (hε : ∀ v, ε v * ε v = 1) (hCU : C * sgnPart cell ε = sgnPart cell ε * P)
    (σ : κ → R) :
    (sgnPart cell ε *ᵥ σ) ⬝ᵥ (C *ᵥ (sgnPart cell ε *ᵥ σ)) =
      σ ⬝ᵥ ((diagonal (fun i => (cellSize cell i : R)) * P) *ᵥ σ) := by
  have key : ∀ y, (sgnPart cell ε *ᵥ σ) ⬝ᵥ y = σ ⬝ᵥ ((sgnPart cell ε)ᵀ *ᵥ y) := fun y => by
    rw [dotProduct_mulVec, vecMul_transpose]
  rw [key, mulVec_mulVec, mulVec_mulVec, quot_gram C P hε hCU]

/-- The local field of `Uσ` at `v` equals the local field `σ_i (Πσ)_i` at `i = cell v`. -/
theorem quot_field (hε : ∀ v, ε v * ε v = 1) (hCU : C * sgnPart cell ε = sgnPart cell ε * P)
    (σ : κ → R) (v : ι) :
    field C (sgnPart cell ε *ᵥ σ) v = field P σ (cell v) := by
  unfold field
  rw [mulVec_mulVec, hCU, ← mulVec_mulVec, sgnPart_mulVec, sgnPart_mulVec]
  calc ε v * σ (cell v) * (ε v * (P *ᵥ σ) (cell v))
      = (ε v * ε v) * (σ (cell v) * (P *ᵥ σ) (cell v)) := by ring
    _ = _ := by rw [hε v, one_mul]

/-- Fibre sums: `Σ_v g(cell v) = Σ_i k_i g(i)`. -/
theorem sum_comp_cell (g : κ → R) : ∑ v, g (cell v) = ∑ i, (cellSize cell i : R) * g i := by
  rw [← sum_fiberwise' univ cell g]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_const, nsmul_eq_mul, cellSize]

theorem quot_sum_field (hε : ∀ v, ε v * ε v = 1) (hCU : C * sgnPart cell ε = sgnPart cell ε * P)
    (σ : κ → R) (F : R → R) :
    ∑ v, F (field C (sgnPart cell ε *ᵥ σ) v) = ∑ i, (cellSize cell i : R) * F (field P σ i) := by
  simp only [quot_field C P hε hCU σ]
  exact sum_comp_cell (fun i => F (field P σ i))

/-- Third bullet of Thm. quot: `Σ_i k_i (s̃_i − t)² = 2 n d − 2 t σᵀ K Π σ` (`t² = d`). -/
theorem quot_deficit (hε : ∀ v, ε v * ε v = 1) (hS : Cᵀ = C) (d : R) (hC : C * C = d • 1)
    (hCU : C * sgnPart cell ε = sgnPart cell ε * P) (σ : κ → R) (hσ : ∀ i, σ i * σ i = 1)
    (t : R) (ht : t ^ 2 = d) :
    ∑ i, (cellSize cell i : R) * (field P σ i - t) ^ 2 =
      2 * Fintype.card ι * d - 2 * t * (σ ⬝ᵥ ((diagonal (fun i => (cellSize cell i : R)) * P) *ᵥ σ)) := by
  have hx : ∀ v, (sgnPart cell ε *ᵥ σ) v * (sgnPart cell ε *ᵥ σ) v = 1 := fun v => by
    rw [sgnPart_mulVec]
    calc ε v * σ (cell v) * (ε v * σ (cell v)) = (ε v * ε v) * (σ (cell v) * σ (cell v)) := by ring
      _ = 1 := by rw [hε v, hσ (cell v), one_mul]
  have h1 : ∑ v, (field C (sgnPart cell ε *ᵥ σ) v - t) ^ 2 =
      ∑ i, (cellSize cell i : R) * (field P σ i - t) ^ 2 :=
    quot_sum_field C P hε hCU σ (fun s => (s - t) ^ 2)
  rw [← h1, deficit_identity C hS d hC _ hx t ht, quot_form C P hε hCU]

end Partition

section Domain

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [IsDomain R]

/-- Wang's "isometry is automatic" (Thm 2.2 proof; wang_adapt Lemma 1.2): if `Π` is symmetric and
`k_i Π_ij = k_j Π_ji`, adjacent cells (`Π_ij ≠ 0`) have equal size. -/
theorem cell_size_eq (P : Matrix κ κ R) (hP : Pᵀ = P) (k : κ → R)
    (hK : ∀ i j, k i * P i j = k j * P j i) (i j : κ) (hij : P i j ≠ 0) : k i = k j := by
  have h := hK i j
  have hji : P j i = P i j := by rw [← transpose_apply P i j, hP]
  rw [hji] at h
  have : (k i - k j) * P i j = 0 := by rw [sub_mul, h, sub_self]
  rcases mul_eq_zero.mp this with h1 | h1
  · exact sub_eq_zero.mp h1
  · exact absurd h1 hij

/-- A diagonal matrix commuting with `C` is constant across every nonzero entry of `C`. -/
theorem diag_comm_const (C : Matrix ι ι R) (δ : ι → R) (h : diagonal δ * C = C * diagonal δ)
    (v w : ι) (hvw : C v w ≠ 0) : δ v = δ w := by
  have h1 := congrFun (congrFun h v) w
  rw [diagonal_mul, mul_diagonal] at h1
  have : (δ v - δ w) * C v w = 0 := by rw [sub_mul, h1, mul_comm, sub_self]
  rcases mul_eq_zero.mp this with h2 | h2
  · exact sub_eq_zero.mp h2
  · exact absurd h2 hvw

end Domain

section Integral

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Integrality of the quotient: for integral `C` and signs `ε₀ = ±1`, every entry of `Π` is an
integer (in any ring `R`). -/
theorem quot_int {R : Type*} [CommRing R] (cell : ι → κ) (hcell : Function.Surjective cell)
    (ε₀ : ι → ℤ) (hε₀ : ∀ v, ε₀ v * ε₀ v = 1) (C₀ : Matrix ι ι ℤ) (P : Matrix κ κ R)
    (hCU : C₀.map (Int.cast : ℤ → R) * sgnPart cell (fun v => (ε₀ v : R)) =
      sgnPart cell (fun v => (ε₀ v : R)) * P) (i j : κ) : ∃ z : ℤ, P i j = z := by
  obtain ⟨v, rfl⟩ := hcell i
  have hε : ∀ v, (ε₀ v : R) * (ε₀ v : R) = 1 := fun v => by
    rw [← Int.cast_mul, hε₀ v, Int.cast_one]
  refine ⟨ε₀ v * (C₀ * sgnPart cell ε₀) v j, ?_⟩
  rw [quot_entry _ P hε hCU v j]
  simp only [Matrix.mul_apply, Matrix.map_apply, sgnPart, of_apply, Int.cast_mul, Int.cast_sum,
    Int.cast_ite, Int.cast_zero]

end Integral

section TwoOrbit

/-- **Two orbits** (Cor. twoorb, arithmetic part): an integer `2×2` matrix `Π = [[α, β], [β', δ]]`
with `Π² = d I`, `k α` even, `k` odd and `d` odd has `β ≠ 0`, `δ = −α` and `α² + β β' = d`. -/
theorem two_orbit (α β β' δ d k : ℤ)
    (hP : !![α, β; β', δ] * !![α, β; β', δ] = d • (1 : Matrix (Fin 2) (Fin 2) ℤ))
    (hk : Odd k) (hka : Even (k * α)) (hd : Odd d) :
    β ≠ 0 ∧ δ = -α ∧ α ^ 2 + β * β' = d := by
  have h00 := congrFun (congrFun hP 0) 0
  have h01 := congrFun (congrFun hP 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  have hα : Even α := by
    rcases Int.even_mul.mp hka with h | h
    · exact absurd h (Int.not_even_iff_odd.mpr hk)
    · exact h
  have hβ : β ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hα
    have : Even d := ⟨2 * c * c, by linear_combination -h00 + (α + c + c) * hc⟩
    exact (Int.not_even_iff_odd.mpr hd) this
  refine ⟨hβ, ?_, by linear_combination h00⟩
  have : β * (α + δ) = 0 := by linear_combination h01
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hβ
  · linarith

/-- Symmetric version: if moreover `KΠ` is symmetric with equal cells (`k β = k β'`), then
`α² + β² = d`. -/
theorem two_orbit_symm (α β β' δ d k : ℤ)
    (hP : !![α, β; β', δ] * !![α, β; β', δ] = d • (1 : Matrix (Fin 2) (Fin 2) ℤ))
    (hk : Odd k) (hka : Even (k * α)) (hd : Odd d) (hK : k * β = k * β') :
    β' = β ∧ β ≠ 0 ∧ δ = -α ∧ α ^ 2 + β ^ 2 = d := by
  obtain ⟨h1, h2, h3⟩ := two_orbit α β β' δ d k hP hk hka hd
  have hk0 : k ≠ 0 := by rintro rfl; exact (Int.not_even_iff_odd.mpr hk) ⟨0, by norm_num⟩
  have hb : β' = β := (mul_left_cancel₀ hk0 hK).symm
  subst hb
  exact ⟨rfl, h1, h2, by linear_combination h3⟩

/-- The value at `σ = (1, ε)`: `σᵀ (kΠ) σ = 2 ε k β`; hence `max_σ ½σᵀKΠσ ≥ k|β| = (n/2)|β|`. -/
theorem two_orbit_value (α β k ε : ℤ) (hε : ε * ε = 1) :
    ![1, ε] ⬝ᵥ ((k • !![α, β; β, -α]) *ᵥ ![1, ε]) = 2 * ε * k * β := by
  simp [dotProduct, mulVec, Fin.sum_univ_two]
  linear_combination (k * (-α)) * hε

theorem two_orbit_value_abs (α β k : ℤ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ![1, ε] ⬝ᵥ ((k • !![α, β; β, -α]) *ᵥ ![1, ε]) = 2 * k * |β| := by
  rcases le_or_gt 0 β with h | h
  · exact ⟨1, Or.inl rfl, by rw [two_orbit_value α β k 1 (by norm_num), abs_of_nonneg h]; ring⟩
  · exact ⟨-1, Or.inr rfl, by rw [two_orbit_value α β k (-1) (by norm_num), abs_of_neg h]; ring⟩

end TwoOrbit

section Symeq

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Switching `C_x = D_x C D_x`. -/
def switch (C : Matrix ι ι ℤ) (x : ι → ℤ) : Matrix ι ι ℤ := diagonal x * C * diagonal x

theorem switch_apply (C : Matrix ι ι ℤ) (x : ι → ℤ) (v w : ι) :
    switch C x v w = x v * C v w * x w := by
  simp [switch, diagonal_mul, mul_diagonal]

/-- The row sums of the switched matrix are the local fields `s_v = x_v (C x)_v`. -/
theorem switch_rowsum (C : Matrix ι ι ℤ) (x : ι → ℤ) (v : ι) :
    (switch C x *ᵥ 1) v = field C x v := by
  simp only [mulVec, dotProduct, switch_apply, Pi.one_apply, mul_one, field, mul_sum]
  refine sum_congr rfl fun w _ => by ring

theorem switch_symm (C : Matrix ι ι ℤ) (hS : Cᵀ = C) (x : ι → ℤ) : (switch C x)ᵀ = switch C x := by
  ext v w; simp only [transpose_apply, switch_apply, symm_apply hS w v]; ring

theorem switch_sq (C : Matrix ι ι ℤ) (d : ℤ) (hC : C * C = d • 1) (x : ι → ℤ)
    (hx : ∀ v, x v * x v = 1) : switch C x * switch C x = d • 1 := by
  have hD : diagonal x * diagonal x = 1 := by
    rw [diagonal_mul_diagonal]; simp only [hx]; exact diagonal_one
  have hD' : ∀ Y : Matrix ι ι ℤ, diagonal x * (diagonal x * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, hD, Matrix.one_mul]
  unfold switch
  simp only [Matrix.mul_assoc, hD']
  rw [← Matrix.mul_assoc C C, hC, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hD]

/-- Prop. symeq, first sentence: the Momihara–Suda bound is attained at `x`,
`2(a+1)·xᵀCx = n(d + (a+1)² − 1)`, iff the switching `C_x` has all row sums in `{a, a+2}`. -/
theorem symeq_iff (C : Matrix ι ι ℤ) (hT : IsTernary C) (hS : Cᵀ = C) (d : ℤ)
    (hC : C * C = d • 1) (a : ℤ) (hr : Odd (d - (a + 1))) (x : ι → ℤ)
    (hx : ∀ v, x v = 1 ∨ x v = -1) :
    2 * (a + 1) * (x ⬝ᵥ (C *ᵥ x)) = Fintype.card ι * (d + (a + 1) ^ 2 - 1) ↔
      ∀ v, (switch C x *ᵥ 1) v = a ∨ (switch C x *ᵥ 1) v = a + 2 := by
  rw [form_bound_eq_iff C hT hS d hC x hx (a + 1) hr]
  simp only [switch_rowsum, add_sub_cancel_right]
  constructor <;> intro h v <;> rcases h v with h' | h'
  · exact Or.inl h'
  · exact Or.inr (by rw [h']; ring)
  · exact Or.inl h'
  · exact Or.inr (by rw [h']; ring)

variable (C : Matrix ι ι ℤ) (d a : ℤ)

/-- The cell `V₊ = {v : s_v = a + 2}` of row sums. -/
def Vplus (C : Matrix ι ι ℤ) (a : ℤ) : Finset ι := univ.filter fun v => (C *ᵥ 1) v = a + 2

/-- Prop. symeq, equitability: if every row sum `s_v` lies in `{a, a+2}` then for every `v`,
`2 Σ_{w ∈ V₊} C_vw = d − a s_v`.  So the partition `(V₋, V₊)` is equitable, with row sums into
`V₊` equal to `(d − a²)/2` on `V₋` and `(d − a(a+2))/2 = −b` on `V₊`. -/
theorem symeq_rowsum (hC : C * C = d • 1) (hs : ∀ v, (C *ᵥ 1) v = a ∨ (C *ᵥ 1) v = a + 2)
    (v : ι) : 2 * ∑ w ∈ Vplus C a, C v w = d - a * (C *ᵥ 1) v := by
  have hmv : ∀ y : ι → ℤ, (C *ᵥ y) v = ∑ w, C v w * y w := fun y => rfl
  have hse : ∀ w, (C *ᵥ 1) w = a + 2 * (if (C *ᵥ 1) w = a + 2 then 1 else 0) := fun w => by
    rcases hs w with h | h
    · rw [if_neg (by omega), h]; ring
    · rw [if_pos h, h]; ring
  have hCs : (C *ᵥ (C *ᵥ 1)) v = d := by
    rw [mulVec_mulVec, hC, smul_mulVec, one_mulVec]; simp
  have h1 : ∑ w, C v w = (C *ᵥ 1) v := by rw [hmv]; simp
  have h2 : ∑ w, C v w * (if (C *ᵥ 1) w = a + 2 then 1 else 0) = ∑ w ∈ Vplus C a, C v w := by
    rw [Vplus, sum_filter]; refine sum_congr rfl fun w _ => ?_; split_ifs <;> simp
  have hexp : (C *ᵥ (C *ᵥ 1)) v = a * (C *ᵥ 1) v + 2 * ∑ w ∈ Vplus C a, C v w := by
    rw [hmv (C *ᵥ 1), ← h1, ← h2, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    conv_lhs => rw [hse w]
    ring
  linarith

/-- Prop. symeq, cell size: `4 (a+1) |V₊| = n (d − a²)`. -/
theorem symeq_count (hS : Cᵀ = C) (hC : C * C = d • 1)
    (hs : ∀ v, (C *ᵥ 1) v = a ∨ (C *ᵥ 1) v = a + 2) :
    4 * (a + 1) * ((Vplus C a).card : ℤ) = Fintype.card ι * (d - a ^ 2) := by
  have hrow := symeq_rowsum C d a hC hs
  -- sum the row identity over all `v`
  have hsum : ∑ v, 2 * ∑ w ∈ Vplus C a, C v w = ∑ v, (d - a * (C *ᵥ 1) v) :=
    sum_congr rfl fun v _ => hrow v
  -- left side: column sums over `V₊` are row sums by symmetry
  have hL : ∑ v, ∑ w ∈ Vplus C a, C v w = (a + 2) * (Vplus C a).card := by
    have hc : ∑ v, ∑ w ∈ Vplus C a, C v w = ∑ w ∈ Vplus C a, ∑ v, C v w := Finset.sum_comm
    rw [hc]
    have : ∀ w ∈ Vplus C a, ∑ v, C v w = a + 2 := fun w hw => by
      have hw' := (mem_filter.mp hw).2
      rw [← hw']
      simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
      exact sum_congr rfl fun v _ => symm_apply hS v w
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_comm]
  -- total row sum `Σ s_v = n a + 2 |V₊|`
  have hT : ∑ v, (C *ᵥ 1) v = Fintype.card ι * a + 2 * (Vplus C a).card := by
    have e : ∀ v, (C *ᵥ 1) v = a + 2 * (if (C *ᵥ 1) v = a + 2 then 1 else 0) := fun v => by
      rcases hs v with h | h
      · rw [if_neg (by omega), h]; ring
      · rw [if_pos h, h]; ring
    rw [sum_congr rfl fun v _ => e v, sum_add_distrib, ← mul_sum, sum_boole, sum_const, card_univ,
      nsmul_eq_mul, Vplus]
  rw [← mul_sum, hL, sum_sub_distrib, ← mul_sum, hT, sum_const, card_univ, nsmul_eq_mul] at hsum
  linear_combination hsum

/-- Prop. symeq, parity: if some row sum equals `a` (so `V₋ ≠ ∅`) and `C` is a zero-diagonal `±1`
matrix, then `d − a² ≡ 2 |V₊| (mod 4)`, i.e. `|V₊| ≡ (d − a²)/2 (mod 2)`. -/
theorem symeq_parity (hC : C * C = d • 1) (hoff : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1)
    (hs : ∀ v, (C *ᵥ 1) v = a ∨ (C *ᵥ 1) v = a + 2) (v₀ : ι) (hv₀ : (C *ᵥ 1) v₀ = a) :
    (4 : ℤ) ∣ (d - a ^ 2) - 2 * (Vplus C a).card := by
  have h := symeq_rowsum C d a hC hs v₀
  rw [hv₀] at h
  have e : (d - a ^ 2) - 2 * ((Vplus C a).card : ℤ) = 2 * ∑ w ∈ Vplus C a, (C v₀ w - 1) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sub, h]; ring
  rw [e]
  have : (4 : ℤ) = 2 * 2 := by norm_num
  rw [this]
  refine mul_dvd_mul_left 2 (dvd_sum fun w hw => ?_)
  have hw' := (mem_filter.mp hw).2
  have hne : v₀ ≠ w := by rintro rfl; rw [hv₀] at hw'; omega
  rcases hoff v₀ w hne with h1 | h1 <;> rw [h1] <;> norm_num

/-- The quotient of Prop. symeq, doubled: `2Π = [[2b, d − a²], [(a+2)² − d, −2b]]` with
`2b = a(a+2) − d` satisfies `(2Π)² = 4 d I`, i.e. `Π² = d I`. -/
theorem symeq_quotient_sq :
    !![a * (a + 2) - d, d - a ^ 2; (a + 2) ^ 2 - d, -(a * (a + 2) - d)] *
      !![a * (a + 2) - d, d - a ^ 2; (a + 2) ^ 2 - d, -(a * (a + 2) - d)] =
      (4 * d) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **No symmetric equality at `d = 4k² + 1`** (Prop. symeq, "In particular"): no symmetric
zero-diagonal `±1` matrix of order `n = 4k² + 2` with `C² = (4k²+1) I`, `k ≥ 1`, has all row sums in
`{2k − 1, 2k + 1}`. Applied to the switchings `C_x` (`switch_*`), no `x` attains the bound. -/
theorem no_symeq_four_sq_add_one (hS : Cᵀ = C) (hdiag : ∀ i, C i i = 0)
    (hoff : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) (k : ℤ) (hk : 1 ≤ k)
    (hC : C * C = (4 * k ^ 2 + 1) • 1) (hn : (Fintype.card ι : ℤ) = 4 * k ^ 2 + 2) :
    ¬ ∀ v, (C *ᵥ 1) v = 2 * k - 1 ∨ (C *ᵥ 1) v = 2 * k - 1 + 2 := by
  intro hs
  -- some row sum equals `2k − 1`
  have hex : ∃ v₀, (C *ᵥ 1) v₀ = 2 * k - 1 := by
    by_contra hno
    push_neg at hno
    have hall : ∀ v, (C *ᵥ 1) v = 2 * k + 1 := fun v => by
      rcases hs v with h | h
      · exact absurd h (hno v)
      · rw [h]; ring
    have h1 : ∀ v : ι, (1 : ι → ℤ) v * (1 : ι → ℤ) v = 1 := fun v => by simp
    have hsq := sum_field_sq C hS _ hC 1 h1
    have hf : ∀ v, field C 1 v = 2 * k + 1 := fun v => by
      simp only [field, Pi.one_apply, one_mul]; exact hall v
    simp only [hf, sum_const, card_univ, nsmul_eq_mul] at hsq
    rw [hn] at hsq
    have h4 : (4 * k ^ 2 + 2) * (4 * k) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp h4 with h | h <;> nlinarith [sq_nonneg k]
  obtain ⟨v₀, hv₀⟩ := hex
  have hcount := symeq_count C (4 * k ^ 2 + 1) (2 * k - 1) hS hC hs
  have hpar := symeq_parity C (4 * k ^ 2 + 1) (2 * k - 1) hC hoff hs v₀ hv₀
  rw [hn] at hcount
  have hk0 : (0 : ℤ) < k := by linarith
  -- `8k |V₊| = 4k n` gives `|V₊| = 2k² + 1`
  have hV : ((Vplus C (2 * k - 1)).card : ℤ) = 2 * k ^ 2 + 1 := by
    have : 8 * k * (((Vplus C (2 * k - 1)).card : ℤ) - (2 * k ^ 2 + 1)) = 0 := by
      linear_combination hcount
    rcases mul_eq_zero.mp this with h | h
    · omega
    · linarith
  rw [hV] at hpar
  have e : (4 * k ^ 2 + 1 - (2 * k - 1) ^ 2) - 2 * (2 * k ^ 2 + 1) = 4 * (k - k ^ 2) - 2 := by ring
  rw [e] at hpar
  generalize k ^ 2 = K at hpar
  omega

end Symeq

end Quadratic.Conference
