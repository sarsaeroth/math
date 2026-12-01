import Mathlib

/-!
# Quadratic sign discrepancy, PDF section 1: exact finite claims

* `cube_bound`: multilinearity (zero diagonal) extends `|Q_A| ≤ M` from `{±1}^n` to `[-1,1]^n`.
* `bilinear_bound`: for symmetric zero-diagonal `A`, `|xᵀ A y| ≤ 4M` for `x, y ∈ [-1,1]^n`
  (so `‖A‖_{∞→1} ≤ 4 M(A)`), via polarization `xᵀAy = aᵀAa - bᵀAb`.
* `eig_cube`: an eigenpair `A v = λ v` (`v ≠ 0`, zero diagonal, entries in `[-1,1]`, `n = d + 1`)
  satisfies `|λ|^3 ≤ 2 d M` (the PDF's `‖A‖_op^3 ≤ 2 d M(A)`).
* `gauss_diag`, `gauss_diff`: `G± = ½ (I ± A/√d)^2` has unit diagonal and `G₊ - G₋ = (2/√d) A`.
* `arcsin_sub_ge`: `b - a ≤ arcsin b - arcsin a` for `-1 ≤ a ≤ b ≤ 1` (the "derivative ≥ 1" step).
* `rounding_cross`: the algebraic cancellation in the Rademacher threshold rounding.
-/

open Matrix Finset

namespace QuadSec1

variable {n : ℕ}

/-- `Q_A(x) = ½ xᵀ A x`. -/
noncomputable def Q (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ (A *ᵥ x) / 2

lemma update_eq (y : Fin n → ℝ) (k : Fin n) (t : ℝ) :
    Function.update y k t = Function.update y k 0 + t • Pi.single k 1 := by
  funext i
  by_cases h : i = k
  · subst h; simp
  · simp [Function.update_of_ne h, Pi.single_apply, h]

/-- `Q` is affine in each coordinate when the diagonal vanishes. -/
lemma Q_update (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i, A i i = 0) (y : Fin n → ℝ) (k : Fin n)
    (t : ℝ) :
    Q A (Function.update y k t) = Q A (Function.update y k 0) +
      t * ((Pi.single k (1:ℝ)) ⬝ᵥ (A *ᵥ Function.update y k 0) +
        Function.update y k 0 ⬝ᵥ (A *ᵥ Pi.single k 1)) / 2 := by
  rw [update_eq y k t]
  set y0 := Function.update y k 0
  have hkk : (Pi.single k (1:ℝ)) ⬝ᵥ (A *ᵥ Pi.single k 1) = 0 := by
    rw [single_dotProduct, mulVec_single]; simp [hA k]
  simp only [Q, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hkk]
  ring

lemma Q_convex (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i, A i i = 0) (y : Fin n → ℝ) (k : Fin n) :
    Q A y = (1 + y k) / 2 * Q A (Function.update y k 1) +
      (1 - y k) / 2 * Q A (Function.update y k (-1)) := by
  have h := Q_update A hA y k (y k)
  rw [Function.update_eq_self] at h
  rw [h, Q_update A hA y k 1, Q_update A hA y k (-1)]
  ring

/-- Multilinear extension: `|Q| ≤ M` on the vertices implies `|Q| ≤ M` on the whole cube. -/
theorem cube_bound (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i, A i i = 0) (M : ℝ)
    (hM : ∀ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) → |Q A x| ≤ M)
    (y : Fin n → ℝ) (hy : ∀ i, |y i| ≤ 1) : |Q A y| ≤ M := by
  suffices H : ∀ s : Finset (Fin n), ∀ y : Fin n → ℝ, (∀ i, |y i| ≤ 1) →
      (∀ i, i ∉ s → y i = 1 ∨ y i = -1) → |Q A y| ≤ M from
    H univ y hy (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => intro y _ hv; exact hM y (fun i => hv i (by simp))
  | insert k s hks ih =>
    intro y hy hv
    have hyk := abs_le.mp (hy k)
    have hp : |Q A (Function.update y k 1)| ≤ M := by
      apply ih
      · intro i; by_cases h : i = k
        · subst h; simp
        · simp [Function.update_of_ne h, hy i]
      · intro i hi; by_cases h : i = k
        · subst h; simp
        · rw [Function.update_of_ne h]; exact hv i (by simp [h, hi])
    have hm : |Q A (Function.update y k (-1))| ≤ M := by
      apply ih
      · intro i; by_cases h : i = k
        · subst h; simp
        · simp [Function.update_of_ne h, hy i]
      · intro i hi; by_cases h : i = k
        · subst h; simp
        · rw [Function.update_of_ne h]; exact hv i (by simp [h, hi])
    rw [Q_convex A hA y k]
    have h1 : 0 ≤ (1 + y k) / 2 := by linarith
    have h2 : 0 ≤ (1 - y k) / 2 := by linarith
    calc |(1 + y k) / 2 * Q A (Function.update y k 1) + (1 - y k) / 2 * Q A (Function.update y k (-1))|
        ≤ (1 + y k) / 2 * |Q A (Function.update y k 1)| +
            (1 - y k) / 2 * |Q A (Function.update y k (-1))| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
      _ ≤ (1 + y k) / 2 * M + (1 - y k) / 2 * M := by gcongr
      _ = M := by ring

/-- Polarization: `xᵀ A y = aᵀ A a - bᵀ A b` with `a = (x+y)/2`, `b = (x-y)/2`, for symmetric `A`. -/
lemma polarization (A : Matrix (Fin n) (Fin n) ℝ) (hS : Aᵀ = A) (x y : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = ((1/2:ℝ) • (x + y)) ⬝ᵥ (A *ᵥ ((1/2:ℝ) • (x + y))) -
      ((1/2:ℝ) • (x - y)) ⬝ᵥ (A *ᵥ ((1/2:ℝ) • (x - y))) := by
  have hsym : y ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hS, dotProduct_comm]
  simp only [mulVec_smul, mulVec_add, mulVec_sub, smul_dotProduct, dotProduct_smul, add_dotProduct,
    dotProduct_add, sub_dotProduct, dotProduct_sub, smul_eq_mul, hsym]
  ring

/-- `‖A‖_{∞→1} ≤ 4 M(A)`: the bilinear form is bounded by `4M` on the cube. -/
theorem bilinear_bound (A : Matrix (Fin n) (Fin n) ℝ) (hS : Aᵀ = A) (hA : ∀ i, A i i = 0) (M : ℝ)
    (hM : ∀ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) → |Q A x| ≤ M)
    (x y : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :
    |x ⬝ᵥ (A *ᵥ y)| ≤ 4 * M := by
  have ha : ∀ i, |((1/2:ℝ) • (x + y)) i| ≤ 1 := by
    intro i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have := abs_le.mp (hx i); have := abs_le.mp (hy i); rw [abs_le]; constructor <;> linarith
  have hb : ∀ i, |((1/2:ℝ) • (x - y)) i| ≤ 1 := by
    intro i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have := abs_le.mp (hx i); have := abs_le.mp (hy i); rw [abs_le]; constructor <;> linarith
  have h1 := cube_bound A hA M hM _ ha
  have h2 := cube_bound A hA M hM _ hb
  rw [polarization A hS x y]
  unfold Q at h1 h2
  rw [abs_div, abs_two] at h1 h2
  have e1 := (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp h1
  have e2 := (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp h2
  calc _ ≤ _ := abs_sub _ _
    _ ≤ M * 2 + M * 2 := add_le_add e1 e2
    _ = 4 * M := by ring

/-- The PDF's eigenvalue bound `|λ|^3 ≤ 2 d M` (here `n = d + 1`, entries in `[-1,1]`). -/
theorem eig_cube (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i, A i i = 0)
    (hent : ∀ i j, |A i j| ≤ 1) (M : ℝ)
    (hM : ∀ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) → |Q A x| ≤ M)
    (v : Fin n → ℝ) (lam : ℝ) (hv : v ≠ 0) (heig : A *ᵥ v = lam • v) :
    |lam| ^ 3 ≤ 2 * ((n:ℝ) - 1) * M := by
  -- k: a coordinate of maximal modulus
  have hne : (univ : Finset (Fin n)).Nonempty := by
    by_contra h
    apply hv; funext i; exact absurd ⟨i, mem_univ i⟩ h
  obtain ⟨k, -, hk⟩ := exists_max_image univ (fun i => |v i|) hne
  set m := |v k|
  have hm : 0 < m := by
    by_contra h
    apply hv; funext i
    have := hk i (mem_univ i); have : |v i| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    simpa using this
  set S := v ⬝ᵥ v
  have hS : 0 < S := by
    have : S = ∑ i, v i ^ 2 := by simp [S, dotProduct, sq]
    rw [this]
    have : v k ^ 2 > 0 := by rw [← sq_abs]; exact pow_pos hm 2
    calc (0:ℝ) < v k ^ 2 := this
      _ ≤ ∑ i, v i ^ 2 := single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _) (mem_univ k)
  -- (1) cube bound at y = v / m :  |λ| S ≤ 2 M m^2
  have h1 : |lam| * S ≤ 2 * M * m ^ 2 := by
    have hy : ∀ i, |(m⁻¹ • v) i| ≤ 1 := by
      intro i; simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hm]
      rw [inv_mul_le_iff₀ hm]; simpa using hk i (mem_univ i)
    have hb := cube_bound A hA M hM _ hy
    have hQ : Q A (m⁻¹ • v) = lam * S / (2 * m ^ 2) := by
      simp only [Q, mulVec_smul, heig, smul_dotProduct, dotProduct_smul, smul_eq_mul, S]
      field_simp
    rw [hQ, abs_div, abs_mul, abs_of_pos hS, abs_of_pos (by positivity : (0:ℝ) < 2 * m ^ 2),
      div_le_iff₀ (by positivity)] at hb
    linarith
  -- (2) eigen-equation at k + Cauchy–Schwarz: λ^2 m^2 ≤ (n-1) S
  have h2 : lam ^ 2 * m ^ 2 ≤ ((n:ℝ) - 1) * S := by
    have hk' : lam * v k = ∑ j ∈ univ.erase k, A k j * v j := by
      have := congrFun heig k
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      rw [← this, ← Finset.add_sum_erase _ _ (mem_univ k), hA k]; ring
    have hle : |lam * v k| ≤ ∑ j ∈ univ.erase k, |v j| := by
      rw [hk']
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hent k j)
    have hcs := sq_sum_le_card_mul_sum_sq (s := univ.erase k) (f := fun j => |v j|)
    have hcard : ((univ.erase k).card : ℝ) = (n:ℝ) - 1 := by
      rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]
      have : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; exact absurd k.isLt (by simp)
        · exact h
      push_cast [this]; ring
    have hsub : ∑ j ∈ univ.erase k, |v j| ^ 2 ≤ S := by
      have : S = ∑ j, |v j| ^ 2 := by simp [S, dotProduct, sq_abs, sq]
      rw [this]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hsq : (lam * v k) ^ 2 ≤ (∑ j ∈ univ.erase k, |v j|) ^ 2 := by
      rw [← sq_abs (lam * v k)]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    have hn1 : (0:ℝ) ≤ (n:ℝ) - 1 := by rw [← hcard]; exact Nat.cast_nonneg _
    calc lam ^ 2 * m ^ 2 = (lam * v k) ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ (∑ j ∈ univ.erase k, |v j|) ^ 2 := hsq
      _ ≤ (univ.erase k).card * ∑ j ∈ univ.erase k, |v j| ^ 2 := hcs
      _ ≤ ((n:ℝ) - 1) * S := by rw [hcard]; exact mul_le_mul_of_nonneg_left hsub hn1
  -- combine: |λ|^3 S m^2 ≤ 2 M m^2 (n-1) S
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM (fun _ => 1) (fun _ => Or.inl rfl))
  have key : |lam| ^ 3 * (S * m ^ 2) ≤ (2 * ((n:ℝ) - 1) * M) * (S * m ^ 2) := by
    have e : |lam| ^ 2 * m ^ 2 ≤ ((n:ℝ) - 1) * S := by rw [sq_abs]; exact h2
    calc |lam| ^ 3 * (S * m ^ 2) = (|lam| * S) * (|lam| ^ 2 * m ^ 2) := by ring
      _ ≤ (2 * M * m ^ 2) * (((n:ℝ) - 1) * S) :=
          mul_le_mul h1 e (by positivity) (by positivity)
      _ = (2 * ((n:ℝ) - 1) * M) * (S * m ^ 2) := by ring
  exact le_of_mul_le_mul_right key (by positivity)

/-- Gaussian rounding: `G± = ½ (I ± c A)^2` with `c^2 (A²)_{ii} = 1`, `A_{ii} = 0` has unit diagonal. -/
theorem gauss_diag (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i, A i i = 0) (c : ℝ)
    (hc : ∀ i, c ^ 2 * (A * A) i i = 1) (s : ℝ) (hs : s = 1 ∨ s = -1) (i : Fin n) :
    ((1/2:ℝ) • ((1 + (s * c) • A) * (1 + (s * c) • A))) i i = 1 := by
  have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> subst h <;> norm_num
  have : (1 + (s * c) • A) * (1 + (s * c) • A) = 1 + (2 * (s * c)) • A + (s * c) ^ 2 • (A * A) := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, two_mul, add_smul]
    rw [sq]; abel
  rw [this]
  have h1 : ((1/2:ℝ) • (1 + (2 * (s * c)) • A + (s * c) ^ 2 • (A * A))) i i =
      1/2 * (1 + 2 * (s * c) * A i i + (s * c) ^ 2 * (A * A) i i) := by
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq]
  rw [h1, hA i, mul_pow, hs2, one_mul, hc i]; norm_num

theorem gauss_diff (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    (1/2:ℝ) • ((1 + c • A) * (1 + c • A)) - (1/2:ℝ) • ((1 + (-c) • A) * (1 + (-c) • A)) =
      (2 * c) • A := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, smul_add, neg_smul, neg_mul,
    mul_neg, neg_neg, smul_neg]
  module

/-- `|arcsin b - arcsin a| ≥ |b - a|` on `[-1,1]` (ordered form). -/
theorem arcsin_sub_ge (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    b - a ≤ Real.arcsin b - Real.arcsin a := by
  have h1 : Real.sin (Real.arcsin b) = b := Real.sin_arcsin (by linarith) hb
  have h2 : Real.sin (Real.arcsin a) = a := Real.sin_arcsin ha (by linarith)
  have hmono : Real.arcsin a ≤ Real.arcsin b := Real.arcsin_le_arcsin hab
  have := Real.abs_sin_sub_sin_le (Real.arcsin b) (Real.arcsin a)
  rw [h1, h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at this
  exact this

/-- Rademacher threshold rounding: with conditional means `ε g ± h`, the difference of the two
pair products is exactly the cross term. -/
theorem rounding_cross (e g h e' g' h' : ℝ) :
    (e * g + h) * (e' * g' + h') - (e * g - h) * (e' * g' - h') = 2 * (e * g * h' + e' * g' * h) := by
  ring

end QuadSec1

