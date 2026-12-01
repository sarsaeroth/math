import Mathlib
import Sec1Bounds

/-!
# Quadratic sign discrepancy, section 1: spectral consequences of the discrepancy bound

Throughout, `K` bounds the bilinear form on the real cube:
`∀ x y ∈ [-1,1]^n, |∑ i j, A i j * x i * y j| ≤ K`  (i.e. `‖A‖_{∞→1} ≤ K`).
For `A ∈ A_n`, `QuadSec1.bilinear_bound` gives `K = 4 M(A)`.

* `trace_fourth_le` (Theorem B): entries in `[-1,1]`, zero diagonal ⇒
  `∑ i j ((A*A) i j)^2 ≤ n (n-1) K`  (this is `tr A⁴` for symmetric `A`).
* `bilin_sq_le` (Theorem A): entries in `[-1,1]` ⇒ for real unit `u, v`, `(uᵀ A v)^2 ≤ 2 K`,
  i.e. `‖A‖_op^2 ≤ 2 K`; proof by Hadamard's three-lines theorem (Riesz–Thorin at θ = 1/2).
* `bilin_sq_le_general`: `(uᵀ A v)^2 ≤ 2 K ‖u‖² ‖v‖²` for all real `u, v`.
* `*_M` corollaries: with `K = 4M` for symmetric zero-diagonal `A`.
-/

open Finset Complex

namespace QuadSec1

variable {n : ℕ}

/-- The cube bilinear bound. -/
def CubeBound (A : Matrix (Fin n) (Fin n) ℝ) (K : ℝ) : Prop :=
  ∀ x y : Fin n → ℝ, (∀ i, |x i| ≤ 1) → (∀ j, |y j| ≤ 1) → |∑ i, ∑ j, A i j * x i * y j| ≤ K

lemma cubeBound_of_M (A : Matrix (Fin n) (Fin n) ℝ) (hS : A.transpose = A) (hA : ∀ i, A i i = 0)
    (M : ℝ) (hM : ∀ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) → |Q A x| ≤ M) :
    CubeBound A (4 * M) := by
  intro x y hx hy
  have h := bilinear_bound A hS hA M hM x y hx hy
  have e : x ⬝ᵥ (A.mulVec y) = ∑ i, ∑ j, A i j * x i * y j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rwa [e] at h

lemma CubeBound.nonneg {A : Matrix (Fin n) (Fin n) ℝ} {K : ℝ} (h : CubeBound A K) : 0 ≤ K := by
  have := h 0 0 (by simp) (by simp); simpa using (abs_nonneg _).trans this

/-! ## Theorem B -/

/-- Theorem B: `∑_{i,j} ((A²)_{ij})² ≤ n (n-1) K`. -/
theorem trace_fourth_le (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i, A i i = 0)
    (hent : ∀ i j, |A i j| ≤ 1) (K : ℝ) (hK : CubeBound A K) :
    ∑ i, ∑ j, ((A * A) i j) ^ 2 ≤ (n:ℝ) * ((n:ℝ) - 1) * K := by
  have hK0 := hK.nonneg
  -- row bound: |(A c)_i| ≤ n - 1 for c in the cube
  have hrow : ∀ (c : Fin n → ℝ), (∀ k, |c k| ≤ 1) → ∀ i, |∑ k, A i k * c k| ≤ (n:ℝ) - 1 := by
    intro c hc i
    calc |∑ k, A i k * c k| ≤ ∑ k, |A i k * c k| := abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ univ.erase i, |A i k * c k| := by
          rw [← Finset.add_sum_erase _ _ (mem_univ i), hA i]; simp
      _ ≤ ∑ k ∈ univ.erase i, (1:ℝ) := sum_le_sum fun k _ => by
          rw [abs_mul]; nlinarith [hent i k, hc k, abs_nonneg (A i k), abs_nonneg (c k)]
      _ = (n:ℝ) - 1 := by
          rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
          have : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact i.elim0)
          push_cast [this]; ring
  -- column j of A is in the cube; ‖A c‖² ≤ ‖A c‖_∞ ‖A c‖_1 ≤ (n-1) K
  have hcol : ∀ j, ∑ i, ((A * A) i j) ^ 2 ≤ ((n:ℝ) - 1) * K := by
    intro j
    set c : Fin n → ℝ := fun k => A k j
    have hc : ∀ k, |c k| ≤ 1 := fun k => hent k j
    set w : Fin n → ℝ := fun i => ∑ k, A i k * c k
    have hw : ∀ i, (A * A) i j = w i := fun i => by simp [Matrix.mul_apply, w, c]
    -- sign vector of w
    set s : Fin n → ℝ := fun i => if 0 ≤ w i then 1 else -1
    have hs : ∀ i, |s i| ≤ 1 := fun i => by by_cases h : 0 ≤ w i <;> simp [s, h]
    have hsw : ∀ i, s i * w i = |w i| := fun i => by
      by_cases h : 0 ≤ w i
      · simp [s, h, abs_of_nonneg h]
      · simp [s, h, abs_of_neg (not_le.mp h)]
    have hl1 : ∑ i, |w i| ≤ K := by
      have := hK s c hs hc
      have e : ∑ i, ∑ k, A i k * s i * c k = ∑ i, |w i| := by
        refine sum_congr rfl fun i _ => ?_
        rw [← hsw i]; simp only [w, Finset.mul_sum]
        exact sum_congr rfl fun k _ => by ring
      rw [e, abs_of_nonneg (sum_nonneg fun i _ => abs_nonneg _)] at this
      exact this
    calc ∑ i, ((A * A) i j) ^ 2 = ∑ i, |w i| * |w i| := by
          refine sum_congr rfl fun i _ => ?_; rw [hw i, ← sq, sq_abs]
      _ ≤ ∑ i, ((n:ℝ) - 1) * |w i| := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hrow c hc i) (abs_nonneg _)
      _ = ((n:ℝ) - 1) * ∑ i, |w i| := by rw [Finset.mul_sum]
      _ ≤ ((n:ℝ) - 1) * K := by
          have : (0:ℝ) ≤ (n:ℝ) - 1 := by
            rcases Nat.eq_zero_or_pos n with h | h
            · subst h; exact j.elim0
            · have : (1:ℝ) ≤ n := by exact_mod_cast h
              linarith
          exact mul_le_mul_of_nonneg_left hl1 this
  rw [Finset.sum_comm]
  calc ∑ j, ∑ i, ((A * A) i j) ^ 2 ≤ ∑ _j : Fin n, ((n:ℝ) - 1) * K := sum_le_sum fun j _ => hcol j
    _ = (n:ℝ) * ((n:ℝ) - 1) * K := by simp [sum_const, card_univ]; ring

theorem trace_fourth_le_M (A : Matrix (Fin n) (Fin n) ℝ) (hS : A.transpose = A)
    (hA : ∀ i, A i i = 0) (hent : ∀ i j, |A i j| ≤ 1) (M : ℝ)
    (hM : ∀ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) → |Q A x| ≤ M) :
    ∑ i, ∑ j, ((A * A) i j) ^ 2 ≤ 4 * (n:ℝ) * ((n:ℝ) - 1) * M := by
  have := trace_fourth_le A hA hent _ (cubeBound_of_M A hS hA M hM)
  linarith

/-- For symmetric `A`, `tr A⁴ = ∑_{i,j} ((A²)_{ij})²`. -/
lemma trace_pow_four (A : Matrix (Fin n) (Fin n) ℝ) (hS : A.transpose = A) :
    Matrix.trace (A * A * (A * A)) = ∑ i, ∑ j, ((A * A) i j) ^ 2 := by
  have hB : (A * A).transpose = A * A := by rw [Matrix.transpose_mul, hS]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := A * A) (N := A * A)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have : (A * A) j i = (A * A) i j := by
    conv_lhs => rw [← hB]
    rfl
  rw [this, sq]

/-! ## Complex bilinear bound -/

/-- Complexification: the bilinear form is bounded by `2K` on the complex unit polydisc. -/
lemma complex_bilin_le (A : Matrix (Fin n) (Fin n) ℝ) (K : ℝ) (hK : CubeBound A K)
    (α β : Fin n → ℂ) (hα : ∀ i, ‖α i‖ ≤ 1) (hβ : ∀ j, ‖β j‖ ≤ 1) :
    ‖∑ i, ∑ j, (A i j : ℂ) * α i * β j‖ ≤ 2 * K := by
  set w := ∑ i, ∑ j, (A i j : ℂ) * α i * β j with hwdef
  by_cases hw : w = 0
  · rw [hw, norm_zero]; linarith [hK.nonneg]
  -- rotate α by the unit phase c = conj w / ‖w‖
  set c : ℂ := (starRingEnd ℂ) w / (‖w‖ : ℂ)
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hc : ‖c‖ = 1 := by
    simp only [c, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_norm]
    exact div_self hwpos.ne'
  have hcw : c * w = (‖w‖ : ℂ) := by
    simp only [c]
    rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hw' : (‖w‖:ℂ) ≠ 0 := by exact_mod_cast hwpos.ne'
    field_simp
    push_cast; ring
  set α' : Fin n → ℂ := fun i => c * α i
  have hα' : ∀ i, ‖α' i‖ ≤ 1 := fun i => by simp only [α', norm_mul, hc, one_mul]; exact hα i
  have key : ‖w‖ = (∑ i, ∑ j, (A i j : ℂ) * α' i * β j).re := by
    have : ∑ i, ∑ j, (A i j : ℂ) * α' i * β j = c * w := by
      simp only [α', hwdef, Finset.mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [this, hcw, Complex.ofReal_re]
  have hre : (∑ i, ∑ j, (A i j : ℂ) * α' i * β j).re =
      ∑ i, ∑ j, A i j * (α' i).re * (β j).re - ∑ i, ∑ j, A i j * (α' i).im * (β j).im := by
    simp only [Complex.re_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp [Complex.mul_re]
  have h1 := hK (fun i => (α' i).re) (fun j => (β j).re)
    (fun i => (abs_re_le_norm _).trans (hα' i)) (fun j => (abs_re_le_norm _).trans (hβ j))
  have h2 := hK (fun i => (α' i).im) (fun j => (β j).im)
    (fun i => (abs_im_le_norm _).trans (hα' i)) (fun j => (abs_im_le_norm _).trans (hβ j))
  rw [key, hre]
  have := abs_sub (∑ i, ∑ j, A i j * (α' i).re * (β j).re) (∑ i, ∑ j, A i j * (α' i).im * (β j).im)
  linarith [le_abs_self (∑ i, ∑ j, A i j * (α' i).re * (β j).re -
    ∑ i, ∑ j, A i j * (α' i).im * (β j).im)]

/-! ## Theorem A via three lines -/

/-- Phase coefficient: `u i / |u i|` (or `0`). -/
noncomputable def sgnc (u : Fin n → ℝ) (i : Fin n) : ℝ := if u i = 0 then 0 else u i / |u i|

/-- `φ_i(z) = sgn(u_i) |u_i|^{2z}`. -/
noncomputable def phi (u : Fin n → ℝ) (i : Fin n) (z : ℂ) : ℂ :=
  (sgnc u i : ℂ) * Complex.exp (2 * z * (Real.log |u i| : ℂ))

lemma norm_phi (u : Fin n → ℝ) (i : Fin n) (z : ℂ) :
    ‖phi u i z‖ = |sgnc u i| * Real.exp (2 * z.re * Real.log |u i|) := by
  simp only [phi, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re]

lemma abs_sgnc_le (u : Fin n → ℝ) (i : Fin n) : |sgnc u i| ≤ 1 := by
  unfold sgnc; split_ifs with h
  · simp
  · rw [abs_div, abs_abs, div_self (abs_pos.mpr h).ne']

lemma phi_half (u : Fin n → ℝ) (i : Fin n) : phi u i (1/2) = (u i : ℂ) := by
  unfold phi sgnc
  by_cases h : u i = 0
  · simp [h]
  · simp only [h, ite_false]
    have : 2 * (1/2 : ℂ) * (Real.log |u i| : ℂ) = ((Real.log |u i| : ℝ) : ℂ) := by ring
    rw [this, ← Complex.ofReal_exp, Real.exp_log (abs_pos.mpr h), ← Complex.ofReal_mul,
      div_mul_cancel₀ _ (abs_pos.mpr h).ne']

lemma norm_phi_le_one (u : Fin n → ℝ) (hu : ∀ i, |u i| ≤ 1) (i : Fin n) (z : ℂ)
    (hz : 0 ≤ z.re) : ‖phi u i z‖ ≤ 1 := by
  rw [norm_phi]
  have hl : Real.log |u i| ≤ 0 := Real.log_nonpos (abs_nonneg _) (hu i)
  have : Real.exp (2 * z.re * Real.log |u i|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) hl)
  calc |sgnc u i| * Real.exp (2 * z.re * Real.log |u i|) ≤ 1 * 1 :=
        mul_le_mul (abs_sgnc_le u i) this (Real.exp_pos _).le zero_le_one
    _ = 1 := by ring

lemma norm_phi_re_one (u : Fin n → ℝ) (i : Fin n) (z : ℂ) (hz : z.re = 1) :
    ‖phi u i z‖ ≤ u i ^ 2 := by
  rw [norm_phi, hz]
  by_cases h : u i = 0
  · simp [sgnc, h]
  · have : Real.exp (2 * 1 * Real.log |u i|) = u i ^ 2 := by
      rw [mul_one, mul_comm, Real.exp_mul, Real.exp_log (abs_pos.mpr h)]
      norm_cast; rw [sq_abs]
    rw [this]
    exact mul_le_of_le_one_left (sq_nonneg _) (abs_sgnc_le u i)

lemma norm_phi_re_zero (u : Fin n → ℝ) (i : Fin n) (z : ℂ) (hz : z.re = 0) :
    ‖phi u i z‖ ≤ 1 := by
  rw [norm_phi, hz]; simpa using abs_sgnc_le u i

lemma abs_le_one_of_unit (u : Fin n → ℝ) (hu : ∑ i, u i ^ 2 = 1) (i : Fin n) : |u i| ≤ 1 := by
  have : u i ^ 2 ≤ 1 := hu ▸ single_le_sum (f := fun i => u i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [← sq_abs] at this
  nlinarith [abs_nonneg (u i)]

/-- Theorem A: for real unit vectors `u, v`, `(uᵀ A v)^2 ≤ 2K`, hence `‖A‖_op^2 ≤ 2K`. -/
theorem bilin_sq_le (A : Matrix (Fin n) (Fin n) ℝ) (hent : ∀ i j, |A i j| ≤ 1) (K : ℝ)
    (hK : CubeBound A K) (u v : Fin n → ℝ) (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ j, v j ^ 2 = 1) :
    (∑ i, ∑ j, A i j * u i * v j) ^ 2 ≤ 2 * K := by
  have hK0 := hK.nonneg
  have hu1 := abs_le_one_of_unit u hu
  have hv1 := abs_le_one_of_unit v hv
  set F : ℂ → ℂ := fun z => ∑ i, ∑ j, (A i j : ℂ) * phi u i z * phi v j z
  have hdiff : Differentiable ℂ F := by
    simp only [F, phi]; fun_prop
  have hF : F (1/2) = ((∑ i, ∑ j, A i j * u i * v j : ℝ) : ℂ) := by
    simp only [F, phi_half]; push_cast; rfl
  have hB : BddAbove ((norm ∘ F) '' HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ i, ∑ j, |A i j|, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : 0 ≤ z.re := hz.1
    simp only [Function.comp_apply, F]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (sum_le_sum fun j _ => ?_))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |A i j| * ‖phi u i z‖ * ‖phi v j z‖ ≤ |A i j| * 1 * 1 := by
          gcongr
          · exact norm_phi_le_one u hu1 i z hz0
          · exact norm_phi_le_one v hv1 j z hz0
      _ = |A i j| := by ring
  have ha : ∀ z ∈ Complex.re ⁻¹' {(0:ℝ)}, ‖F z‖ ≤ 2 * K := by
    intro z hz
    exact complex_bilin_le A K hK _ _ (fun i => norm_phi_re_zero u i z hz)
      (fun j => norm_phi_re_zero v j z hz)
  have hb : ∀ z ∈ Complex.re ⁻¹' {(1:ℝ)}, ‖F z‖ ≤ 1 := by
    intro z hz
    have hz' : z.re = 1 := hz
    simp only [F]
    calc ‖∑ i, ∑ j, (A i j : ℂ) * phi u i z * phi v j z‖
        ≤ ∑ i, ∑ j, u i ^ 2 * v j ^ 2 := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans
            (sum_le_sum fun j _ => ?_))
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |A i j| * ‖phi u i z‖ * ‖phi v j z‖ ≤ 1 * (u i ^ 2) * (v j ^ 2) := by
                gcongr
                · exact hent i j
                · exact norm_phi_re_one u i z hz'
                · exact norm_phi_re_one v j z hz'
            _ = u i ^ 2 * v j ^ 2 := by ring
      _ = 1 := by rw [← Finset.sum_mul_sum, hu, hv, one_mul]
  have hz : (1/2 : ℂ) ∈ HadamardThreeLines.verticalClosedStrip 0 1 := by
    simp only [HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, Set.mem_Icc]
    norm_num
  have h3 := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F hz
    hdiff.diffContOnCl hB ha hb
  have hre : (1/2 : ℂ).re = 1/2 := by norm_num
  rw [hre, Real.one_rpow, mul_one, hF, Complex.norm_real, Real.norm_eq_abs] at h3
  have h4 : (2 * K) ^ (1 - 1/2 : ℝ) = Real.sqrt (2 * K) := by
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [h4] at h3
  calc (∑ i, ∑ j, A i j * u i * v j) ^ 2 = |∑ i, ∑ j, A i j * u i * v j| ^ 2 := (sq_abs _).symm
    _ ≤ Real.sqrt (2 * K) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    _ = 2 * K := Real.sq_sqrt (by linarith)

/-- Theorem A, homogeneous form: `(uᵀ A v)^2 ≤ 2 K ‖u‖² ‖v‖²` for all real `u, v`. -/
theorem bilin_sq_le_general (A : Matrix (Fin n) (Fin n) ℝ) (hent : ∀ i j, |A i j| ≤ 1) (K : ℝ)
    (hK : CubeBound A K) (u v : Fin n → ℝ) :
    (∑ i, ∑ j, A i j * u i * v j) ^ 2 ≤ 2 * K * (∑ i, u i ^ 2) * (∑ j, v j ^ 2) := by
  set a := ∑ i, u i ^ 2
  set b := ∑ j, v j ^ 2
  have ha0 : 0 ≤ a := sum_nonneg fun _ _ => sq_nonneg _
  have hb0 : 0 ≤ b := sum_nonneg fun _ _ => sq_nonneg _
  rcases ha0.eq_or_lt with ha | ha
  · have : ∀ i, u i = 0 := fun i => by
      have := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i))).mp ha.symm i (mem_univ i)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    simp [this, ← ha]
  rcases hb0.eq_or_lt with hb | hb
  · have : ∀ j, v j = 0 := fun j => by
      have := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp hb.symm j (mem_univ j)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    simp [this, ← hb]
  set u' : Fin n → ℝ := fun i => u i / Real.sqrt a
  set v' : Fin n → ℝ := fun j => v j / Real.sqrt b
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0
  have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb0
  have hpa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hpb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hu' : ∑ i, u' i ^ 2 = 1 := by
    simp only [u', div_pow, hsa, ← Finset.sum_div]; exact div_self ha.ne'
  have hv' : ∑ j, v' j ^ 2 = 1 := by
    simp only [v', div_pow, hsb, ← Finset.sum_div]; exact div_self hb.ne'
  have h := bilin_sq_le A hent K hK u' v' hu' hv'
  have e : ∑ i, ∑ j, A i j * u' i * v' j =
      (∑ i, ∑ j, A i j * u i * v j) / (Real.sqrt a * Real.sqrt b) := by
    simp only [u', v', Finset.sum_div]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    field_simp
  rw [e, div_pow, mul_pow, hsa, hsb, div_le_iff₀ (by positivity)] at h
  linarith

/-- Theorem A for `A ∈ A_n`: `(uᵀ A v)^2 ≤ 8 M(A)` for real unit `u, v`. -/
theorem bilin_sq_le_M (A : Matrix (Fin n) (Fin n) ℝ) (hS : A.transpose = A) (hA : ∀ i, A i i = 0)
    (hent : ∀ i j, |A i j| ≤ 1) (M : ℝ)
    (hM : ∀ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) → |Q A x| ≤ M)
    (u v : Fin n → ℝ) (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ j, v j ^ 2 = 1) :
    (∑ i, ∑ j, A i j * u i * v j) ^ 2 ≤ 8 * M := by
  have := bilin_sq_le A hent _ (cubeBound_of_M A hS hA M hM) u v hu hv
  linarith

end QuadSec1
