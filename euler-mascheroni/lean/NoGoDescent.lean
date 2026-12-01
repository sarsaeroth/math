import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.Algebraic.Basic

/-!
# The algebraic core of Theorem 18.1 (moderate-growth no-go)

Note `directions/18_moderate_growth_nogo.md`. After the analytic steps of Theorem 18.1
(the remainder `∑ (Q_n α - P_n) zⁿ` is entire of polynomial growth, hence a polynomial `R`),
one is left with the algebraic situation

  `K ⊆ L` fields, `𝒬, 𝒫 ∈ K⟦X⟧`, `R ∈ L[X]`, `α ∈ L`, `α 𝒬 - 𝒫 = R` in `L⟦X⟧`,
  `𝒬` not (the expansion of) a rational function over `L`,

and the claim is `α ∈ K` (algebraic over `ℚ` when `K = ℚ̄`).

The proof formalized here is shorter than the descent argument of note 18: comparing
coefficients of index `n > deg R` gives `α Q_n = P_n`, and some such `Q_n` is nonzero
because `𝒬` is not a polynomial; so `α = P_n / Q_n ∈ K`. In particular only
"`𝒬` is not a polynomial" is needed, which is weaker than "`𝒬` is not rational".

* `mem_range_of_smul_sub_eq_poly` : the core statement, with `𝒬` not a polynomial over `K`.
* `mem_range_of_not_rational` : the version with `𝒬` not rational over `L` (as in note 18).
* `isAlgebraic_of_not_rational` : if `K` is algebraic over `F` (e.g. `F = ℚ`, `K = ℚ̄`),
  then `α` is algebraic over `F`.
-/

namespace EulerMascheroni.NoGo

open PowerSeries

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A power series whose coefficients vanish beyond `d` is a polynomial. -/
lemma eq_trunc_of_coeff_eq_zero (Q : PowerSeries K) (d : ℕ)
    (h : ∀ n, d < n → coeff n Q = 0) : Q = (trunc (d + 1) Q : PowerSeries K) := by
  ext n
  rw [Polynomial.coeff_coe, coeff_trunc]
  split_ifs with hn
  · rfl
  · exact h n (by omega)

/-- **Algebraic core of Theorem 18.1.** If `α 𝒬 - 𝒫` is a polynomial over `L` and `𝒬 ∈ K⟦X⟧`
is not a polynomial, then `α ∈ K`. -/
theorem mem_range_of_smul_sub_eq_poly (Q P : PowerSeries K) (R : Polynomial L) (α : L)
    (h : α • map (algebraMap K L) Q - map (algebraMap K L) P = (R : PowerSeries L))
    (hQ : ∀ q : Polynomial K, Q ≠ (q : PowerSeries K)) :
    α ∈ (algebraMap K L).range := by
  -- some coefficient of index `> deg R` of `𝒬` is nonzero
  obtain ⟨n, hn, hQn⟩ : ∃ n, R.natDegree < n ∧ coeff n Q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hQ _ (eq_trunc_of_coeff_eq_zero Q R.natDegree hcon)
  have hc := congrArg (coeff n) h
  rw [map_sub, coeff_smul, coeff_map, coeff_map, Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt hn, smul_eq_mul, sub_eq_zero] at hc
  refine ⟨coeff n P / coeff n Q, ?_⟩
  have hQn' : algebraMap K L (coeff n Q) ≠ 0 := by
    rwa [ne_eq, _root_.map_eq_zero]
  rw [map_div₀, ← hc, mul_div_assoc, div_self hQn', mul_one]

/-- **Theorem 18.1, algebraic part, as stated in note 18:** `𝒬` is not equal, over `L`,
to the expansion of a rational function `a / b` (`a, b ∈ L[X]`, `b ≠ 0`). Then `α ∈ K`. -/
theorem mem_range_of_not_rational (Q P : PowerSeries K) (R : Polynomial L) (α : L)
    (h : α • map (algebraMap K L) Q - map (algebraMap K L) P = (R : PowerSeries L))
    (hQ : ¬ ∃ a b : Polynomial L, b ≠ 0 ∧
      map (algebraMap K L) Q * (b : PowerSeries L) = (a : PowerSeries L)) :
    α ∈ (algebraMap K L).range := by
  refine mem_range_of_smul_sub_eq_poly Q P R α h fun q hq => hQ ⟨q.map (algebraMap K L), 1,
    one_ne_zero, ?_⟩
  rw [hq, Polynomial.coe_one, mul_one]
  ext n
  simp

/-- **Corollary.** If moreover `K` is algebraic over `F` (e.g. `F = ℚ` and `K = ℚ̄`), then `α`
is algebraic over `F`. -/
theorem isAlgebraic_of_not_rational {F : Type*} [Field F] [Algebra F K] [Algebra F L]
    [IsScalarTower F K L] [Algebra.IsAlgebraic F K]
    (Q P : PowerSeries K) (R : Polynomial L) (α : L)
    (h : α • map (algebraMap K L) Q - map (algebraMap K L) P = (R : PowerSeries L))
    (hQ : ¬ ∃ a b : Polynomial L, b ≠ 0 ∧
      map (algebraMap K L) Q * (b : PowerSeries L) = (a : PowerSeries L)) :
    IsAlgebraic F α := by
  obtain ⟨x, rfl⟩ := mem_range_of_not_rational Q P R α h hQ
  exact (Algebra.IsAlgebraic.isAlgebraic (R := F) x).algebraMap

end EulerMascheroni.NoGo
