import FiniteJacobi
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Jacobi's identity for the cube of the Euler function

We prove, in `ℤ⟦X⟧`,
$$ \prod_{n \ge 1} (1 - X^n)^3 = \sum_{m \ge 0} (-1)^m (2m+1) X^{m(m+1)/2}. $$

## Proof outline

1. Gaussian binomial coefficients `Ramanujan.gauss j k` $= \binom{j+k}{j}_q$ are defined by the
   $q$-Pascal recursion and satisfy `gauss j k * (q;q)_j * (q;q)_k = (q;q)_{j+k}`.
2. The (homogeneous) $q$-binomial theorem
   $\prod_{i<M} (v + u q^i) = \sum_{j+k=M} q^{j(j-1)/2} \binom{M}{j}_q u^j v^k$
   is proved in `(ℤ⟦X⟧)[z]` for arbitrary `u v`.
3. With `M = 2n+1`, `u = z`, `v = q^n` this is a finite form of Jacobi's triple product, with a
   factor `(1 + z)`. Differentiating in `z` and evaluating at `z = -1` gives the finite identity
   $$ (q;q)_n^2 = \sum_{a=0}^{n} (-1)^a (2a+1) q^{a(a+1)/2} \binom{2n+1}{n-a}_q .$$
4. Letting `n → ∞` coefficientwise (all congruences are modulo `X^K`) gives Jacobi's identity.

Steps 1–2 are in `Gauss`, step 3 in `FiniteJacobi`,
step 4 here.
-/

open PowerSeries Finset

namespace Ramanujan

/-! ### Passing to the limit -/

/-- The power series `∑_{m ≥ 0} (-1)^m (2m+1) X^{m(m+1)/2}`. -/
noncomputable def jacobiSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun i ↦ ∑ a ∈ range (i + 1), if tri (a + 1) = i then jacobiCoeff a else 0

theorem coeff_jacobiSeries_tri (m : ℕ) : coeff (tri (m + 1)) jacobiSeries = jacobiCoeff m := by
  rw [jacobiSeries, coeff_mk, sum_eq_single m]
  · simp
  · intro b _ hb
    simp only [ite_eq_right_iff]
    intro h
    exact absurd (tri_succ_injective h) hb
  · intro hm
    exact absurd (mem_range.mpr (Nat.lt_succ_of_le (le_tri_succ m))) hm

/-- Coefficient form: `coeff (m(m+1)/2) = (-1)^m (2m+1)`. -/
theorem coeff_jacobiSeries_triangle (m : ℕ) :
    coeff (m * (m + 1) / 2) jacobiSeries = (-1) ^ m * (2 * m + 1) := by
  rw [← tri_succ_eq, coeff_jacobiSeries_tri, jacobiCoeff]

theorem coeff_jacobiSeries_eq_zero {i : ℕ} (h : ∀ m, tri (m + 1) ≠ i) :
    coeff i jacobiSeries = 0 := by
  rw [jacobiSeries, coeff_mk]
  exact sum_eq_zero fun a _ ↦ by simp [h a]

lemma X_pow_dvd_jacobiSeries_sub (n : ℕ) :
    (X : ℤ⟦X⟧) ^ (n + 1) ∣
      jacobiSeries - ∑ a ∈ range (n + 1), C (jacobiCoeff a) * X ^ tri (a + 1) := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [map_sub, jacobiSeries, coeff_mk, map_sum, sub_eq_zero]
  simp_rw [coeff_C_mul_X_pow]
  have : ∀ a, (if i = tri (a + 1) then jacobiCoeff a else 0) =
      (if tri (a + 1) = i then jacobiCoeff a else 0) := fun a ↦ by
    split_ifs <;> first | rfl | omega
  simp_rw [this]
  apply sum_subset (range_subset_range.mpr (by omega))
  intro a ha ha'
  rw [mem_range] at ha'
  simp only [ite_eq_right_iff]
  intro h
  have := le_tri_succ a
  omega

lemma prod_sub_one_dvd {a : ℤ⟦X⟧} {f : ℕ → ℤ⟦X⟧} :
    ∀ t : Finset ℕ, (∀ j ∈ t, a ∣ f j - 1) → a ∣ ∏ j ∈ t, f j - 1 := by
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    intro h
    rw [prod_insert hx]
    have h1 := h x (mem_insert_self _ _)
    have h2 := ih (fun j hj ↦ h j (mem_insert_of_mem hj))
    have : f x * ∏ j ∈ t, f j - 1 = (f x - 1) * ∏ j ∈ t, f j + (∏ j ∈ t, f j - 1) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) h2

/-- The Euler function `∏ (1 - X^(n+1))` (Mathlib's `pentagonalSeries`) agrees with the finite
product `(q;q)_m` up to degree `m`. -/
lemma X_pow_dvd_pentagonalSeries_sub (m : ℕ) :
    (X : ℤ⟦X⟧) ^ (m + 1) ∣ pentagonalSeries ℤ - eulerProd m := by
  rw [X_pow_dvd_iff]
  intro i hi
  obtain ⟨s, hs, hsub⟩ := ((coeff_prod_one_sub_X_pow_eventually_eq ℤ i).and
    (Filter.eventually_ge_atTop (range m))).exists
  rw [map_sub, ← hs, ← map_sub]
  have hdvd : (X : ℤ⟦X⟧) ^ (m + 1) ∣ ∏ j ∈ s, (1 - X ^ (j + 1)) - eulerProd m := by
    classical
    rw [← prod_sdiff hsub]
    have : (∏ j ∈ s \ range m, (1 - X ^ (j + 1) : ℤ⟦X⟧)) *
        ∏ j ∈ range m, (1 - X ^ (j + 1) : ℤ⟦X⟧) - eulerProd m =
        (∏ j ∈ s \ range m, (1 - X ^ (j + 1) : ℤ⟦X⟧) - 1) * eulerProd m := by
      rw [eulerProd]; ring
    rw [this]
    apply dvd_mul_of_dvd_left
    apply prod_sub_one_dvd
    intro j hj
    rw [mem_sdiff, mem_range] at hj
    rw [show (1 - X ^ (j + 1) : ℤ⟦X⟧) - 1 = -X ^ (j + 1) by ring, dvd_neg]
    exact pow_dvd_pow _ (by omega)
  exact X_pow_dvd_iff.mp hdvd i hi

lemma constantCoeff_pentagonalSeries : constantCoeff (pentagonalSeries ℤ) = 1 := by
  have h := X_pow_dvd_iff.mp (X_pow_dvd_pentagonalSeries_sub 0) 0 (by omega)
  rw [eulerProd_zero, map_sub, coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eq_constantCoeff_apply, map_one, sub_eq_zero] at h
  exact h

lemma isUnit_pentagonalSeries : IsUnit (pentagonalSeries ℤ) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_pentagonalSeries]
  exact isUnit_one

/-- **Jacobi's identity** (algebraic form): the cube of the Euler function
`pentagonalSeries ℤ = ∏ (1 - X^(n+1))` is `∑ (-1)^m (2m+1) X^{m(m+1)/2}`. -/
theorem pentagonalSeries_pow_three : pentagonalSeries ℤ ^ 3 = jacobiSeries := by
  ext N
  set E := pentagonalSeries ℤ with hE
  set n := 2 * N with hn
  have hK : ∀ m, N ≤ m → (X : ℤ⟦X⟧) ^ (N + 1) ∣ E - eulerProd m := fun m hm ↦
    dvd_trans (pow_dvd_pow _ (by omega)) (X_pow_dvd_pentagonalSeries_sub m)
  -- step 1: E³ ≡ E (q;q)_n²
  have h1 : (X : ℤ⟦X⟧) ^ (N + 1) ∣ E ^ 3 - E * eulerProd n ^ 2 := by
    rw [show E ^ 3 - E * eulerProd n ^ 2 = E * (E + eulerProd n) * (E - eulerProd n) by ring]
    exact dvd_mul_of_dvd_right (hK n (by omega)) _
  -- step 2: each Gaussian binomial times E is ≡ 1
  have hG : ∀ a ∈ range (n + 1), (X : ℤ⟦X⟧) ^ (N + 1) ∣
      C (jacobiCoeff a) * X ^ tri (a + 1) * (gauss (n - a) (n + 1 + a) * E) -
        C (jacobiCoeff a) * X ^ tri (a + 1) := by
    intro a ha
    rw [mem_range] at ha
    rw [← mul_sub_one]
    by_cases haN : a ≤ N
    · apply dvd_mul_of_dvd_right
      have hp := gauss_mul_eulerProd (n - a) (n + 1 + a)
      rw [show n - a + (n + 1 + a) = 2 * n + 1 by omega] at hp
      have d1 := hK (n - a) (by omega)
      have d2 := hK (n + 1 + a) (by omega)
      have d3 := hK (2 * n + 1) (by omega)
      have key : (gauss (n - a) (n + 1 + a) * E - 1) * E =
          gauss (n - a) (n + 1 + a) * (E * (E - eulerProd (n + 1 + a)) +
            eulerProd (n + 1 + a) * (E - eulerProd (n - a))) - (E - eulerProd (2 * n + 1)) := by
        linear_combination hp
      have : (X : ℤ⟦X⟧) ^ (N + 1) ∣ (gauss (n - a) (n + 1 + a) * E - 1) * E := by
        rw [key]
        exact dvd_sub (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right d2 _)
          (dvd_mul_of_dvd_right d1 _)) _) d3
      exact (isUnit_pentagonalSeries.dvd_mul_right).mp this
    · apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_right
      apply pow_dvd_pow
      have := le_tri_succ a
      omega
  have h2 : E * eulerProd n ^ 2 = ∑ a ∈ range (n + 1),
      C (jacobiCoeff a) * X ^ tri (a + 1) * (gauss (n - a) (n + 1 + a) * E) := by
    rw [finite_jacobi, mul_sum]
    exact sum_congr rfl fun a _ ↦ by ring
  have h3 : (X : ℤ⟦X⟧) ^ (N + 1) ∣ ∑ a ∈ range (n + 1), C (jacobiCoeff a) * X ^ tri (a + 1) -
      jacobiSeries := by
    rw [← dvd_neg, neg_sub]
    exact dvd_trans (pow_dvd_pow _ (by omega)) (X_pow_dvd_jacobiSeries_sub n)
  have hfin : (X : ℤ⟦X⟧) ^ (N + 1) ∣ E ^ 3 - jacobiSeries := by
    have : E ^ 3 - jacobiSeries = (E ^ 3 - E * eulerProd n ^ 2) +
        (∑ a ∈ range (n + 1), (C (jacobiCoeff a) * X ^ tri (a + 1) *
          (gauss (n - a) (n + 1 + a) * E) - C (jacobiCoeff a) * X ^ tri (a + 1))) +
        (∑ a ∈ range (n + 1), C (jacobiCoeff a) * X ^ tri (a + 1) - jacobiSeries) := by
      rw [sum_sub_distrib, ← h2]; ring
    rw [this]
    exact dvd_add (dvd_add h1 (dvd_sum hG)) h3
  have := X_pow_dvd_iff.mp hfin N (by omega)
  rwa [map_sub, sub_eq_zero] at this

namespace WithPiTopology
open PowerSeries.WithPiTopology

/-- **Jacobi's identity** as an infinite product:
`∏_{n ≥ 1} (1 - X^n)^3 = ∑_{m ≥ 0} (-1)^m (2m+1) X^{m(m+1)/2}` in `ℤ⟦X⟧`. -/
theorem tprod_one_sub_X_pow_pow_three :
    (∏' n, (1 - X ^ (n + 1) : ℤ⟦X⟧)) ^ 3 = jacobiSeries := by
  rw [tprod_one_sub_X_pow, pentagonalSeries_pow_three]

/-- **Jacobi's identity**, product form: the factors `(1 - X^(n+1))^3` have product
`jacobiSeries`. -/
theorem hasProd_one_sub_X_pow_pow_three :
    HasProd (fun n ↦ (1 - X ^ (n + 1) : ℤ⟦X⟧) ^ 3) jacobiSeries := by
  rw [← pentagonalSeries_pow_three]
  have h := hasProd_one_sub_X_pow ℤ
  simpa [pow_succ] using (h.mul h).mul h

end WithPiTopology

end Ramanujan
