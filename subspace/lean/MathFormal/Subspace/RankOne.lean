import Mathlib

/-!
# Rank-one commutators: finite-rank witnesses and the moment obstruction

Formalizes the algebraic core of `~/math/subspace/cauchy/note.md`:

* `exists_invariant_of_finiteRank_commutator` (Lemma 1): on an infinite-dimensional complex normed
  space, if `K ≠ 0` has finite rank and `TK - KT` has rank at most one, then `T` has a nontrivial
  closed invariant subspace (either `range K` or `ker K`).
* `pow_mul_sub_mul_pow` : the telescoping identity `a^(n+1) b - b a^(n+1) = ∑ a^(n-k) (ab-ba) a^k`.
* `powerSeries_dichotomy` : if `α ν_n - c μ_n = ∑_{i+j=n-1} μ_i ν_j` for all `n` and `α c = 0`,
  then `μ = 0` or `ν = 0` (via the integral domain `ℂ⟦X⟧`).
* `moment_dichotomy` (core of Theorem 9): if `[D,K] = x ⊗ y`, `K u = α x`, `K* v = γ y`, `α γ = 0`,
  then `y ⊥ D^m u` for all `m` or `v ⊥ D^k x` for all `k`.
-/

open PowerSeries Finset

namespace MathFormal.Subspace.RankOne

section Lemma1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- **Lemma 1.** Finite-rank rank-one-commutator witnesses only produce the obvious invariant
subspaces `range K` or `ker K`. -/
theorem exists_invariant_of_finiteRank_commutator (hX : ¬ FiniteDimensional ℂ X)
    (T K : X →L[ℂ] X) (hK0 : K ≠ 0) (hKfin : FiniteDimensional ℂ (LinearMap.range (K : X →ₗ[ℂ] X)))
    (f : X) (g : X →L[ℂ] ℂ) (hcomm : ∀ x, T (K x) - K (T x) = g x • f) :
    ∃ M : Submodule ℂ X, IsClosed (M : Set X) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M := by
  set R := LinearMap.range (K : X →ₗ[ℂ] X)
  by_cases hf : f ∈ R
  · refine ⟨R, Submodule.isClosed_of_finiteDimensional R, ?_, ?_, ?_⟩
    · intro h
      apply hK0
      ext x
      have : K x ∈ R := LinearMap.mem_range_self _ x
      rw [h, Submodule.mem_bot] at this
      simpa using this
    · intro h
      apply hX
      have : FiniteDimensional ℂ (⊤ : Submodule ℂ X) := h ▸ hKfin
      exact Module.Finite.equiv (LinearEquiv.ofTop ⊤ rfl)
    · rintro _ ⟨x, rfl⟩
      have h1 : T (K x) = K (T x) + g x • f := by rw [← hcomm x]; abel
      change T (K x) ∈ R
      rw [h1]
      exact R.add_mem (LinearMap.mem_range_self _ _) (R.smul_mem _ hf)
  · refine ⟨LinearMap.ker (K : X →ₗ[ℂ] X), ?_, ?_, ?_, ?_⟩
    · exact K.isClosed_ker
    · intro h
      apply hX
      have hinj : Function.Injective (K : X →ₗ[ℂ] X) := LinearMap.ker_eq_bot.mp h
      exact Module.Finite.of_injective (K : X →ₗ[ℂ] X).rangeRestrict
        (by
          intro a b hab
          apply hinj
          simpa using congrArg Subtype.val hab)
    · intro h
      apply hK0
      ext x
      have : x ∈ LinearMap.ker (K : X →ₗ[ℂ] X) := h ▸ Submodule.mem_top
      simpa using this
    · intro x hx
      have hx' : K x = 0 := hx
      have h1 : K (T x) = -(g x • f) := by
        have := hcomm x
        rw [hx', map_zero, zero_sub] at this
        rw [← this, neg_neg]
      by_cases hg : g x = 0
      · show K (T x) = 0
        rw [h1, hg, zero_smul, neg_zero]
      · exfalso
        apply hf
        have : f = -(g x)⁻¹ • K (T x) := by
          rw [h1, neg_smul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hg, one_smul]
        rw [this]
        exact R.smul_mem _ (LinearMap.mem_range_self _ _)

end Lemma1

section Telescope

variable {A : Type*} [Ring A]

/-- Telescoping: `a^(n+1) b - b a^(n+1) = ∑_{k ≤ n} a^(n-k) (a b - b a) a^k`. -/
theorem pow_mul_sub_mul_pow (a b : A) (n : ℕ) :
    a ^ (n + 1) * b - b * a ^ (n + 1) =
      ∑ k ∈ range (n + 1), a ^ (n - k) * (a * b - b * a) * a ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hsplit : a ^ (n + 1 + 1) * b - b * a ^ (n + 1 + 1) =
        a * (a ^ (n + 1) * b - b * a ^ (n + 1)) + (a * b - b * a) * a ^ (n + 1) := by
      rw [pow_succ' a (n + 1)]
      generalize a ^ (n + 1) = P
      noncomm_ring
    rw [hsplit, ih, mul_sum]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have : n + 1 - k = (n - k) + 1 := by omega
    rw [this, pow_succ', mul_assoc, mul_assoc, mul_assoc]

end Telescope

section Series

/-- If `α ν_n - c μ_n = ∑_{i+j=n-1} μ_i ν_j` and `α c = 0` then `μ = 0` or `ν = 0`. -/
theorem powerSeries_dichotomy (μ ν : ℕ → ℂ) (α c : ℂ) (hαc : α * c = 0)
    (h0 : α * ν 0 - c * μ 0 = 0)
    (h : ∀ n, α * ν (n + 1) - c * μ (n + 1) = ∑ k ∈ range (n + 1), μ k * ν (n - k)) :
    (∀ m, μ m = 0) ∨ (∀ k, ν k = 0) := by
  set M : ℂ⟦X⟧ := PowerSeries.mk μ
  set N : ℂ⟦X⟧ := PowerSeries.mk ν
  have key : C α * N - C c * M = X * (M * N) := by
    ext n
    rcases n with _ | n
    · simp [M, N, h0]
    · rw [coeff_succ_X_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i M * coeff j N) n]
      simp only [map_sub, coeff_C_mul, coeff_mk, M, N]
      exact h n
  -- Case analysis on which of `α`, `c` vanishes.
  rcases mul_eq_zero.mp hαc with hα | hc
  · -- `α = 0`: `-(c M) = X M N`, i.e. `M * (C c + X N) = 0`.
    have : M * (C c + X * N) = 0 := by
      have := key
      rw [hα, map_zero, zero_mul, zero_sub] at this
      linear_combination -this
    rcases mul_eq_zero.mp this with hM | hcN
    · left; intro m; simpa [M] using congrArg (coeff m) hM
    · -- `C c + X N = 0` forces `c = 0` and `N = 0`.
      right
      have hc0 : c = 0 := by simpa using congrArg (coeff 0) hcN
      have hXN : X * N = 0 := by simpa [hc0] using hcN
      have hN : N = 0 := (mul_eq_zero.mp hXN).resolve_left X_ne_zero
      intro k; simpa [N] using congrArg (coeff k) hN
  · -- `c = 0`: `α N = X M N`, i.e. `N * (C α - X M) = 0`.
    have : N * (C α - X * M) = 0 := by
      have := key
      rw [hc, map_zero, zero_mul, sub_zero] at this
      linear_combination this
    rcases mul_eq_zero.mp this with hN | hαM
    · right; intro k; simpa [N] using congrArg (coeff k) hN
    · left
      have ha0 : α = 0 := by simpa using congrArg (coeff 0) hαM
      have hXM : X * M = 0 := by
        have : C α - X * M = 0 := hαM
        rw [ha0, map_zero, zero_sub, neg_eq_zero] at this
        exact this
      have hM : M = 0 := (mul_eq_zero.mp hXM).resolve_left X_ne_zero
      intro m; simpa [M] using congrArg (coeff m) hM

end Series

section Moment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" a ", " b "⟫" => @inner ℂ _ _ a b

/-- **Moment obstruction** (core of Theorem 9). Suppose `[D, K] = x ⊗ y`, `K u = α x`, and
`⟪v, K w⟫ = c ⟪y, w⟫` for all `w` (i.e. `K* v = γ y` with `c = conj γ`), with `α c = 0`. Then
`y ⊥ D^m u` for all `m`, or `v ⊥ D^k x` for all `k`. -/
theorem moment_dichotomy (D K : Module.End ℂ E) (x y u v : E) (α c : ℂ)
    (hDK : ∀ w, (D * K - K * D) w = ⟪y, w⟫ • x)
    (hKu : K u = α • x) (hKv : ∀ w, ⟪v, K w⟫ = c * ⟪y, w⟫) (hαc : α * c = 0) :
    (∀ m : ℕ, ⟪y, (D ^ m) u⟫ = 0) ∨ (∀ k : ℕ, ⟪v, (D ^ k) x⟫ = 0) := by
  set μ : ℕ → ℂ := fun m => ⟪y, (D ^ m) u⟫
  set ν : ℕ → ℂ := fun k => ⟪v, (D ^ k) x⟫
  -- the two evaluations of `⟪v, (D^n K - K D^n) u⟫`
  have lhs : ∀ n, ⟪v, (D ^ n * K - K * D ^ n) u⟫ = α * ν n - c * μ n := by
    intro n
    simp only [LinearMap.sub_apply, Module.End.mul_apply, hKu, map_smul, inner_sub_right,
      inner_smul_right, hKv, ν, μ]
  have rhs : ∀ n, ⟪v, (D ^ (n + 1) * K - K * D ^ (n + 1)) u⟫ =
      ∑ k ∈ range (n + 1), μ k * ν (n - k) := by
    intro n
    rw [pow_mul_sub_mul_pow, LinearMap.sum_apply, inner_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [Module.End.mul_apply, hDK, map_smul, inner_smul_right, μ, ν]
  refine powerSeries_dichotomy μ ν α c hαc ?_ ?_
  · rw [← lhs 0]; simp
  · intro n; rw [← lhs (n + 1), rhs n]

end Moment

end MathFormal.Subspace.RankOne
