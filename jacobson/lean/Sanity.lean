/-
Copyright: see repository README.

# Sanity checks for the core definitions

Small theorems showing that the library's definitions are the intended, non-degenerate notions.

* `IsPrimeRing.of_isSimpleRing`: every simple ring is prime; e.g. `M₂(ℚ)`
  (`isPrimeRing_matrix_rat`), which has zero divisors (`matrix_rat_not_noZeroDivisors`). So
  `IsPrimeRing` is the noncommutative notion and does not force commutativity or domain-ness.
* `kdim_int`: the Gabriel–Rentschler Krull dimension of `ℤ` as a `ℤ`-module is `1`; together with
  `kdim_eq_zero_iff` (`Kdim M = 0 ↔ M ≠ 0` artinian) and `kdim_eq_bot_iff` (`Kdim M = −∞ ↔ M = 0`)
  this pins down the normalisation of `kdim`.
-/
import PrimeIdeals
import KrullDim
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.Matrix.Notation

namespace JacobsonConjecture

open Deviation

/-! ### Prime rings -/

/-- A simple ring is a prime ring. -/
theorem IsPrimeRing.of_isSimpleRing (R : Type*) [Ring R] [IsSimpleRing R] : IsPrimeRing R := by
  rw [isPrimeRing_iff]
  refine ⟨inferInstance, fun a b hab => ?_⟩
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  have hmem : a ∈ (colonLeft (⊥ : Ideal R) b).toTwoSided := by
    rw [Ideal.mem_toTwoSided, mem_colonLeft]
    intro r
    rw [hab r]
    exact Submodule.zero_mem _
  have h1 := IsSimpleRing.one_mem_of_ne_zero_mem _ ha hmem
  rw [Ideal.mem_toTwoSided, mem_colonLeft] at h1
  simpa using h1 1

/-- `M₂(ℚ)` is a prime ring. -/
theorem isPrimeRing_matrix_rat : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℚ) :=
  IsPrimeRing.of_isSimpleRing _

/-- `M₂(ℚ)` has zero divisors, so prime rings need not be domains. -/
theorem matrix_rat_not_noZeroDivisors : ¬ NoZeroDivisors (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro h
  let e : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
  have he : e * e = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, Matrix.mul_apply, Fin.sum_univ_two]
  have hne : e ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 0) 1
    simp [e] at this
  rcases h.eq_zero_or_eq_zero_of_mul_eq_zero he with h' | h' <;> exact hne h'

/-! ### Krull dimension of `ℤ` -/

/-- A nonzero ideal of `ℤ` has a quotient of Krull dimension `≤ 0`. -/
lemma kdim_int_quotient_le_zero (I : Ideal ℤ) (hI : I ≠ ⊥) :
    kdim ℤ (ℤ ⧸ I) ≤ (((0 : Ordinal) : WithBot Ordinal) : WithTop (WithBot Ordinal)) := by
  have : Finite (ℤ ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I hI
  have : IsArtinian ℤ (ℤ ⧸ I) := isArtinian_of_finite
  rcases subsingleton_or_nontrivial (ℤ ⧸ I) with hs | hn
  · rw [(kdim_eq_bot_iff (R := ℤ) (M := ℤ ⧸ I)).2 hs]
    exact bot_le
  · exact ((kdim_eq_zero_iff (R := ℤ) (M := ℤ ⧸ I)).2 ⟨hn, inferInstance⟩).le

/-- **Sanity check**: `Kdim ℤ = 1` (as a module over itself). -/
theorem kdim_int :
    kdim ℤ ℤ = (((1 : Ordinal) : WithBot Ordinal) : WithTop (WithBot Ordinal)) := by
  have h01 : ((0 : Ordinal) : WithBot Ordinal) < ((1 : Ordinal) : WithBot Ordinal) :=
    WithBot.coe_lt_coe.2 zero_lt_one
  -- upper bound: every descending chain of ideals has eventually artinian factors
  have hle : kdim ℤ ℤ ≤ (((1 : Ordinal) : WithBot Ordinal) : WithTop (WithBot Ordinal)) := by
    rw [kdim, dev_le_coe_iff]
    refine DevLE.of_chainCond bot_le fun f hf _ _ => ?_
    by_cases hz : ∃ m, f m = ⊥
    · obtain ⟨m, hm⟩ := hz
      refine ⟨m, fun n hn => ⟨0, h01, DevLE.of_eq _ ?_⟩⟩
      have h1 : f (n + 1) = ⊥ := le_bot_iff.1 (hm ▸ hf (by omega : m ≤ n + 1))
      have h2 : f n = ⊥ := le_bot_iff.1 (hm ▸ hf hn)
      rw [h1, h2]
    · push Not at hz
      refine ⟨0, fun n _ => ⟨0, h01, ?_⟩⟩
      rw [← dev_le_coe_iff]
      refine le_trans (dev_mono_interval le_rfl (hf (Nat.le_succ n)) le_top) ?_
      rw [← kdim_quotient]
      exact kdim_int_quotient_le_zero _ (hz (n + 1))
  -- lower bound: the drop lemma for multiplication by `2`
  have hlt : (((0 : Ordinal) : WithBot Ordinal) : WithTop (WithBot Ordinal)) < kdim ℤ ℤ := by
    let f : ℤ →ₗ[ℤ] ℤ := LinearMap.lsmul ℤ ℤ 2
    have hf : Function.Injective f := fun x y hxy => by
      simpa [f] using hxy
    have hdrop := kdim_quotient_range_lt_of_isNoetherian f hf
    have hrange : LinearMap.range f ≠ ⊤ := by
      intro htop
      obtain ⟨x, hx⟩ := LinearMap.range_eq_top.1 htop 1
      simp only [f, LinearMap.lsmul_apply, smul_eq_mul] at hx
      omega
    have : Nontrivial (ℤ ⧸ LinearMap.range f) :=
      Submodule.Quotient.nontrivial_iff.2 hrange
    have : Finite (ℤ ⧸ LinearMap.range f) := by
      refine Ideal.finiteQuotientOfFreeOfNeBot (LinearMap.range f) ?_
      intro h0
      have : f 1 ∈ LinearMap.range f := LinearMap.mem_range_self f 1
      rw [h0, Submodule.mem_bot] at this
      simp [f] at this
    have : IsArtinian ℤ (ℤ ⧸ LinearMap.range f) := isArtinian_of_finite
    rwa [(kdim_eq_zero_iff (R := ℤ) (M := ℤ ⧸ LinearMap.range f)).2
      ⟨inferInstance, inferInstance⟩] at hdrop
  -- conclude: the only value in `(0, 1]` is `1`
  generalize kdim ℤ ℤ = x at hle hlt
  induction x using WithTop.recTopCoe with
  | top => exact absurd hle (by simp)
  | coe y =>
    induction y using WithBot.recBotCoe with
    | bot => exact absurd hlt (by simp)
    | coe o =>
      have hle' : o ≤ 1 := by exact_mod_cast hle
      have hlt' : 0 < o := by exact_mod_cast hlt
      have : o = 1 := le_antisymm hle' (by simpa using Order.add_one_le_of_lt hlt')
      rw [this]

end JacobsonConjecture
