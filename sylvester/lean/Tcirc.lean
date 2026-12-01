import Witness

/-!
# The finite core of the T-criterion

* `dvd_G_mul_pred`: for a prime `p ≥ 5` and every `k`, `p ∣ G(k(p-1))` (Fermat).
* `logRadG n = Σ_{ℓ ∣ G(n) prime} log ℓ = log rad G(n)` (`logRadG_eq_log_prod`).
* `Tcirc D = Σ_{1 ≤ n ≤ D} log rad G(n)` (the paper's `T°(D)`).
* `Tcirc_ge`: `T°(D) ≥ Σ_{5 ≤ p ≤ D+1 prime} ⌊D/(p-1)⌋ log p`.
-/

namespace NonWieferich

open Finset

/-- **Fermat.** For a prime `p ≥ 5` and every `k ≥ 0`: `p ∣ G(k(p-1))`. -/
theorem dvd_G_mul_pred {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (k : ℕ) : p ∣ G (k * (p - 1)) := by
  have := Fact.mk hp
  rw [dvd_G_iff]
  have hne : ∀ a : ℕ, 0 < a → a < 5 → (a : ZMod p) ≠ 0 := by
    intro a ha ha5 h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd ha h0; omega
  have h2 := ZMod.pow_card_sub_one_eq_one (hne 2 (by norm_num) (by norm_num))
  have h3 := ZMod.pow_card_sub_one_eq_one (hne 3 (by norm_num) (by norm_num))
  push_cast at h2 h3
  rw [mul_comm, pow_mul, pow_mul, h2, h3, one_pow]
  exact ⟨rfl, rfl⟩

/-- `log rad G(n) = Σ_{ℓ ∣ G(n) prime} log ℓ`. -/
noncomputable def logRadG (n : ℕ) : ℝ := ∑ ℓ ∈ (G n).primeFactors, Real.log ℓ

theorem logRadG_eq_log_prod (n : ℕ) :
    logRadG n = Real.log ((∏ ℓ ∈ (G n).primeFactors, ℓ : ℕ) : ℝ) := by
  rw [logRadG, Nat.cast_prod, Real.log_prod]
  intro ℓ hℓ
  exact_mod_cast (Nat.prime_of_mem_primeFactors hℓ).ne_zero

/-- `T°(D) = Σ_{1 ≤ n ≤ D} log rad G(n)`. -/
noncomputable def Tcirc (D : ℕ) : ℝ := ∑ n ∈ Icc 1 D, logRadG n

lemma G_ne_zero {n : ℕ} (hn : 1 ≤ n) : G n ≠ 0 := by
  rw [G]
  intro h
  have := (Nat.gcd_eq_zero_iff.mp h).1
  have : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
  omega

/-- **The T° lower bound.** `T°(D) ≥ Σ_{5 ≤ p ≤ D+1 prime} ⌊D/(p-1)⌋ log p`. -/
theorem Tcirc_ge (D : ℕ) :
    ∑ p ∈ (Icc 5 (D + 1)).filter Nat.Prime, ((D / (p - 1) : ℕ) : ℝ) * Real.log p ≤ Tcirc D := by
  classical
  set P := (Icc 5 (D + 1)).filter Nat.Prime
  -- step 1: count multiples
  have hcount : ∀ p ∈ P,
      ((D / (p - 1) : ℕ) : ℝ) * Real.log p =
        ∑ n ∈ Icc 1 D, if (p - 1) ∣ n then Real.log p else 0 := by
    intro p _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [show Icc 1 D = Ioc 0 D by ext; simp; omega, Nat.Ioc_filter_dvd_card_eq_div]
  rw [Finset.sum_congr rfl hcount, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro n hn
  rw [Finset.mem_Icc] at hn
  rw [← Finset.sum_filter, logRadG]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨⟨h5, _⟩, hpp⟩, hdvd⟩ := hp
    obtain ⟨k, hk⟩ := hdvd
    rw [Nat.mem_primeFactors]
    refine ⟨hpp, ?_, G_ne_zero hn.1⟩
    rw [hk, mul_comm]
    exact dvd_G_mul_pred hpp h5 k
  · intro ℓ hℓ _
    exact Real.log_natCast_nonneg ℓ

end NonWieferich
