import Mathlib

/-!
# The `r`-adic congruence for Egyptian fractions with squarefree denominators

Paper statements covered (preprint, Part II, section on sphenic sums: the p-adic lemma and the
validity of the Lagrangian lower bound):

* **Lemma 1 (p-adic).** If `S` is a finite set of squarefree positive integers with
  `Σ_{n∈S} 1/n ∈ ℤ`, then for every prime `r`,
  `Σ_{n∈S, r∣n} (n/r)⁻¹ ≡ 0 (mod r)` (`Egyptian.SphenicCongruence.lemma1`, an identity in
  `ZMod r`; every `n/r` is a unit mod `r` by squarefreeness).
  Numerator form, which needs no squarefreeness: the rational number
  `Σ_{n∈S, r∣n} 1/(n/r)` equals `r·a/b` with `a, b ∈ ℤ`, `r ∤ b`, i.e. it has `r`-adic valuation
  `≥ 1` (`lemma1_numerator`).
* **Corollary.** No prime divides exactly one element of `S` (`no_prime_divides_exactly_one`).
* **Validity of the Lagrangian bound.** For `λ` and `w(n) = λ/n − 1`, if `Σ 1/n = 1` then
  `Σ_{n∈S} w(n) = λ − |S|` (`lagrangian_identity`); hence for any family `𝒜 ∋ S` and any upper
  bound `W` of `Σ_T w` over `T ∈ 𝒜`, `|S| ≥ λ − W` (`card_ge_of_family_bound`).  In particular this
  applies to the family of all finite sets of sphenic numbers satisfying the Lemma 1 congruences
  for an arbitrary set of primes (`sphenic_lower_bound`), which is the family used in Lemma 2 of
  the paper.  (The numerical certificate `W` for `λ = 24000` is not formalised.)
-/

namespace Egyptian.SphenicCongruence

open Finset

/-- If `n` is squarefree and `r ∣ n` for a prime `r`, then `r ∤ n / r`. -/
theorem not_dvd_div_of_squarefree {r n : ℕ} (hr : r.Prime) (hn : Squarefree n) (hrn : r ∣ n) :
    ¬ r ∣ n / r := by
  intro h
  obtain ⟨m, hm⟩ := hrn
  have hpos : 0 < r := hr.pos
  rw [hm, Nat.mul_div_cancel_left _ hpos] at h
  obtain ⟨t, ht⟩ := h
  have : r * r ∣ n := ⟨t, by rw [hm, ht]; ring⟩
  exact hr.one_lt.ne' (Nat.isUnit_iff.mp (hn r this))

/-- **Lemma 1 (r-adic congruence).** For a finite set `S` of squarefree integers with integral
reciprocal sum, `Σ_{n ∈ S, r ∣ n} (n/r)⁻¹ = 0` in `ZMod r`. -/
theorem lemma1 (S : Finset ℕ) (hsq : ∀ n ∈ S, Squarefree n)
    (hint : ∃ z : ℤ, ∑ n ∈ S, (1 : ℚ) / n = z) (r : ℕ) [hr : Fact r.Prime] :
    ∑ n ∈ S.filter (r ∣ ·), (((n / r : ℕ) : ZMod r))⁻¹ = 0 := by
  classical
  obtain ⟨z, hz⟩ := hint
  have hrp := hr.out
  set c : ℕ → ℕ := fun n => if r ∣ n then n / r else n with hc
  have hc_ndvd : ∀ n ∈ S, ¬ r ∣ c n := by
    intro n hn
    by_cases h : r ∣ n
    · simp only [hc, h, ite_true]; exact not_dvd_div_of_squarefree hrp (hsq n hn) h
    · simp [hc, h]
  have hc_ne : ∀ n ∈ S, c n ≠ 0 := fun n hn h0 => hc_ndvd n hn (h0 ▸ dvd_zero r)
  have hn_eq : ∀ n ∈ S, (n : ℚ) = if r ∣ n then (r : ℚ) * c n else c n := by
    intro n hn
    by_cases h : r ∣ n
    · have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast hrp.ne_zero
      simp only [hc, h, ite_true]
      rw [Nat.cast_div h hr0]
      field_simp
    · simp [hc, h]
  set L : ℕ := ∏ n ∈ S, c n with hL
  set P : ℕ → ℕ := fun n => ∏ m ∈ S.erase n, c m with hP
  have hLP : ∀ n ∈ S, c n * P n = L := fun n hn => Finset.mul_prod_erase S c hn
  -- the key identity, over ℚ
  have hterm : ∀ n ∈ S, (r : ℚ) * L * (1 / n) = if r ∣ n then (P n : ℚ) else r * P n := by
    intro n hn
    have hcn : (c n : ℚ) ≠ 0 := by exact_mod_cast hc_ne n hn
    have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast hrp.ne_zero
    rw [hn_eq n hn, ← hLP n hn]
    split_ifs <;> push_cast <;> field_simp
  have hsumQ : ((r * L * z : ℤ) : ℚ) =
      ((∑ n ∈ S, if r ∣ n then (P n : ℤ) else r * P n : ℤ) : ℚ) := by
    push_cast
    rw [← hz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hterm n hn]
  have hsumZ := congrArg (fun t : ℤ => (t : ZMod r)) (Int.cast_injective hsumQ)
  simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, Int.cast_sum] at hsumZ
  have hsum0 : ∑ n ∈ S.filter (r ∣ ·), (P n : ZMod r) = 0 := by
    rw [Finset.sum_filter]
    refine Eq.trans ?_ hsumZ.symm
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  -- now `P n = L · (c n)⁻¹` in `ZMod r`
  have hcZ : ∀ n ∈ S, (c n : ZMod r) ≠ 0 := fun n hn h =>
    hc_ndvd n hn ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hLZ : (L : ZMod r) ≠ 0 := by
    rw [hL, Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr hcZ
  have hPinv : ∀ n ∈ S, (P n : ZMod r) = L * (c n : ZMod r)⁻¹ := by
    intro n hn
    rw [← hLP n hn, Nat.cast_mul, mul_comm (c n : ZMod r), mul_assoc,
      mul_inv_cancel₀ (hcZ n hn), mul_one]
  have : (L : ZMod r) * ∑ n ∈ S.filter (r ∣ ·), ((n / r : ℕ) : ZMod r)⁻¹ = 0 := by
    rw [Finset.mul_sum, ← hsum0]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_filter] at hn
    rw [hPinv n hn.1]
    simp [hc, hn.2]
  exact (mul_eq_zero.mp this).resolve_left hLZ

/-- **Lemma 1, numerator form** (no squarefreeness needed): `Σ_{n∈S, r∣n} 1/(n/r) = r·a/b`
with `r ∤ b`; i.e. the sum has `r`-adic valuation at least `1`. -/
theorem lemma1_numerator (S : Finset ℕ) (hint : ∃ z : ℤ, ∑ n ∈ S, (1 : ℚ) / n = z)
    {r : ℕ} (hr : r.Prime) :
    ∃ a b : ℤ, ¬ (r : ℤ) ∣ b ∧
      ∑ n ∈ S.filter (r ∣ ·), (1 : ℚ) / ((n / r : ℕ) : ℚ) = r * a / b := by
  classical
  obtain ⟨z, hz⟩ := hint
  set T := S.filter (fun n => ¬ r ∣ n) with hT
  set b : ℕ := ∏ n ∈ T, n with hb
  have hT0 : ∀ n ∈ T, n ≠ 0 := fun n hn h0 => (Finset.mem_filter.mp hn).2 (h0 ▸ dvd_zero r)
  have hbr : ¬ r ∣ b := by
    rw [hb]
    intro h
    obtain ⟨n, hn, hd⟩ := (hr.prime.dvd_finsetProd_iff _).mp h
    exact (Finset.mem_filter.mp hn).2 hd
  have hb0 : (b : ℚ) ≠ 0 := by
    rw [hb, Nat.cast_prod]; exact Finset.prod_ne_zero_iff.mpr fun n hn => by exact_mod_cast hT0 n hn
  set B : ℕ := ∑ n ∈ T, ∏ m ∈ T.erase n, m with hB
  have hBT : (B : ℚ) = b * ∑ n ∈ T, (1 : ℚ) / n := by
    rw [hB, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hT0 n hn
    rw [hb, ← Finset.mul_prod_erase T (fun m => m) hn]
    push_cast
    field_simp
  refine ⟨z * b - B, b, by exact_mod_cast hbr, ?_⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not S (r ∣ ·) (fun n => (1 : ℚ) / n)
  have hX : ∑ n ∈ S.filter (r ∣ ·), (1 : ℚ) / ((n / r : ℕ) : ℚ)
      = r * ∑ n ∈ S.filter (r ∣ ·), (1 : ℚ) / n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hd := (Finset.mem_filter.mp hn).2
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · rw [Nat.cast_div hd (by exact_mod_cast hr.ne_zero)]
      have : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
      have : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
      field_simp
  rw [hX]
  have : ∑ n ∈ S.filter (r ∣ ·), (1 : ℚ) / n = z - ∑ n ∈ T, (1 : ℚ) / n := by
    rw [← hz, ← hsplit]; ring
  rw [this]
  push_cast
  rw [hBT]
  field_simp

/-- **Corollary.** No prime divides exactly one element of `S`. -/
theorem no_prime_divides_exactly_one (S : Finset ℕ) (hsq : ∀ n ∈ S, Squarefree n)
    (hint : ∃ z : ℤ, ∑ n ∈ S, (1 : ℚ) / n = z) {r : ℕ} (hr : r.Prime) :
    (S.filter (r ∣ ·)).card ≠ 1 := by
  have := Fact.mk hr
  intro h1
  obtain ⟨n₀, hn₀⟩ := Finset.card_eq_one.mp h1
  have key := lemma1 S hsq hint r
  rw [hn₀, Finset.sum_singleton, inv_eq_zero, ZMod.natCast_eq_zero_iff] at key
  have hmem : n₀ ∈ S.filter (r ∣ ·) := hn₀ ▸ Finset.mem_singleton_self n₀
  rw [Finset.mem_filter] at hmem
  exact not_dvd_div_of_squarefree hr (hsq n₀ hmem.1) hmem.2 key

/-! ### Validity of the Lagrangian bound -/

/-- Sphenic numbers: squarefree with exactly three prime factors. -/
def IsSphenic (n : ℕ) : Prop := Squarefree n ∧ n.primeFactors.card = 3

/-- The Lagrangian weight `w(n) = λ/n − 1` ("value in terms"). -/
def weight (lam : ℚ) (n : ℕ) : ℚ := lam / n - 1

/-- `Σ_{n∈S} w(n) = λ − |S|` whenever `Σ 1/n = 1`. -/
theorem lagrangian_identity (lam : ℚ) (S : Finset ℕ) (h1 : ∑ n ∈ S, (1 : ℚ) / n = 1) :
    ∑ n ∈ S, weight lam n = lam - S.card := by
  simp only [weight, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [show ∑ n ∈ S, lam / (n : ℚ) = lam * ∑ n ∈ S, (1 : ℚ) / n by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, h1, mul_one]

/-- **Abstract validity of the Lagrangian bound.** If `S` has `Σ 1/n = 1`, lies in a family `𝒜`,
and `W` bounds `Σ_T w` for every `T ∈ 𝒜`, then `|S| ≥ λ − W`. -/
theorem card_ge_of_family_bound (lam W : ℚ) (𝒜 : Set (Finset ℕ)) (S : Finset ℕ)
    (hS : S ∈ 𝒜) (h1 : ∑ n ∈ S, (1 : ℚ) / n = 1) (hW : ∀ T ∈ 𝒜, ∑ n ∈ T, weight lam n ≤ W) :
    lam - W ≤ S.card := by
  have := hW S hS
  rw [lagrangian_identity lam S h1] at this
  linarith

/-- Integer form: `|S| ≥ ⌈λ − W⌉`. -/
theorem card_ge_ceil_of_family_bound (lam W : ℚ) (𝒜 : Set (Finset ℕ)) (S : Finset ℕ)
    (hS : S ∈ 𝒜) (h1 : ∑ n ∈ S, (1 : ℚ) / n = 1) (hW : ∀ T ∈ 𝒜, ∑ n ∈ T, weight lam n ≤ W) :
    ⌈lam - W⌉ ≤ (S.card : ℤ) :=
  Int.ceil_le.mpr (by exact_mod_cast card_ge_of_family_bound lam W 𝒜 S hS h1 hW)

/-- The Lemma 1 congruence at the prime `r` for a finite set `T`. -/
def CongruentAt (r : ℕ) (T : Finset ℕ) : Prop :=
  ∑ n ∈ T.filter (r ∣ ·), (((n / r : ℕ) : ZMod r))⁻¹ = 0

/-- The relaxed family `𝒜_R`: finite sets of distinct sphenic numbers satisfying the Lemma 1
congruences at the primes in `R` (the sum condition is dropped). -/
def relaxedFamily (R : Set ℕ) : Set (Finset ℕ) :=
  {T | (∀ n ∈ T, IsSphenic n) ∧ ∀ r ∈ R, r.Prime → CongruentAt r T}

/-- Every feasible `S` (sphenic, `Σ 1/n = 1`) lies in the relaxed family. -/
theorem mem_relaxedFamily (R : Set ℕ) (S : Finset ℕ) (hS : ∀ n ∈ S, IsSphenic n)
    (h1 : ∑ n ∈ S, (1 : ℚ) / n = 1) : S ∈ relaxedFamily R := by
  refine ⟨hS, fun r _ hr => ?_⟩
  have := Fact.mk hr
  exact lemma1 S (fun n hn => (hS n hn).1) ⟨1, by rw [h1]; norm_num⟩ r

/-- **Validity of the sphenic Lagrangian lower bound.** For every `λ`, every set of primes `R`,
and every upper bound `W` of `Σ_T (λ/n − 1)` over the relaxed family `𝒜_R`, every set `S` of
distinct sphenic numbers with `Σ 1/n = 1` has `|S| ≥ λ − W`. -/
theorem sphenic_lower_bound (lam W : ℚ) (R : Set ℕ)
    (hW : ∀ T ∈ relaxedFamily R, ∑ n ∈ T, weight lam n ≤ W)
    (S : Finset ℕ) (hS : ∀ n ∈ S, IsSphenic n) (h1 : ∑ n ∈ S, (1 : ℚ) / n = 1) :
    lam - W ≤ S.card :=
  card_ge_of_family_bound lam W _ S (mem_relaxedFamily R S hS h1) h1 hW

end Egyptian.SphenicCongruence
