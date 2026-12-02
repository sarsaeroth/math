import Mathlib

/-!
# The sieve wall (ba:thm:sieve)

Let `a_1, …, a_X` (`X ≥ 2`) be pairwise coprime positive integers, `g` real-valued and
multiplicative on products of two distinct primes, `A_m = #{i : m ∣ a_i}` and
`R(D) = Σ_{m ≤ D squarefree} |A_m - X g(m)|`. Let `P₂(D)` be the set of `i` such that `a_i` has two
distinct prime factors `q₁ < q₂` with `q₁q₂ ≤ D`.

* `key_ineq`: `|1 - u₁| + |1 - u₂| + |1 - u₁u₂/X| ≥ 1 - 1/X` for real `u₁, u₂` and `X ≥ 1`.
* `sieve_wall`: `(1 - 1/X) #P₂(D) ≤ R(D)`; `sieve_wall_two`: `#P₂(D) ≤ 2R(D)`.
* `mem_P2_of_omega`: if `a_i` has `k ≥ 2` distinct prime factors and `a_i² ≤ D^k` (i.e.
  `k ≥ 2 log a_i / log D`), then `i ∈ P₂(D)`.
-/

namespace SieveWall

open Finset

/-- **The elementary inequality** behind the sieve wall. -/
theorem key_ineq {X : ℝ} (hX : 1 ≤ X) (u₁ u₂ : ℝ) :
    1 - 1 / X ≤ |1 - u₁| + |1 - u₂| + |1 - u₁ * u₂ / X| := by
  have hX0 : 0 < X := by linarith
  set e₁ := |1 - u₁|
  set e₂ := |1 - u₂|
  have he₁ : 0 ≤ e₁ := abs_nonneg _
  have he₂ : 0 ≤ e₂ := abs_nonneg _
  have h3 : 0 ≤ |1 - u₁ * u₂ / X| := abs_nonneg _
  by_cases hc : X - 1 ≤ e₁
  · have hinv : 2 - X ≤ 1 / X := by rw [le_div_iff₀ hX0]; nlinarith [sq_nonneg (X - 1)]
    linarith
  push Not at hc
  have hu : ∀ u : ℝ, |u| ≤ 1 + |1 - u| := fun u => by
    have := abs_sub_abs_le_abs_sub u 1
    rw [abs_one, abs_sub_comm] at this; linarith
  have hy : |u₁ * u₂ / X| ≤ (1 + e₁) * (1 + e₂) / X := by
    rw [abs_div, abs_mul, abs_of_pos hX0]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (hu u₁) (hu u₂) (abs_nonneg _) (by positivity)) hX0.le
  have h1y : 1 - |u₁ * u₂ / X| ≤ |1 - u₁ * u₂ / X| := by
    have := abs_sub_abs_le_abs_sub 1 (u₁ * u₂ / X)
    rw [abs_one] at this; linarith
  have key : e₁ + e₂ + 1 - (1 + e₁) * (1 + e₂) / X - (1 - 1 / X) =
      ((X - 1) * e₁ + e₂ * (X - 1 - e₁)) / X := by
    field_simp; ring
  have : 0 ≤ ((X - 1) * e₁ + e₂ * (X - 1 - e₁)) / X := by
    apply div_nonneg _ hX0.le
    have : 0 ≤ (X - 1) * e₁ := mul_nonneg (by linarith) he₁
    have : 0 ≤ e₂ * (X - 1 - e₁) := mul_nonneg he₂ (by linarith)
    linarith
  linarith

variable {X : ℕ} (a : Fin X → ℕ)

/-- `A_m = #{i : m ∣ a_i}`. -/
def A (m : ℕ) : ℕ := (univ.filter (fun i => m ∣ a i)).card

/-- `R(D) = Σ_{m ≤ D squarefree} |A_m - X g(m)|`. -/
noncomputable def R (g : ℕ → ℝ) (D : ℕ) : ℝ :=
  ∑ m ∈ (Icc 1 D).filter Squarefree, |(A a m : ℝ) - X * g m|

/-- `P₂(D)`. -/
def IsP2 (D : ℕ) (n : ℕ) : Prop :=
  ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ < q₂ ∧ q₁ * q₂ ∣ n ∧ q₁ * q₂ ≤ D

open Classical in
noncomputable def P2 (D : ℕ) : Finset (Fin X) := univ.filter (fun i => IsP2 D (a i))

lemma A_eq_one {m : ℕ} (hm : 1 < m) (hcop : ∀ i j, i ≠ j → Nat.Coprime (a i) (a j)) {i : Fin X}
    (hi : m ∣ a i) : A a m = 1 := by
  rw [A, Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hj
    by_contra hne
    have := Nat.dvd_one.mp ((hcop j i hne) ▸ Nat.dvd_gcd hj hi)
    omega
  · rintro rfl; exact hi

/-- **ba:thm:sieve.** `(1 - 1/X) #P₂(D) ≤ R(D)`. -/
theorem sieve_wall (hX : 2 ≤ X) (hcop : ∀ i j, i ≠ j → Nat.Coprime (a i) (a j))
    (g : ℕ → ℝ) (hg : ∀ q₁ q₂ : ℕ, q₁.Prime → q₂.Prime → q₁ ≠ q₂ → g (q₁ * q₂) = g q₁ * g q₂)
    (D : ℕ) : (1 - 1 / (X : ℝ)) * (P2 a D).card ≤ R a g D := by
  classical
  -- choose the two primes for each `i ∈ P₂`
  have hch : ∀ i ∈ P2 a D, IsP2 D (a i) := fun i hi => (Finset.mem_filter.mp hi).2
  let Q₁ : Fin X → ℕ := fun i => if h : IsP2 D (a i) then h.choose else 0
  let Q₂ : Fin X → ℕ := fun i => if h : IsP2 D (a i) then h.choose_spec.choose else 0
  have hQ : ∀ i ∈ P2 a D, (Q₁ i).Prime ∧ (Q₂ i).Prime ∧ Q₁ i < Q₂ i ∧ Q₁ i * Q₂ i ∣ a i ∧
      Q₁ i * Q₂ i ≤ D := by
    intro i hi
    have h := hch i hi
    simp only [Q₁, Q₂, h, dite_true]
    exact h.choose_spec.choose_spec
  let T : Fin X → Finset ℕ := fun i => {Q₁ i, Q₂ i, Q₁ i * Q₂ i}
  have hTsub : (P2 a D).biUnion T ⊆ (Icc 1 D).filter Squarefree := by
    intro m hm
    obtain ⟨i, hi, hm⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨p1, p2, hlt, hdvd, hle⟩ := hQ i hi
    have h1 := p1.two_le
    have h2 := p2.two_le
    have hle1 : Q₁ i ≤ Q₁ i * Q₂ i := Nat.le_mul_of_pos_right _ (by omega)
    have hle2 : Q₂ i ≤ Q₁ i * Q₂ i := Nat.le_mul_of_pos_left _ (by omega)
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rcases hm with rfl | rfl | rfl
    · exact ⟨⟨by omega, by omega⟩, p1.squarefree⟩
    · exact ⟨⟨by omega, by omega⟩, p2.squarefree⟩
    · refine ⟨⟨by omega, hle⟩, ?_⟩
      exact Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes p1 p2).mpr hlt.ne, p1.squarefree,
        p2.squarefree⟩
  have hdisj : (P2 a D : Set (Fin X)).PairwiseDisjoint T := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro m hmi hmj
    have hdiv : ∀ k ∈ P2 a D, m ∈ T k → 1 < m ∧ m ∣ a k := by
      intro k hk hmk
      obtain ⟨p1, p2, hlt, hdvd, _⟩ := hQ k hk
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmk
      rcases hmk with rfl | rfl | rfl
      · exact ⟨p1.one_lt, (Dvd.intro _ rfl).trans hdvd⟩
      · exact ⟨p2.one_lt, (Dvd.intro_left _ rfl).trans hdvd⟩
      · exact ⟨by nlinarith [p1.two_le, p2.two_le], hdvd⟩
    obtain ⟨h1, hdi⟩ := hdiv i hi hmi
    obtain ⟨_, hdj⟩ := hdiv j hj hmj
    have := Nat.dvd_one.mp ((hcop i j hij) ▸ Nat.dvd_gcd hdi hdj)
    omega
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hX0 : (0 : ℝ) < X := by linarith
  have htriple : ∀ i ∈ P2 a D,
      1 - 1 / (X : ℝ) ≤ ∑ m ∈ T i, |(A a m : ℝ) - X * g m| := by
    intro i hi
    obtain ⟨p1, p2, hlt, hdvd, _⟩ := hQ i hi
    have hne12 : Q₁ i ≠ Q₂ i := hlt.ne
    have hne1 : Q₁ i ≠ Q₁ i * Q₂ i := by
      intro h; have := p2.two_le; nlinarith [p1.two_le]
    have hne2 : Q₂ i ≠ Q₁ i * Q₂ i := by
      intro h; have := p1.two_le; nlinarith [p2.two_le]
    have hA1 : A a (Q₁ i) = 1 := A_eq_one a p1.one_lt hcop ((Dvd.intro _ rfl).trans hdvd)
    have hA2 : A a (Q₂ i) = 1 := A_eq_one a p2.one_lt hcop ((Dvd.intro_left _ rfl).trans hdvd)
    have hA3 : A a (Q₁ i * Q₂ i) = 1 :=
      A_eq_one a (by nlinarith [p1.two_le, p2.two_le]) hcop hdvd
    simp only [T]
    rw [Finset.sum_insert (by simp [hne12, hne1]), Finset.sum_insert (by simp [hne2]),
      Finset.sum_singleton, hA1, hA2, hA3, hg _ _ p1 p2 hne12]
    have := key_ineq hXr (X * g (Q₁ i)) (X * g (Q₂ i))
    have e : (X : ℝ) * g (Q₁ i) * (X * g (Q₂ i)) / X = X * (g (Q₁ i) * g (Q₂ i)) := by
      field_simp
    rw [e] at this
    push_cast
    linarith
  calc (1 - 1 / (X : ℝ)) * (P2 a D).card = ∑ _i ∈ P2 a D, (1 - 1 / (X : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ P2 a D, ∑ m ∈ T i, |(A a m : ℝ) - X * g m| := Finset.sum_le_sum htriple
    _ = ∑ m ∈ (P2 a D).biUnion T, |(A a m : ℝ) - X * g m| := (Finset.sum_biUnion hdisj).symm
    _ ≤ R a g D := Finset.sum_le_sum_of_subset_of_nonneg hTsub (fun _ _ _ => abs_nonneg _)

/-- **ba:thm:sieve, conclusion.** `#P₂(D) ≤ 2R(D)`. -/
theorem sieve_wall_two (hX : 2 ≤ X) (hcop : ∀ i j, i ≠ j → Nat.Coprime (a i) (a j))
    (g : ℕ → ℝ) (hg : ∀ q₁ q₂ : ℕ, q₁.Prime → q₂.Prime → q₁ ≠ q₂ → g (q₁ * q₂) = g q₁ * g q₂)
    (D : ℕ) : ((P2 a D).card : ℝ) ≤ 2 * R a g D := by
  have h := sieve_wall a hX hcop g hg D
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have : (1 : ℝ) / 2 ≤ 1 - 1 / X := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]; nlinarith
  have hc : (0 : ℝ) ≤ (P2 a D).card := by positivity
  nlinarith

/-- **ba:thm:sieve, the ω-condition.** If `n` has `k ≥ 2` distinct prime factors and
`n² ≤ D^k`, then `n` has two distinct prime factors `q₁ < q₂` with `q₁q₂ ≤ D`. -/
theorem isP2_of_omega {n D : ℕ} (hn : n ≠ 0) (hk : 2 ≤ n.primeFactors.card)
    (hD : n ^ 2 ≤ D ^ n.primeFactors.card) : IsP2 D n := by
  classical
  set S := n.primeFactors
  set k := S.card
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  set q₁ := S.min' hne
  have hq₁ : q₁ ∈ S := S.min'_mem hne
  set S' := S.erase q₁
  have hS' : S'.card = k - 1 := Finset.card_erase_of_mem hq₁
  have hne' : S'.Nonempty := Finset.card_pos.mp (by omega)
  set q₂ := S'.min' hne'
  have hq₂ : q₂ ∈ S' := S'.min'_mem hne'
  have hq₂S : q₂ ∈ S := Finset.mem_of_mem_erase hq₂
  have hq₂ne : q₂ ≠ q₁ := Finset.ne_of_mem_erase hq₂
  have hlt : q₁ < q₂ := lt_of_le_of_ne (S.min'_le _ hq₂S) (Ne.symm hq₂ne)
  have p1 := Nat.prime_of_mem_primeFactors hq₁
  have p2 := Nat.prime_of_mem_primeFactors hq₂S
  refine ⟨q₁, q₂, p1, p2, hlt, ?_, ?_⟩
  · exact Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes p1 p2).mpr hlt.ne)
      (Nat.dvd_of_mem_primeFactors hq₁) (Nat.dvd_of_mem_primeFactors hq₂S)
  · -- `n ≥ ∏ S = q₁ ∏ S' ≥ q₁ q₂^{k-1}`, hence `(q₁q₂)^k ≤ n²`
    have hprod : q₁ * q₂ ^ (k - 1) ≤ n := by
      have h1 : q₂ ^ S'.card ≤ ∏ p ∈ S', p := Finset.pow_card_le_prod _ _ _
        (fun x hx => S'.min'_le x hx)
      have h2 : ∏ p ∈ S, p = q₁ * ∏ p ∈ S', p := (Finset.mul_prod_erase S id hq₁).symm
      have h3 : ∏ p ∈ S, p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
      rw [hS'] at h1
      calc q₁ * q₂ ^ (k - 1) ≤ q₁ * ∏ p ∈ S', p := Nat.mul_le_mul_left _ h1
        _ = ∏ p ∈ S, p := h2.symm
        _ ≤ n := h3
    have hpow : (q₁ * q₂) ^ k ≤ n ^ 2 := by
      have hq : q₁ ^ (k - 2) ≤ q₂ ^ (k - 2) := Nat.pow_le_pow_left hlt.le _
      calc (q₁ * q₂) ^ k = q₁ ^ 2 * q₂ ^ 2 * (q₁ ^ (k - 2) * q₂ ^ (k - 2)) := by
            conv_lhs => rw [show k = 2 + (k - 2) by omega]
            ring
        _ ≤ q₁ ^ 2 * q₂ ^ 2 * (q₂ ^ (k - 2) * q₂ ^ (k - 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq)
        _ = (q₁ * q₂ ^ (k - 1)) ^ 2 := by
            rw [show k - 1 = (k - 2) + 1 by omega]; ring
        _ ≤ n ^ 2 := Nat.pow_le_pow_left hprod 2
    exact (Nat.pow_le_pow_iff_left (by omega)).mp (hpow.trans hD)

end SieveWall
