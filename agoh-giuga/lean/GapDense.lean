import Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Lemma G (gap lemma) and Lemma D (dense divisors)

* `gap_lemma`: if `n` is Giuga and `q ∣ n` is prime, then
  `q < #{p ∣ n : p ≥ q} · ∏_{p ∣ n, p < q} p`; i.e. `q_{i+1} < (r - i) q₁ ⋯ q_i`.
  `gap_lemma_omega` weakens `r - i` to `ω(n)`.
  The proof is the integer form of the integrality of `s = ∑ 1/p - 1/n`: with `a` the product of the
  primes below `q` and `b = n / a`, `a b' - 1 = b (s a - a')`, the left side is positive, so
  `a b' > b`, while `b' ≤ ω(b) · b / q`.
* `dense_divisors`: if `q ≤ C · ∏_{p ∈ s, p < q} p` for every `q ∈ s` (`C ≥ 1`), then every real
  `t ∈ [1, ∏ s]` has a divisor `d ∣ ∏ s` with `t ≤ d ≤ C t`.
* `giuga_dense_divisors`: Lemma G + Lemma D, with `C = ω(n)`.
-/

namespace MathFormal.AgohGiuga

open Finset

lemma one_le_deriv_of_mem {b q : ℕ} (hq : q ∈ b.primeFactors) : 1 ≤ deriv b := by
  obtain ⟨R, hR⟩ := deriv_eq_add hq
  have := div_pos_of_mem_primeFactors hq
  omega

lemma card_le_deriv (n : ℕ) : n.primeFactors.card ≤ deriv n := by
  have : ∑ _p ∈ n.primeFactors, 1 ≤ ∑ p ∈ n.primeFactors, n / p :=
    sum_le_sum fun p hp => div_pos_of_mem_primeFactors hp
  simpa [deriv] using this

/-- **Lemma G (gap lemma).** For a Giuga number `n` and a prime `q ∣ n`,
`q < #{p ∣ n : q ≤ p} · ∏_{p ∣ n, p < q} p`. -/
theorem gap_lemma {n q : ℕ} (hG : IsGiuga n) (hq : q ∈ n.primeFactors) :
    q < (n.primeFactors.filter (q ≤ ·)).card * ∏ p ∈ n.primeFactors.filter (· < q), p := by
  have hG' := hG
  obtain ⟨h1, hnp, hsq, hcond⟩ := hG'
  have hD := (giuga_cond_iff_deriv hsq).mp hcond
  set S := n.primeFactors with hS
  set A := S.filter (· < q) with hA
  set B := S.filter (fun p => ¬ p < q) with hB
  have hBeq : S.filter (q ≤ ·) = B := filter_congr fun p _ => by simp
  rw [hBeq]
  set a := ∏ p ∈ A, p with ha
  set b := ∏ p ∈ B, p with hb
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hAp : ∀ p ∈ A, p.Prime := fun p hp => hprime p (mem_filter.mp hp).1
  have hBp : ∀ p ∈ B, p.Prime := fun p hp => hprime p (mem_filter.mp hp).1
  have hab : a * b = n := by
    rw [ha, hb, prod_filter_mul_prod_filter_not, hS, Nat.prod_primeFactors_of_squarefree hsq]
  have hpfa : a.primeFactors = A := Nat.primeFactors_prod hAp
  have hpfb : b.primeFactors = B := Nat.primeFactors_prod hBp
  have ha0 : a ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hAp p hp).ne_zero
  have hb0 : b ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hBp p hp).ne_zero
  have hqB : q ∈ B := mem_filter.mpr ⟨hq, lt_irrefl q⟩
  have hcop : Nat.Coprime a b := by
    apply Nat.coprime_of_dvd
    intro k hk hka hkb
    have h1 : k ∈ A := hpfa ▸ Nat.mem_primeFactors.mpr ⟨hk, hka, ha0⟩
    have h2 : k ∈ B := hpfb ▸ Nat.mem_primeFactors.mpr ⟨hk, hkb, hb0⟩
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hprod := deriv_mul ha0 hb0 hcop
  rw [hab] at hprod
  -- `n' - 1 = n s`
  obtain ⟨s, hs⟩ := hD
  -- `n' ≥ 2`
  have hD2 : 2 ≤ deriv n := le_trans hG.two_le_card (card_le_deriv n)
  have hqb : q ∈ b.primeFactors := hpfb ▸ hqB
  have hdb1 : 1 ≤ deriv b := one_le_deriv_of_mem hqb
  -- `a b' ≥ 2`
  have hadb : 2 ≤ a * deriv b := by
    rcases Nat.lt_or_ge a 2 with h | h
    · have ha1 : a = 1 := by omega
      have : deriv a = 0 := by rw [ha1]; exact deriv_one
      rw [this, zero_mul, zero_add] at hprod
      omega
    · nlinarith
  -- `a b' - 1 = b (s a - a')`
  have key : (a : ℤ) * deriv b - 1 = b * (s * a - deriv a) := by
    have hn : ((a * b : ℕ) : ℤ) = n := by rw [hab]
    push_cast at hn
    have hpr : (deriv n : ℤ) = deriv a * b + a * deriv b := by exact_mod_cast hprod
    rw [← hn] at hs
    linear_combination hs - hpr
  have hbpos : (0 : ℤ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb0
  have hX : (1 : ℤ) ≤ s * a - deriv a := by
    by_contra hc
    push Not at hc
    have : (a : ℤ) * deriv b - 1 ≤ 0 := by rw [key]; nlinarith
    have : (2 : ℤ) ≤ a * deriv b := by exact_mod_cast hadb
    linarith
  have hgt : (b : ℤ) < a * deriv b := by nlinarith
  have hgt' : b < a * deriv b := by exact_mod_cast hgt
  -- `b' ≤ #B · (b / q)`
  have hdb : deriv b ≤ B.card * (b / q) := by
    have : ∑ p ∈ b.primeFactors, b / p ≤ b.primeFactors.card • (b / q) :=
      sum_le_card_nsmul _ _ _ fun p hp => by
        have hqp : q ≤ p := by
          rw [hpfb] at hp
          exact not_lt.mp (mem_filter.mp hp).2
        exact Nat.div_le_div_left hqp (hBp q hqB).pos
    rw [hpfb, smul_eq_mul] at this
    unfold deriv
    rw [hpfb]
    exact this
  have hbq : q * (b / q) = b := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hqb)
  have : q * (b / q) < (B.card * a) * (b / q) := by
    calc q * (b / q) = b := hbq
      _ < a * deriv b := hgt'
      _ ≤ a * (B.card * (b / q)) := Nat.mul_le_mul_left a hdb
      _ = (B.card * a) * (b / q) := by ring
  exact Nat.lt_of_mul_lt_mul_right this

/-- **Lemma G**, with `ω(n)` in place of `r - i`. -/
theorem gap_lemma_omega {n q : ℕ} (hG : IsGiuga n) (hq : q ∈ n.primeFactors) :
    q < n.primeFactors.card * ∏ p ∈ n.primeFactors.filter (· < q), p :=
  lt_of_lt_of_le (gap_lemma hG hq) (Nat.mul_le_mul_right _ (card_filter_le _ _))

/-- **Lemma D (dense divisors).** Let `s` be a finite set of positive integers and `C ≥ 1` with
`q ≤ C · ∏_{p ∈ s, p < q} p` for every `q ∈ s`. Then every real `t` with `1 ≤ t ≤ ∏ s` has a divisor
`d ∣ ∏ s` with `t ≤ d ≤ C t`. -/
theorem dense_divisors (s : Finset ℕ) (C : ℝ) (hC : 1 ≤ C) (hpos : ∀ q ∈ s, 0 < q)
    (hgap : ∀ q ∈ s, (q : ℝ) ≤ C * ((∏ p ∈ s.filter (· < q), p : ℕ) : ℝ))
    (t : ℝ) (ht1 : 1 ≤ t) (ht : t ≤ ((∏ p ∈ s, p : ℕ) : ℝ)) :
    ∃ d, d ∣ ∏ p ∈ s, p ∧ t ≤ d ∧ (d : ℝ) ≤ C * t := by
  induction s using Finset.induction_on_max generalizing t with
  | empty =>
    refine ⟨1, one_dvd _, ?_, ?_⟩
    · simp only [prod_empty, Nat.cast_one] at ht; simpa using ht
    · simp only [Nat.cast_one]; nlinarith
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hfa : (insert a s).filter (· < a) = s := by
      rw [filter_insert, if_neg (lt_irrefl a)]
      exact filter_true_of_mem hlt
    have hfq : ∀ q ∈ s, (insert a s).filter (· < q) = s.filter (· < q) := by
      intro q hq
      rw [filter_insert, if_neg (not_lt.mpr (hlt q hq).le)]
    have ih' := ih (fun q hq => hpos q (mem_insert_of_mem hq))
      (fun q hq => by rw [← hfq q hq]; exact hgap q (mem_insert_of_mem hq))
    set N := ∏ p ∈ s, p with hN
    have ha0 : 0 < a := hpos a (mem_insert_self a s)
    have haR : (0 : ℝ) < a := by exact_mod_cast ha0
    have hga : (a : ℝ) ≤ C * N := by
      have := hgap a (mem_insert_self a s); rwa [hfa] at this
    rw [prod_insert has] at ht ⊢
    rw [Nat.cast_mul] at ht
    rcases le_or_gt t N with h1 | h1
    · obtain ⟨d, hd, h2, h3⟩ := ih' t ht1 h1
      exact ⟨d, dvd_mul_of_dvd_right hd a, h2, h3⟩
    rcases le_or_gt t a with h2 | h2
    · refine ⟨a, dvd_mul_right a N, h2, ?_⟩
      nlinarith
    · have hta1 : 1 ≤ t / a := by rw [le_div_iff₀ haR]; linarith
      have htaN : t / a ≤ N := by rw [div_le_iff₀ haR]; linarith
      obtain ⟨d, hd, h3, h4⟩ := ih' (t / a) hta1 htaN
      refine ⟨a * d, mul_dvd_mul_left a hd, ?_, ?_⟩
      · push_cast
        rw [div_le_iff₀ haR] at h3; linarith
      · push_cast
        have : (d : ℝ) * a ≤ C * (t / a) * a := mul_le_mul_of_nonneg_right h4 haR.le
        rw [mul_assoc, div_mul_cancel₀ t haR.ne'] at this
        linarith

/-- **Lemma G + Lemma D.** Every `t ∈ [1, n]` has a divisor `d ∣ n` of a Giuga number `n` with
`t ≤ d ≤ ω(n) t`. -/
theorem giuga_dense_divisors {n : ℕ} (hG : IsGiuga n) (t : ℝ) (ht1 : 1 ≤ t) (ht : t ≤ n) :
    ∃ d, d ∣ n ∧ t ≤ d ∧ (d : ℝ) ≤ n.primeFactors.card * t := by
  have hprod := Nat.prod_primeFactors_of_squarefree hG.2.2.1
  have hC : (1 : ℝ) ≤ n.primeFactors.card := by
    have := hG.two_le_card
    exact_mod_cast (by omega : 1 ≤ n.primeFactors.card)
  have := dense_divisors n.primeFactors (n.primeFactors.card) hC
    (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
    (fun q hq => by exact_mod_cast (gap_lemma_omega hG hq).le) t ht1 (by rw [hprod]; exact ht)
  rwa [hprod] at this

end MathFormal.AgohGiuga
