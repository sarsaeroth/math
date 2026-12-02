import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A mod-4 constraint on the number of prime factors of an odd Giuga number

For a squarefree odd `n` with prime set `s`, the Giuga condition (`p ∣ n/p - 1` for all `p ∣ n`)
is equivalent to `∑_{p ∈ s} n/p = m * n + 1` for some natural `m`
(equivalently `∑ 1/p - 1/n = m`).

Main result (`card_mod_four`): for ANY finite set `s` of odd naturals,
`∑_{p ∈ s} ∏_{q ∈ s.erase p} q = m * ∏ s + 1` forces `#s ≡ m + 1 (mod 4)`.

Consequence: an odd Giuga number with fewer than ~1000 prime factors has `m = 1`
(the reciprocal sum of the primes is below 2), hence `ω(n) ≡ 2 (mod 4)`. Together with an exhaustive
search excluding `ω(n) = 10`, and the reciprocal-sum bound `ω(n) ≥ 9`, this gives `ω(n) ≥ 14`.
-/

namespace MathFormal.AgohGiuga

open Finset

lemma four_eq_zero : (4 : ZMod 4) = 0 := rfl

lemma odd_sq_zmod4 {y : ℕ} (hy : Odd y) : (y : ZMod 4) * y = 1 := by
  obtain ⟨b, rfl⟩ := hy
  push_cast
  linear_combination ((b : ZMod 4) * b + b) * four_eq_zero

lemma odd_key_zmod4 {x y : ℕ} (hx : Odd x) (hy : Odd y) :
    ((x : ZMod 4) - 1) * (1 - (y : ZMod 4)) = 0 := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  push_cast
  linear_combination (-(a : ZMod 4) * b) * four_eq_zero

lemma odd_prod_of_odd (s : Finset ℕ) (h : ∀ x ∈ s, Odd x) : Odd (∏ x ∈ s, x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [prod_insert hxs]
    exact (h x (mem_insert_self x s)).mul (ih fun y hy => h y (mem_insert_of_mem hy))

/-- For odd naturals, `∑ x - ∏ x ≡ #s - 1 (mod 4)`. -/
lemma sum_sub_prod_zmod4 (s : Finset ℕ) (h : ∀ x ∈ s, Odd x) :
    (∑ x ∈ s, (x : ZMod 4)) - ∏ x ∈ s, (x : ZMod 4) = (#s : ZMod 4) - 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    have hs : ∀ y ∈ s, Odd y := fun y hy => h y (mem_insert_of_mem hy)
    have ih := ih hs
    have key := odd_key_zmod4 (h x (mem_insert_self x s)) (odd_prod_of_odd s hs)
    rw [sum_insert hxs, prod_insert hxs, card_insert_of_notMem hxs]
    push_cast at key ⊢
    linear_combination ih + key

theorem card_mod_four (s : Finset ℕ) (hodd : ∀ p ∈ s, Odd p) (m : ℕ)
    (h : ∑ p ∈ s, ∏ q ∈ s.erase p, q = m * ∏ p ∈ s, p + 1) :
    #s % 4 = (m + 1) % 4 := by
  set U : ZMod 4 := ∏ p ∈ s, (p : ZMod 4) with hU
  have hUodd : U * U = 1 := by
    have := odd_sq_zmod4 (odd_prod_of_odd s hodd)
    push_cast at this
    exact this
  -- each cofactor equals U * p mod 4
  have hco : ∀ p ∈ s, (∏ q ∈ s.erase p, (q : ZMod 4)) = U * p := by
    intro p hp
    have h1 : (p : ZMod 4) * ∏ q ∈ s.erase p, (q : ZMod 4) = U :=
      mul_prod_erase s (fun q => (q : ZMod 4)) hp
    have h2 := odd_sq_zmod4 (hodd p hp)
    linear_combination (p : ZMod 4) * h1 - (∏ q ∈ s.erase p, (q : ZMod 4)) * h2
  have hz : ((∑ p ∈ s, ∏ q ∈ s.erase p, q : ℕ) : ZMod 4) = ((m * ∏ p ∈ s, p + 1 : ℕ) : ZMod 4) := by
    rw [h]
  push_cast at hz
  rw [sum_congr rfl hco, ← mul_sum] at hz
  -- hz : U * ∑ p = m * U + 1
  have hsum := sum_sub_prod_zmod4 s hodd
  rw [← hU] at hsum
  have hfin : ((#s : ℕ) : ZMod 4) = ((m + 1 : ℕ) : ZMod 4) := by
    push_cast
    linear_combination U * hz - hsum + (m - (∑ p ∈ s, (p : ZMod 4))) * hUodd
  exact (ZMod.natCast_eq_natCast_iff' _ _ 4).mp hfin

end MathFormal.AgohGiuga
