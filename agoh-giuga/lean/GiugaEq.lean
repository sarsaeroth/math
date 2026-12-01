import ModFour
import Mathlib.Data.Nat.Prime.Basic

/-!
# From the Giuga divisibility condition to the Giuga equation

For a finite set `s` of primes with `n = ∏ s`, the Giuga condition `p ∣ n/p - 1` for every `p ∈ s`
gives `∑_{p ∈ s} n/p = m * n + 1` for some `m`.
Here the cofactor `n/p` is written as `∏ q ∈ s.erase p, q`.

Corollary `odd_giuga_card_mod_four`: an odd squarefree Giuga number has `ω(n) ≡ m + 1 (mod 4)`.
-/

namespace MathFormal.AgohGiuga

open Finset

theorem giuga_eq (s : Finset ℕ) (hs : s.Nonempty) (hp : ∀ p ∈ s, p.Prime)
    (hG : ∀ p ∈ s, p ∣ (∏ q ∈ s.erase p, q) - 1) :
    ∃ m, ∑ p ∈ s, ∏ q ∈ s.erase p, q = m * ∏ p ∈ s, p + 1 := by
  have cpos : ∀ p ∈ s, 1 ≤ ∏ q ∈ s.erase p, q := fun p _ =>
    Nat.one_le_iff_ne_zero.mpr
      (prod_ne_zero_iff.mpr fun q hq => (hp q (mem_of_mem_erase hq)).ne_zero)
  have hdiv : ∀ p ∈ s, p ∣ (∑ p ∈ s, ∏ q ∈ s.erase p, q) - 1 := by
    intro p hps
    rw [← add_sum_erase s (fun p => ∏ q ∈ s.erase p, q) hps]
    have h1 : p ∣ ∑ r ∈ s.erase p, ∏ q ∈ s.erase r, q :=
      dvd_sum fun r hr =>
        dvd_prod_of_mem (fun q => q) (mem_erase.mpr ⟨(ne_of_mem_erase hr).symm, hps⟩)
    have h2 := cpos p hps
    have : (∏ q ∈ s.erase p, q) + (∑ r ∈ s.erase p, ∏ q ∈ s.erase r, q) - 1
        = ((∏ q ∈ s.erase p, q) - 1) + ∑ r ∈ s.erase p, ∏ q ∈ s.erase r, q := by omega
    rw [this]
    exact dvd_add (hG p hps) h1
  obtain ⟨m, hm⟩ := Finset.prod_primes_dvd _ (fun a ha => (hp a ha).prime) hdiv
  refine ⟨m, ?_⟩
  obtain ⟨p, hps⟩ := hs
  have hge : 1 ≤ ∑ p ∈ s, ∏ q ∈ s.erase p, q :=
    le_trans (cpos p hps)
      (single_le_sum (f := fun p => ∏ q ∈ s.erase p, q) (fun _ _ => Nat.zero_le _) hps)
  rw [mul_comm] at hm
  omega

/-- An odd squarefree Giuga number `n = ∏ s` (with `∑ 1/p - 1/n = m`) has `#s ≡ m + 1 (mod 4)`. -/
theorem odd_giuga_card_mod_four (s : Finset ℕ) (hs : s.Nonempty) (hp : ∀ p ∈ s, p.Prime)
    (hodd : ∀ p ∈ s, Odd p) (hG : ∀ p ∈ s, p ∣ (∏ q ∈ s.erase p, q) - 1) :
    ∃ m, ∑ p ∈ s, ∏ q ∈ s.erase p, q = m * ∏ p ∈ s, p + 1 ∧ #s % 4 = (m + 1) % 4 := by
  obtain ⟨m, hm⟩ := giuga_eq s hs hp hG
  exact ⟨m, hm, card_mod_four s hodd m hm⟩

end MathFormal.AgohGiuga
