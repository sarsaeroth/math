import GapDense
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Lehmer numbers: the algebraic core of `lehmer.md`

A *Lehmer number* is a composite `n` with `φ(n) ∣ n - 1`.

* Basic facts (`lehmer.md` §2): `IsLehmer.coprime_totient` (`gcd(n, φ n) = 1`),
  `IsLehmer.squarefree`, `IsLehmer.odd`, `IsLehmer.not_dvd_sub_one` (`p ∤ q - 1` for primes
  `p, q ∣ n`), `IsLehmer.coprime_totient_of_dvd` (`gcd(d, φ d) = 1` for `d ∣ n`).
* `rL d` is the least residue of `d⁻¹ mod φ(d)`; `rL_spec`, `rL_lt`, `eq_rL_of_modEq`.
* Lemma 1_L: `IsLehmer.mul_div_modEq` (`d · (n/d) ≡ 1 mod φ d`), `IsLehmer.div_modEq_rL`,
  `IsLehmer.div_eq_rL`,
  `IsLehmer.eq_mul_rL` (`n < d φ(d) ⇒ n = d · r_L(d)`).
* Lemma 2 over `ℤ` with arbitrary `m`: `lemma2_identity` (`fyk - 1 = (y-1)(jy+1)`) and
  `lemma2_dvd_iff`; the totient form `lemma2_totient_dvd_iff`; Lemma 2(d) `IsLehmer.exists_j`.
* Residues of `j`: `lemma2_j_modEq_f`, `lemma2_j_modEq_m`, `lemma2_j_unique`
  (`j ≡ j' mod f m` when `gcd(f, m) = 1`).
* Lemma G_L (Pomerance): `IsLehmer.gap_lemma` (`q_{i+1} ≤ (K - i)(q₁⋯q_i + 1)`),
  `IsLehmer.gap_lemma_two_mul` (`q_{i+1} ≤ 2K q₁⋯q_i`), `IsLehmer.largest_prime_sq_le`
  (`P(n)(P(n) - 1) ≤ n`); dense divisors `IsLehmer.dense_divisors` and Corollary D_L
  `IsLehmer.dense_divisors_div_max`.
-/

namespace MathFormal.AgohGiuga

open Finset

/-- A Lehmer number: a composite `n` with `φ(n) ∣ n - 1`. -/
def IsLehmer (n : ℕ) : Prop := 1 < n ∧ ¬ n.Prime ∧ Nat.totient n ∣ n - 1

/-- `rL d` is the least residue of `d⁻¹` modulo `φ(d)`. -/
def rL (d : ℕ) : ℕ := ((d : ZMod (Nat.totient d))⁻¹).val

/-! ## Basic facts -/

namespace IsLehmer

variable {n : ℕ}

/-- `gcd(n, φ(n)) = 1`: a common divisor divides both `n` and `n - 1`. -/
theorem coprime_totient (hL : IsLehmer n) : Nat.Coprime n (Nat.totient n) := by
  obtain ⟨h1, -, hd⟩ := hL
  have h := Nat.dvd_sub (Nat.gcd_dvd_left n (Nat.totient n))
    ((Nat.gcd_dvd_right n _).trans hd)
  rwa [show n - (n - 1) = 1 by omega, Nat.dvd_one] at h

/-- No integer `p > 1` divides both `n` and `φ(n)`. -/
lemma not_dvd_both (hL : IsLehmer n) {p : ℕ} (hp : 1 < p) (h1 : p ∣ n)
    (h2 : p ∣ Nat.totient n) : False := by
  have := Nat.dvd_gcd h1 h2
  rw [hL.coprime_totient.gcd_eq_one, Nat.dvd_one] at this
  omega

/-- `gcd(d, φ(d)) = 1` for every divisor `d` of a Lehmer number. -/
theorem coprime_totient_of_dvd (hL : IsLehmer n) {d : ℕ} (hd : d ∣ n) :
    Nat.Coprime d (Nat.totient d) :=
  (hL.coprime_totient.coprime_dvd_left hd).coprime_dvd_right (Nat.totient_dvd_of_dvd hd)

/-- A Lehmer number is squarefree. -/
theorem squarefree (hL : IsLehmer n) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hφ : p ∣ Nat.totient (p * p) := by
    rw [show p * p = p ^ 2 by ring, Nat.totient_prime_pow hp two_pos, show 2 - 1 = 1 from rfl,
      pow_one]
    exact Nat.dvd_mul_right p (p - 1)
  have hpn : p ∣ n := Nat.dvd_trans (Nat.dvd_mul_right p p) hpp
  exact hL.not_dvd_both hp.one_lt hpn
    (hφ.trans (Nat.totient_dvd_of_dvd hpp))

/-- A Lehmer number is odd. -/
theorem odd (hL : IsLehmer n) : Odd n := by
  rw [Nat.odd_iff]
  by_contra h
  have h2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
  have hn2 : 2 < n := by
    by_contra h'
    have hn : n = 2 := by have := hL.1; omega
    exact hL.2.1 (hn ▸ Nat.prime_two)
  exact hL.not_dvd_both one_lt_two h2 (even_iff_two_dvd.mp (Nat.totient_even hn2))

/-- If `p, q ∣ n` are primes then `p ∤ q - 1`. -/
theorem not_dvd_sub_one (hL : IsLehmer n) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpn : p ∣ n) (hqn : q ∣ n) : ¬ p ∣ q - 1 := by
  intro h
  rw [← Nat.totient_prime hq] at h
  exact hL.not_dvd_both hp.one_lt hpn (h.trans (Nat.totient_dvd_of_dvd hqn))

end IsLehmer

/-! ## `r_L` and Lemma 1_L -/

lemma pos_of_coprime_totient {d : ℕ} (hd : Nat.Coprime d (Nat.totient d)) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h; simp at hd
  · exact h

lemma totient_neZero {d : ℕ} (hd : Nat.Coprime d (Nat.totient d)) : NeZero (Nat.totient d) :=
  ⟨(Nat.totient_pos.mpr (pos_of_coprime_totient hd)).ne'⟩

/-- `d · r_L(d) ≡ 1 (mod φ(d))`. -/
theorem rL_spec {d : ℕ} (hd : Nat.Coprime d (Nat.totient d)) :
    d * rL d ≡ 1 [MOD Nat.totient d] := by
  have := totient_neZero hd
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [rL, ZMod.natCast_zmod_val]
  exact ZMod.coe_mul_inv_eq_one d hd

/-- `r_L(d) < φ(d)`. -/
theorem rL_lt {d : ℕ} (hd : Nat.Coprime d (Nat.totient d)) : rL d < Nat.totient d := by
  have := totient_neZero hd
  exact ZMod.val_lt _

/-- Uniqueness: the only `k < φ(d)` with `d k ≡ 1 (mod φ(d))` is `r_L(d)`. -/
theorem eq_rL_of_modEq {d k : ℕ} (hd : Nat.Coprime d (Nat.totient d)) (hk : k < Nat.totient d)
    (h : d * k ≡ 1 [MOD Nat.totient d]) : k = rL d := by
  rw [← ZMod.natCast_eq_natCast_iff] at h
  push_cast at h
  have hinv : ((d : ZMod (Nat.totient d)))⁻¹ * d = 1 := by
    rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one d hd
  have hk' : (k : ZMod (Nat.totient d)) = (d : ZMod (Nat.totient d))⁻¹ := by
    calc (k : ZMod (Nat.totient d)) = ((d : ZMod (Nat.totient d))⁻¹ * d) * k := by
          rw [hinv, one_mul]
      _ = (d : ZMod (Nat.totient d))⁻¹ * (d * k) := by ring
      _ = _ := by rw [h, mul_one]
  rw [rL, ← hk', ZMod.val_cast_of_lt hk]

namespace IsLehmer

variable {n : ℕ}

/-- **Lemma 1_L.** If `d ∣ n` then `d · (n/d) ≡ 1 (mod φ(d))`. -/
theorem mul_div_modEq (hL : IsLehmer n) {d : ℕ} (hd : d ∣ n) :
    d * (n / d) ≡ 1 [MOD Nat.totient d] := by
  rw [Nat.mul_div_cancel' hd]
  have h1 : 1 ≤ n := by have := hL.1; omega
  exact ((Nat.modEq_iff_dvd' h1).mpr ((Nat.totient_dvd_of_dvd hd).trans hL.2.2)).symm

/-- **Lemma 1_L.** If `d ∣ n` then `n/d ≡ r_L(d) (mod φ(d))`. -/
theorem div_modEq_rL (hL : IsLehmer n) {d : ℕ} (hd : d ∣ n) :
    n / d ≡ rL d [MOD Nat.totient d] := by
  have hc := hL.coprime_totient_of_dvd hd
  have := totient_neZero hc
  have h1 := hL.mul_div_modEq hd
  rw [← ZMod.natCast_eq_natCast_iff] at h1 ⊢
  simp only [Nat.cast_mul, Nat.cast_one] at h1
  rw [rL, ZMod.natCast_zmod_val]
  have hinv : ((d : ZMod (Nat.totient d)))⁻¹ * d = 1 := by
    rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one d hc
  calc ((n / d : ℕ) : ZMod (Nat.totient d))
      = ((d : ZMod (Nat.totient d))⁻¹ * d) * ((n / d : ℕ) : ZMod (Nat.totient d)) := by
        rw [hinv, one_mul]
    _ = (d : ZMod (Nat.totient d))⁻¹ * (d * ((n / d : ℕ) : ZMod (Nat.totient d))) := by ring
    _ = _ := by rw [h1, mul_one]

/-- **Lemma 1_L.** If `d ∣ n` and `n/d < φ(d)` then `n/d = r_L(d)`. -/
theorem div_eq_rL (hL : IsLehmer n) {d : ℕ} (hd : d ∣ n) (hlt : n / d < Nat.totient d) :
    n / d = rL d :=
  eq_rL_of_modEq (hL.coprime_totient_of_dvd hd) hlt (hL.mul_div_modEq hd)

/-- **Lemma 1_L.** If `d ∣ n` and `n < d · φ(d)` then `n = d · r_L(d)`. -/
theorem eq_mul_rL (hL : IsLehmer n) {d : ℕ} (hd : d ∣ n) (hlt : n < d * Nat.totient d) :
    n = d * rL d := by
  have hn : d * (n / d) = n := Nat.mul_div_cancel' hd
  have hk : n / d < Nat.totient d := by
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    rw [hn]; exact hlt
  rw [← hL.div_eq_rL hd hk, hn]

end IsLehmer

/-! ## Lemma 2 (the `j`-variable) -/

/-- **Lemma 2, identity.** If `fk - 1 = j(y - 1)` then `fyk - 1 = (y - 1)(jy + 1)`. -/
theorem lemma2_identity {f k y j : ℤ} (h : f * k - 1 = j * (y - 1)) :
    f * y * k - 1 = (y - 1) * (j * y + 1) := by
  linear_combination y * h

/-- **Lemma 2(a)**, for arbitrary integers `f, k, y, m` (no coprimality, no totient):
`m (y - 1) ∣ f y k - 1 ⟺ ∃ j, f k - 1 = j (y - 1) ∧ m ∣ j y + 1`. -/
theorem lemma2_dvd_iff (f k y m : ℤ) :
    m * (y - 1) ∣ f * y * k - 1 ↔ ∃ j, f * k - 1 = j * (y - 1) ∧ m ∣ j * y + 1 := by
  constructor
  · intro h
    by_cases hy : y - 1 = 0
    · have hy1 : y = 1 := by linarith
      subst hy1
      rw [hy, mul_zero, zero_dvd_iff] at h
      exact ⟨-1, by linear_combination h, by simp⟩
    · obtain ⟨c, hc⟩ := (dvd_mul_left (y - 1) m).trans h
      have hj : f * k - 1 = (c - f * k) * (y - 1) := by linear_combination hc
      refine ⟨c - f * k, hj, ?_⟩
      rw [lemma2_identity hj, mul_comm m] at h
      exact (mul_dvd_mul_iff_left hy).mp h
  · rintro ⟨j, hj, hm⟩
    rw [lemma2_identity hj, mul_comm m]
    exact mul_dvd_mul_left _ hm

/-- `φ(f y) = φ(f) (y - 1)` for a prime `y ∤ f`. -/
theorem totient_mul_prime {f y : ℕ} (hy : y.Prime) (hyf : ¬ y ∣ f) :
    Nat.totient (f * y) = Nat.totient f * (y - 1) := by
  rw [Nat.totient_mul (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hy).mpr hyf)),
    Nat.totient_prime hy]

/-- **Lemma 2(a)**, totient form: for a prime `y ∤ f`,
`φ(f y) ∣ f y k - 1 ⟺ ∃ j, f k - 1 = j (y - 1) ∧ φ(f) ∣ j y + 1`. -/
theorem lemma2_totient_dvd_iff {f y : ℕ} (k : ℤ) (hy : y.Prime) (hyf : ¬ y ∣ f) :
    ((Nat.totient (f * y) : ℕ) : ℤ) ∣ f * y * k - 1 ↔
      ∃ j : ℤ, (f : ℤ) * k - 1 = j * (y - 1) ∧ (Nat.totient f : ℤ) ∣ j * y + 1 := by
  rw [totient_mul_prime hy hyf, Nat.cast_mul, Nat.cast_sub hy.one_le, Nat.cast_one]
  exact lemma2_dvd_iff f k y _

/-- **Lemma 2(d).** If `n` is Lehmer, `y ∤ f` is prime and `f y ∣ n`, then with `k = n/(f y)`
there is `j` with `f k - 1 = j (y - 1)` and `φ(f) ∣ j y + 1`. -/
theorem IsLehmer.exists_j {n f y : ℕ} (hL : IsLehmer n) (hy : y.Prime) (hyf : ¬ y ∣ f)
    (hd : f * y ∣ n) :
    ∃ j : ℤ, (f : ℤ) * (n / (f * y) : ℕ) - 1 = j * (y - 1) ∧
      (Nat.totient f : ℤ) ∣ j * y + 1 := by
  have h := (Nat.modEq_iff_dvd.mp (hL.mul_div_modEq hd).symm)
  simp only [Nat.cast_mul, Nat.cast_one] at h
  exact (lemma2_totient_dvd_iff _ hy hyf).mp h

/-! ## Residues of `j` -/

/-- `j (y - 1) ≡ -1 (mod f)`. -/
theorem lemma2_j_modEq_f {f k y j : ℤ} (h : f * k - 1 = j * (y - 1)) :
    j * (y - 1) ≡ -1 [ZMOD f] :=
  Int.modEq_iff_dvd.mpr ⟨-k, by linear_combination h⟩

/-- `j y ≡ -1 (mod m)`. -/
theorem lemma2_j_modEq_m {m y j : ℤ} (h : m ∣ j * y + 1) : j * y ≡ -1 [ZMOD m] := by
  obtain ⟨c, hc⟩ := h
  exact Int.modEq_iff_dvd.mpr ⟨-c, by linear_combination -hc⟩

/-- **Uniqueness of `j` mod `f m`.** If `gcd(f, m) = 1` and `j, j'` both satisfy the conditions of
Lemma 2 for the same `y` (with possibly different `k, k'`), then `j ≡ j' (mod f m)`. The
coprimality `gcd(f, y - 1) = gcd(m, y) = 1` needed to cancel is forced by the conditions. -/
theorem lemma2_j_unique {f m y j j' k k' : ℤ} (hfm : IsCoprime f m)
    (h : f * k - 1 = j * (y - 1)) (hm : m ∣ j * y + 1)
    (h' : f * k' - 1 = j' * (y - 1)) (hm' : m ∣ j' * y + 1) : j ≡ j' [ZMOD f * m] := by
  have cf : IsCoprime f (y - 1) := ⟨k, -j, by linear_combination h⟩
  have cm : IsCoprime m y := by
    obtain ⟨c, hc⟩ := hm
    exact ⟨c, -j, by linear_combination -hc⟩
  have hf : f ∣ (j' - j) * (y - 1) := ⟨k' - k, by linear_combination h - h'⟩
  have hmy : m ∣ (j' - j) * y := by
    have : (j' - j) * y = (j' * y + 1) - (j * y + 1) := by ring
    rw [this]; exact dvd_sub hm' hm
  exact Int.modEq_iff_dvd.mpr
    (hfm.mul_dvd (cf.dvd_of_dvd_mul_right hf) (cm.dvd_of_dvd_mul_right hmy))

/-- Uniqueness of `j` for a Lehmer number: if `f ∣ n` then `gcd(f, φ f) = 1`, so the class of
`j` mod `f φ(f)` is determined by `y`. -/
theorem IsLehmer.j_unique {n f : ℕ} (hL : IsLehmer n) (hf : f ∣ n) {y j j' k k' : ℤ}
    (h : (f : ℤ) * k - 1 = j * (y - 1)) (hm : (Nat.totient f : ℤ) ∣ j * y + 1)
    (h' : (f : ℤ) * k' - 1 = j' * (y - 1)) (hm' : (Nat.totient f : ℤ) ∣ j' * y + 1) :
    j ≡ j' [ZMOD f * Nat.totient f] :=
  lemma2_j_unique (Nat.isCoprime_iff_coprime.mpr (hL.coprime_totient_of_dvd hf)) h hm h' hm'

/-! ## Lemma G_L (Pomerance's gap lemma) and dense divisors -/

/-- `(∏ (1 + a i)) (1 - ∑ a i) ≤ 1` for `a ≥ 0`. -/
lemma prod_one_add_mul_one_sub_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) : (∏ i ∈ s, (1 + a i)) * (1 - ∑ i ∈ s, a i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [prod_insert hx, sum_insert hx]
    have hP : 0 ≤ ∏ i ∈ s, (1 + a i) :=
      prod_nonneg fun i hi => by linarith [ha i (mem_insert_of_mem hi)]
    have hS : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i hi => ha i (mem_insert_of_mem hi)
    have hax := ha x (mem_insert_self x s)
    have ih' := ih fun i hi => ha i (mem_insert_of_mem hi)
    nlinarith [mul_nonneg hP (mul_nonneg hax hax), mul_nonneg hP (mul_nonneg hax hS)]

/-- If every prime factor `p` of `N ≥ 1` satisfies `ω(N) (m + 1) < p`, then
`m N ≤ (m + 1) φ(N)`, i.e. `N/φ(N) ≤ 1 + 1/m`. -/
theorem mul_le_succ_mul_totient {N m : ℕ}
    (hp : ∀ p ∈ N.primeFactors, N.primeFactors.card * (m + 1) < p) :
    m * N ≤ (m + 1) * Nat.totient N := by
  set P := N.primeFactors with hP
  set s := P.card with hs
  have hp1 : ∀ p ∈ P, (1 : ℝ) < p := fun p hp' => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp').one_lt
  set a : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1) with ha
  have ha0 : ∀ p ∈ P, 0 ≤ a p := fun p hp' => by
    have := hp1 p hp'; simp only [ha]; positivity
  -- `∑ a ≤ 1/(m+1)`
  have hsum : ∑ p ∈ P, a p ≤ 1 / ((m : ℝ) + 1) := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [hs, Finset.card_eq_zero] at h0
      rw [h0, sum_empty]; positivity
    · have hb : ∀ p ∈ P, a p ≤ 1 / ((s : ℝ) * ((m : ℝ) + 1)) := fun p hp' => by
        have h := hp p hp'
        have h' : (s : ℝ) * ((m : ℝ) + 1) + 1 ≤ p := by exact_mod_cast h
        have hs0 : (0 : ℝ) < s := by exact_mod_cast h0
        simp only [ha]
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      calc ∑ p ∈ P, a p ≤ s • (1 / ((s : ℝ) * ((m : ℝ) + 1))) := sum_le_card_nsmul _ _ _ hb
        _ = 1 / ((m : ℝ) + 1) := by
          rw [nsmul_eq_mul]
          have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
          field_simp
  -- `N = φ(N) ∏ (1 + a p)`
  have hprod := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors N)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod] at hprod
  have hsub : ∏ p ∈ P, (((p - 1 : ℕ) : ℝ)) = ∏ p ∈ P, ((p : ℝ) - 1) :=
    prod_congr rfl fun p hp' => by
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp').one_le, Nat.cast_one]
  have hsplit : ∏ p ∈ P, (p : ℝ) = (∏ p ∈ P, ((p : ℝ) - 1)) * ∏ p ∈ P, (1 + a p) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp' => ?_
    have : (p : ℝ) - 1 ≠ 0 := by linarith [hp1 p hp']
    simp only [ha]; field_simp; ring
  have hpos : 0 < ∏ p ∈ P, ((p : ℝ) - 1) := prod_pos fun p hp' => by linarith [hp1 p hp']
  rw [hsub, hsplit] at hprod
  have hN' : (Nat.totient N : ℝ) * ∏ p ∈ P, (1 + a p) = N := by
    have : (Nat.totient N : ℝ) * (∏ p ∈ P, (1 + a p)) * ∏ p ∈ P, ((p : ℝ) - 1) =
        (N : ℝ) * ∏ p ∈ P, ((p : ℝ) - 1) := by rw [← hprod]; ring
    exact mul_right_cancel₀ hpos.ne' (by linarith [this])
  have hkey := prod_one_add_mul_one_sub_sum_le P a ha0
  have hQ : 0 ≤ ∏ p ∈ P, (1 + a p) := prod_nonneg fun p hp' => by linarith [ha0 p hp']
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  -- `∏(1 + a) · m ≤ m + 1`
  have hQm : (∏ p ∈ P, (1 + a p)) * m ≤ (m : ℝ) + 1 := by
    have h1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 - ∑ p ∈ P, a p := by
      have : (m : ℝ) / ((m : ℝ) + 1) = 1 - 1 / ((m : ℝ) + 1) := by field_simp; ring
      rw [this]; linarith
    have h2 : (∏ p ∈ P, (1 + a p)) * ((m : ℝ) / ((m : ℝ) + 1)) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left h1 hQ) hkey
    rw [mul_div_assoc', div_le_iff₀ hm1, one_mul] at h2
    exact h2
  have hφ0 : (0 : ℝ) ≤ Nat.totient N := Nat.cast_nonneg _
  have : (m : ℝ) * N ≤ ((m : ℝ) + 1) * Nat.totient N := by
    rw [← hN']
    nlinarith [mul_le_mul_of_nonneg_left hQm hφ0]
  exact_mod_cast this

namespace IsLehmer

variable {n : ℕ}

/-- **Lemma G_L(ii)** (Pomerance 1977). For a Lehmer number `n` and a prime `q ∣ n`,
`q ≤ #{p ∣ n : q ≤ p} · (∏_{p ∣ n, p < q} p + 1)`, i.e. `q_{i+1} - 1 < (K - i)(q₁⋯q_i + 1)`. -/
theorem gap_lemma (hL : IsLehmer n) {q : ℕ} (hq : q ∈ n.primeFactors) :
    q ≤ (n.primeFactors.filter (q ≤ ·)).card * (∏ p ∈ n.primeFactors.filter (· < q), p + 1) := by
  have hsq := hL.squarefree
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
  have hφ : Nat.totient n = Nat.totient a * Nat.totient b := by
    rw [← hab, Nat.totient_mul hcop]
  obtain ⟨k, hk⟩ := hL.2.2
  have hn1 : 1 < n := hL.1
  have hb2 : 2 ≤ b := le_trans (hBp q hqB).two_le
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) (Nat.dvd_of_mem_primeFactors (hpfb ▸ hqB)))
  have hφb : Nat.totient b + 1 ≤ b := Nat.totient_lt b (by omega)
  -- `k φ(a) ≥ a + 1` (Lemma G_L(i))
  have hka : a + 1 ≤ Nat.totient a * k := by
    by_contra hc
    push Not at hc
    have hc' : Nat.totient a * k ≤ a := by omega
    have e1 : n - 1 = (Nat.totient a * k) * Nat.totient b := by rw [hk, hφ]; ring
    have e2 : (Nat.totient a * k) * Nat.totient b ≤ a * Nat.totient b :=
      Nat.mul_le_mul_right _ hc'
    have e3 : a * (Nat.totient b + 1) ≤ a * b := Nat.mul_le_mul_left a hφb
    rw [mul_add, mul_one, hab] at e3
    have ha1 : a = 1 := by have := Nat.pos_of_ne_zero ha0; omega
    rw [ha1, Nat.totient_one, one_mul] at hc'
    rcases Nat.lt_or_ge k 1 with hk0 | hk1
    · have : k = 0 := by omega
      rw [this, mul_zero] at hk; omega
    · have : k = 1 := by omega
      rw [this, mul_one] at hk
      exact hL.2.1 ((Nat.totient_eq_iff_prime (by omega)).mp hk.symm)
  by_contra hcon
  push Not at hcon
  have hall : ∀ p ∈ b.primeFactors, b.primeFactors.card * (a + 1) < p := by
    intro p hp
    rw [hpfb] at hp ⊢
    exact lt_of_lt_of_le hcon (not_lt.mp (mem_filter.mp hp).2)
  have hkey := mul_le_succ_mul_totient hall
  -- `(a + 1) φ(b) ≤ k φ(a) φ(b) = n - 1 < n = a b ≤ (a + 1) φ(b)`
  have e1 : (a + 1) * Nat.totient b ≤ (Nat.totient a * k) * Nat.totient b :=
    Nat.mul_le_mul_right _ hka
  have e2 : (Nat.totient a * k) * Nat.totient b = n - 1 := by rw [hk, hφ]; ring
  rw [hab] at hkey
  omega

/-- **Lemma G_L(ii)**, weak form: `q_{i+1} ≤ 2K · q₁⋯q_i` with `K = ω(n)`. -/
theorem gap_lemma_two_mul (hL : IsLehmer n) {q : ℕ} (hq : q ∈ n.primeFactors) :
    q ≤ 2 * n.primeFactors.card * ∏ p ∈ n.primeFactors.filter (· < q), p := by
  have h := hL.gap_lemma hq
  set m := ∏ p ∈ n.primeFactors.filter (· < q), p
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun p hp =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero)
  have hc : (n.primeFactors.filter (q ≤ ·)).card ≤ n.primeFactors.card := card_filter_le _ _
  calc q ≤ (n.primeFactors.filter (q ≤ ·)).card * (m + 1) := h
    _ ≤ n.primeFactors.card * (m + m) := Nat.mul_le_mul hc (by omega)
    _ = 2 * n.primeFactors.card * m := by ring

/-- **Lemma G_L(iii)**: the largest prime `q` of a Lehmer number satisfies `q (q - 1) ≤ n`,
so `P(n) < √n + 1`. -/
theorem largest_prime_sq_le (hL : IsLehmer n) {q : ℕ} (hq : q ∈ n.primeFactors)
    (hmax : ∀ p ∈ n.primeFactors, p ≤ q) : q * (q - 1) ≤ n := by
  have h := hL.gap_lemma hq
  have h1 : n.primeFactors.filter (q ≤ ·) = {q} := by
    ext p
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hp, hqp⟩; exact le_antisymm (hmax p hp) hqp
    · rintro rfl; exact ⟨hq, le_refl _⟩
  have h2 : n.primeFactors.filter (· < q) = n.primeFactors.erase q := by
    ext p
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hp, hpq⟩; exact ⟨hpq.ne, hp⟩
    · rintro ⟨hpq, hp⟩; exact ⟨hp, lt_of_le_of_ne (hmax p hp) hpq⟩
  have h3 : q * ∏ p ∈ n.primeFactors.erase q, p = n := by
    rw [mul_prod_erase _ (fun p => p) hq, Nat.prod_primeFactors_of_squarefree hL.squarefree]
  rw [h1, h2, card_singleton, one_mul] at h
  calc q * (q - 1) ≤ q * ∏ p ∈ n.primeFactors.erase q, p := Nat.mul_le_mul_left q (by omega)
    _ = n := h3

/-- **Dense divisors** (Lemma G_L + Lemma D): every real `t ∈ [1, n]` has a divisor `d ∣ n` of a
Lehmer number `n` with `t ≤ d ≤ 2K t`, `K = ω(n)`. -/
theorem dense_divisors (hL : IsLehmer n) (t : ℝ) (ht1 : 1 ≤ t) (ht : t ≤ n) :
    ∃ d, d ∣ n ∧ t ≤ d ∧ (d : ℝ) ≤ 2 * n.primeFactors.card * t := by
  have hprod := Nat.prod_primeFactors_of_squarefree hL.squarefree
  have hK : 1 ≤ n.primeFactors.card :=
    card_pos.mpr (Nat.nonempty_primeFactors.mpr hL.1)
  have hC : (1 : ℝ) ≤ 2 * n.primeFactors.card := by
    have : (1 : ℝ) ≤ n.primeFactors.card := by exact_mod_cast hK
    linarith
  have := MathFormal.AgohGiuga.dense_divisors n.primeFactors (2 * n.primeFactors.card) hC
    (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
    (fun q hq => by exact_mod_cast hL.gap_lemma_two_mul hq) t ht1 (by rw [hprod]; exact ht)
  rwa [hprod] at this

/-- **Corollary D_L.** Let `p₁ = P(n)` be the largest prime of a Lehmer number `n`. Every real
`t ∈ [1, n/p₁]` has a divisor `d ∣ n/p₁` with `t ≤ d ≤ 2K t`, `K = ω(n)`. -/
theorem dense_divisors_div_max (hL : IsLehmer n) {p₁ : ℕ} (hp₁ : p₁ ∈ n.primeFactors)
    (hmax : ∀ p ∈ n.primeFactors, p ≤ p₁) (t : ℝ) (ht1 : 1 ≤ t) (ht : t ≤ (n / p₁ : ℕ)) :
    ∃ d, d ∣ n / p₁ ∧ t ≤ d ∧ (d : ℝ) ≤ 2 * n.primeFactors.card * t := by
  set s := n.primeFactors.erase p₁ with hs
  have hp0 : 0 < p₁ := (Nat.prime_of_mem_primeFactors hp₁).pos
  have hprod : ∏ p ∈ s, p = n / p₁ := by
    have h3 : p₁ * ∏ p ∈ s, p = n := by
      rw [hs, mul_prod_erase _ (fun p => p) hp₁, Nat.prod_primeFactors_of_squarefree hL.squarefree]
    rw [← h3, Nat.mul_div_cancel_left _ hp0]
  have hK : 1 ≤ n.primeFactors.card := card_pos.mpr ⟨p₁, hp₁⟩
  have hC : (1 : ℝ) ≤ 2 * n.primeFactors.card := by
    have : (1 : ℝ) ≤ n.primeFactors.card := by exact_mod_cast hK
    linarith
  have hfilt : ∀ q ∈ s, s.filter (· < q) = n.primeFactors.filter (· < q) := by
    intro q hq
    have hqp : q < p₁ := lt_of_le_of_ne (hmax q (mem_of_mem_erase hq)) (ne_of_mem_erase hq)
    ext p
    simp only [hs, mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨-, hp⟩, hpq⟩; exact ⟨hp, hpq⟩
    · rintro ⟨hp, hpq⟩; exact ⟨⟨by omega, hp⟩, hpq⟩
  have := MathFormal.AgohGiuga.dense_divisors s (2 * n.primeFactors.card) hC
    (fun q hq => (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)).pos)
    (fun q hq => by
      rw [hfilt q hq]; exact_mod_cast hL.gap_lemma_two_mul (mem_of_mem_erase hq))
    t ht1 (by rw [hprod]; exact ht)
  rwa [hprod] at this

end IsLehmer

end MathFormal.AgohGiuga
