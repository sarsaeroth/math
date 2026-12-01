import Omega14
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The arithmetic derivative of a squarefree number and the function `r(e)`

For a natural `n` put `n' = deriv n = ∑_{p ∣ n} n / p` (sum over the distinct primes of `n`;
for squarefree `n` this is the arithmetic derivative).

* `giuga_cond_iff_deriv` / `giuga_iff_deriv`: for squarefree `n`, the Giuga condition
  `p ∣ n/p - 1` (all `p ∣ n`) holds iff `n ∣ n' - 1`.
* `deriv_coprime`: `gcd(e', e) = 1` for squarefree `e`.
* `rr e` is the least residue of `(e')⁻¹ mod e`; `rr_mul_deriv_modEq`.
* Lemma 1 (`giuga_div_mod`, `giuga_eq_mul_r`): if `n` is Giuga and `e ∣ n` then
  `n / e ≡ r(e) (mod e)`; if moreover `n < e * e` then `n = e * r(e)`.
* Lemma 2 in integer form (`rr_mul_cofactor_modEq`): `r(e) * (e/q) ≡ 1 (mod q)` for every
  prime `q ∣ e`; and the partial-fraction identity (`rr_partial_fraction`):
  `r(e) ≡ ∑_q (e/q) c_q (mod e)` whenever `c_q (e/q)² ≡ 1 (mod q)`,
  i.e. `r(e)/e ≡ ∑_q c_q / q (mod 1)`.
-/

namespace MathFormal.AgohGiuga

open Finset

/-- `deriv n = ∑_{p ∣ n prime} n / p`, the arithmetic derivative of a squarefree `n`. -/
def deriv (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n / p

/-- A Giuga number: composite squarefree `n` with `p ∣ n/p - 1` for every prime `p ∣ n`
(the hypotheses of `odd_giuga_omega_ge_fourteen`). -/
def IsGiuga (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧ ∀ p ∈ n.primeFactors, p ∣ n / p - 1

@[simp] lemma deriv_one : deriv 1 = 0 := by simp [deriv]

lemma dvd_div_of_mem_primeFactors {n p q : ℕ} (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hpq : q ≠ p) : p ∣ n / q := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have qp := Nat.prime_of_mem_primeFactors hq
  have h : q * p ∣ n := ((Nat.coprime_primes qp pp).mpr hpq).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hp)
  exact Nat.dvd_div_of_mul_dvd h

lemma not_dvd_div_self {n p : ℕ} (hn : Squarefree n) (hp : p ∈ n.primeFactors) :
    ¬ p ∣ n / p := by
  have pp := Nat.prime_of_mem_primeFactors hp
  intro h
  have h2 : p * p ∣ n / p * p := mul_dvd_mul_right h p
  rw [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)] at h2
  exact Nat.squarefree_iff_prime_squarefree.mp hn p pp h2

lemma div_pos_of_mem_primeFactors {n p : ℕ} (hp : p ∈ n.primeFactors) : 0 < n / p :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2)
    (Nat.dvd_of_mem_primeFactors hp)) (Nat.prime_of_mem_primeFactors hp).pos

/-- `n' = n/p + p R`: modulo `p`, only the `p`-term of the derivative survives. -/
lemma deriv_eq_add {n p : ℕ} (hp : p ∈ n.primeFactors) : ∃ R, deriv n = n / p + p * R := by
  have h : p ∣ ∑ q ∈ n.primeFactors.erase p, n / q :=
    dvd_sum fun q hq => dvd_div_of_mem_primeFactors hp (mem_of_mem_erase hq) (ne_of_mem_erase hq)
  obtain ⟨R, hR⟩ := h
  exact ⟨R, by rw [deriv, ← add_sum_erase _ _ hp, hR]⟩

/-- A squarefree number divides every integer divisible by all of its primes. -/
lemma dvd_of_forall_prime_dvd {n : ℕ} (hn : Squarefree n) (z : ℤ)
    (h : ∀ p ∈ n.primeFactors, (p : ℤ) ∣ z) : (n : ℤ) ∣ z := by
  have := Finset.prod_primes_dvd (s := n.primeFactors) z.natAbs
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) (fun p hp => Int.natCast_dvd.mp (h p hp))
  rw [Nat.prod_primeFactors_of_squarefree hn] at this
  exact Int.natCast_dvd.mpr this

/-- **Derivative characterization.** For squarefree `n`:
`(∀ p ∣ n, p ∣ n/p - 1) ↔ n ∣ n' - 1`. -/
theorem giuga_cond_iff_deriv {n : ℕ} (hn : Squarefree n) :
    (∀ p ∈ n.primeFactors, p ∣ n / p - 1) ↔ (n : ℤ) ∣ (deriv n : ℤ) - 1 := by
  have key : ∀ p ∈ n.primeFactors, (p ∣ n / p - 1 ↔ (p : ℤ) ∣ (deriv n : ℤ) - 1) := by
    intro p hp
    obtain ⟨R, hR⟩ := deriv_eq_add hp
    have h1 := div_pos_of_mem_primeFactors hp
    have e1 : (deriv n : ℤ) - 1 = ((n / p - 1 : ℕ) : ℤ) + p * R := by
      rw [hR]; push_cast [Nat.cast_sub (show 1 ≤ n / p from h1)]; ring
    rw [e1, ← Int.natCast_dvd_natCast]
    exact (dvd_add_left (dvd_mul_right _ _)).symm
  constructor
  · intro h
    exact dvd_of_forall_prime_dvd hn _ fun p hp => (key p hp).mp (h p hp)
  · intro h p hp
    exact (key p hp).mpr (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)) h)

/-- **Derivative characterization**, packaged: `n` is Giuga iff it is composite, squarefree and
`n ∣ n' - 1`. -/
theorem giuga_iff_deriv {n : ℕ} :
    IsGiuga n ↔ 1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧ (n : ℤ) ∣ (deriv n : ℤ) - 1 := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, (giuga_cond_iff_deriv h3).mp h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, (giuga_cond_iff_deriv h3).mpr h4⟩

/-- `gcd(e', e) = 1` for squarefree `e`. -/
theorem deriv_coprime {e : ℕ} (he : Squarefree e) : Nat.Coprime (deriv e) e := by
  apply Nat.coprime_of_dvd
  intro k hk hkd hke
  have hkm : k ∈ e.primeFactors := Nat.mem_primeFactors.mpr ⟨hk, hke, he.ne_zero⟩
  obtain ⟨R, hR⟩ := deriv_eq_add hkm
  rw [hR] at hkd
  exact not_dvd_div_self he hkm ((Nat.dvd_add_left (dvd_mul_right k R)).mp hkd)

/-- Product rule for coprime factors. -/
theorem deriv_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : Nat.Coprime a b) :
    deriv (a * b) = deriv a * b + a * deriv b := by
  unfold deriv
  rw [Nat.primeFactors_mul ha hb, sum_union hab.disjoint_primeFactors, sum_mul, mul_sum]
  congr 1
  · refine sum_congr rfl fun p hp => ?_
    rw [Nat.mul_comm a b, Nat.mul_div_assoc b (Nat.dvd_of_mem_primeFactors hp), Nat.mul_comm]
  · exact sum_congr rfl fun p hp => Nat.mul_div_assoc a (Nat.dvd_of_mem_primeFactors hp)

/-- `r(e)`: the least residue of `(e')⁻¹` modulo `e`. -/
def rr (e : ℕ) : ℕ := ((deriv e : ZMod e)⁻¹).val

lemma rr_cast {e : ℕ} (he : Squarefree e) :
    ((rr e : ℕ) : ZMod e) * (deriv e : ZMod e) = 1 := by
  have : NeZero e := ⟨he.ne_zero⟩
  rw [rr, ZMod.natCast_zmod_val, mul_comm]
  exact ZMod.coe_mul_inv_eq_one _ (deriv_coprime he)

lemma rr_lt {e : ℕ} (he : Squarefree e) : rr e < e := by
  have : NeZero e := ⟨he.ne_zero⟩
  exact ZMod.val_lt _

/-- `r(e) · e' ≡ 1 (mod e)`. -/
theorem rr_mul_deriv_modEq {e : ℕ} (he : Squarefree e) : rr e * deriv e ≡ 1 [MOD e] := by
  have h := rr_cast he
  rw [← Nat.cast_mul, ← Nat.cast_one] at h
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h

/-- **Lemma 1, general form.** If `n` is Giuga and `e ∣ n`, then `n / e ≡ r(e) (mod e)`. -/
theorem giuga_div_mod {n e : ℕ} (hG : IsGiuga n) (he : e ∣ n) : (n / e) % e = rr e := by
  obtain ⟨h1, -, hsq, hcond⟩ := hG
  have hD := (giuga_cond_iff_deriv hsq).mp hcond
  set k := n / e with hk
  have hn : n = e * k := (Nat.mul_div_cancel' he).symm
  rw [hn] at hsq hD
  have hesq : Squarefree e := hsq.of_mul_left
  have hcop : Nat.Coprime e k := Nat.coprime_of_squarefree_mul hsq
  have he0 : e ≠ 0 := hesq.ne_zero
  have hk0 : k ≠ 0 := by rintro hk0; rw [hk0, mul_zero] at hn; omega
  rw [deriv_mul he0 hk0 hcop] at hD
  have hz : (((deriv e * k + e * deriv k : ℕ) : ℤ) - 1 : ZMod e) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ e).mpr
      (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right e k)) hD)
    push_cast at this ⊢
    exact this
  push_cast at hz
  rw [ZMod.natCast_self, zero_mul, add_zero] at hz
  have hr := rr_cast hesq
  have hkr : (k : ZMod e) = (rr e : ZMod e) := by
    linear_combination (rr e : ZMod e) * hz - (k : ZMod e) * hr
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hkr
  rw [this, Nat.mod_eq_of_lt (rr_lt hesq)]

/-- **Lemma 1.** If `n` is Giuga, `e ∣ n` and `e * e > n`, then `n = e * r(e)`. -/
theorem giuga_eq_mul_r {n e : ℕ} (hG : IsGiuga n) (he : e ∣ n) (hlt : n < e * e) :
    n = e * rr e := by
  have hmod := giuga_div_mod hG he
  have hn : n = e * (n / e) := (Nat.mul_div_cancel' he).symm
  have hke : n / e < e := by
    rw [hn] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  rw [Nat.mod_eq_of_lt hke] at hmod
  rw [← hmod]
  exact hn

/-- **Lemma 2 (integer form).** For squarefree `e` and each prime `q ∣ e`,
`r(e) · (e/q) ≡ 1 (mod q)`. -/
theorem rr_mul_cofactor_modEq {e q : ℕ} (he : Squarefree e) (hq : q ∈ e.primeFactors) :
    rr e * (e / q) ≡ 1 [MOD q] := by
  obtain ⟨R, hR⟩ := deriv_eq_add hq
  have h1 : rr e * deriv e ≡ 1 [MOD q] :=
    Nat.ModEq.of_dvd (Nat.dvd_of_mem_primeFactors hq) (rr_mul_deriv_modEq he)
  have h2 : rr e * deriv e = rr e * (e / q) + q * (rr e * R) := by rw [hR]; ring
  have h3 : rr e * deriv e ≡ rr e * (e / q) [MOD q] := by
    rw [h2]
    exact Nat.add_mul_mod_self_left _ _ _
  exact h3.symm.trans h1

/-- **Lemma 2 (partial fractions, integer form).** For squarefree `e`, if `c q · (e/q)² ≡ 1 (mod q)`
for each prime `q ∣ e`, then `r(e) ≡ ∑_{q ∣ e} (e/q) · c q (mod e)`; dividing by `e`, this is
`r(e)/e ≡ ∑_q c_q / q (mod 1)` with `c_q ≡ \overline{(e/q)}² (mod q)`. -/
theorem rr_partial_fraction {e : ℕ} (he : Squarefree e) (c : ℕ → ℤ)
    (hc : ∀ q ∈ e.primeFactors, (q : ℤ) ∣ c q * ((e / q : ℕ) : ℤ) ^ 2 - 1) :
    (e : ℤ) ∣ (rr e : ℤ) - ∑ q ∈ e.primeFactors, ((e / q : ℕ) : ℤ) * c q := by
  apply dvd_of_forall_prime_dvd he
  intro q hq
  have qp := Nat.prime_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨qp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [← add_sum_erase _ _ hq]
  have hzero : ∑ x ∈ e.primeFactors.erase q, ((e / x : ℕ) : ZMod q) * (c x : ZMod q) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr
      (dvd_div_of_mem_primeFactors hq (mem_of_mem_erase hx) (ne_of_mem_erase hx)), zero_mul]
  rw [hzero, add_zero]
  have h1 : ((rr e : ℕ) : ZMod q) * ((e / q : ℕ) : ZMod q) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' _ _ q).mpr (rr_mul_cofactor_modEq he hq)
    push_cast at this
    exact this
  have h2 : (c q : ZMod q) * ((e / q : ℕ) : ZMod q) ^ 2 = 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (hc q hq)
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_one] at this
    linear_combination this
  linear_combination -((rr e : ℕ) : ZMod q) * h2 + ((e / q : ℕ) : ZMod q) * (c q : ZMod q) * h1

/-- A Giuga number has at least two prime factors. -/
lemma IsGiuga.two_le_card {n : ℕ} (hG : IsGiuga n) : 2 ≤ n.primeFactors.card := by
  obtain ⟨h1, hnp, hsq, -⟩ := hG
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  by_contra hlt
  push Not at hlt
  interval_cases hc : n.primeFactors.card
  · rw [card_eq_zero.mp hc, prod_empty] at hprod
    omega
  · obtain ⟨a, ha⟩ := card_eq_one.mp hc
    rw [ha, prod_singleton] at hprod
    have : a ∈ n.primeFactors := by rw [ha]; exact mem_singleton_self a
    exact hnp (hprod ▸ Nat.prime_of_mem_primeFactors this)

/-- Reuse of `odd_giuga_omega_ge_fourteen` in `IsGiuga` form. -/
theorem IsGiuga.odd_card_ge_fourteen {n : ℕ} (hG : IsGiuga n) (hodd : Odd n) :
    14 ≤ n.primeFactors.card :=
  odd_giuga_omega_ge_fourteen n hodd hG.2.2.1 hG.1 hG.2.1 hG.2.2.2

end MathFormal.AgohGiuga
