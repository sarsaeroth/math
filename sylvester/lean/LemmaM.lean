import C7

/-!
# Lemma M (pigeonhole form), rough Mersenne exponents, and the ladder `E ⊆ E₂₄ ⊆ good`

Let `p` be prime and `ℓ ∣ G(p)` prime, and put `s = ⌊√p⌋`, so `(s+1)^2 > p`. The `(s+1)^2` residues
`2^i 3^j (mod ℓ)`, `0 ≤ i, j ≤ s`, all satisfy `x^p = 1`, and there are at most `p` such `x`; two of
them coincide. Cancelling the common factor gives a non-zero `e = (a, b) ∈ ℤ²` with `|a|, |b| ≤ s` and
`ℓ ∣ 2^{a⁺}3^{b⁺} - 2^{a⁻}3^{b⁻} ≠ 0` (Matthews' pigeonhole certificate). As
`|u - v| < max(u, v) ≤ 6^s`, every witness satisfies `ℓ < 6^⌊√p⌋`, i.e. `log ℓ < log 6 · √p`.

* `exists_small_relation`: the pigeonhole certificate.
* `witness_lt_six_pow`: `ℓ < 6^⌊√p⌋`; `witness_log_lt`: `log ℓ < log 6 · √p`.
* `G_eq_one_of_rough`: if every prime factor of `2^p - 1` is `≥ 6^⌊√p⌋`, then `G(p) = 1`
  (rough Mersenne exponents, with the pigeonhole constant `log 6` in place of `c_M`).
* `E c`, `E24 c` and the ladder `E_subset_E24`, `E24_good_of_bound`, `E24_good`.
-/

namespace NonWieferich

open Finset

lemma two_three_pow_inj {x y x' y' : ℕ} (h : 2 ^ x * 3 ^ y = 2 ^ x' * 3 ^ y') :
    x = x' ∧ y = y' := by
  have h2 := congrArg (fun n => n.factorization 2) h
  have h3 := congrArg (fun n => n.factorization 3) h
  simp only [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ three_ne_zero),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization_self, Nat.prime_three.factorization_self] at h2 h3
  have f32 : (Nat.factorization 3) 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have f23 : (Nat.factorization 2) 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  simp only [f32, f23] at h2 h3
  constructor <;> omega

/-- **Lemma M, pigeonhole form (Matthews' certificate).** For a prime `p` and a prime `ℓ ∣ G(p)`,
with `s = ⌊√p⌋`, there are `i, j, i', j' ≤ s` such that, with `a = i - i'`, `b = j - j'`
(so `a⁺ = i - i'`, `a⁻ = i' - i` in truncated subtraction), the integer
`2^{a⁺}3^{b⁺} - 2^{a⁻}3^{b⁻}` is non-zero and divisible by `ℓ`. -/
theorem exists_small_relation {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (h : ℓ ∣ G p) :
    ∃ i j i' j' : ℕ, i ≤ Nat.sqrt p ∧ j ≤ Nat.sqrt p ∧ i' ≤ Nat.sqrt p ∧ j' ≤ Nat.sqrt p ∧
      (2 : ℤ) ^ (i - i') * 3 ^ (j - j') - 2 ^ (i' - i) * 3 ^ (j' - j) ≠ 0 ∧
      (ℓ : ℤ) ∣ (2 : ℤ) ^ (i - i') * 3 ^ (j - j') - 2 ^ (i' - i) * 3 ^ (j' - j) := by
  have := Fact.mk hℓ
  set s := Nat.sqrt p
  obtain ⟨h2p, h3p⟩ := dvd_G_iff.mp h
  have hℓ2 := ne_two_of_dvd_G hp.one_lt.le h
  have hℓ3 := ne_three_of_dvd_G hp.one_lt.le h
  set B := (range (s + 1)) ×ˢ (range (s + 1))
  set T := Polynomial.nthRootsFinset p (1 : ZMod ℓ)
  have hT : T.card ≤ p := by
    simp only [T]; rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots p 1)
  have hB : p < B.card := by
    rw [card_product, card_range, ← pow_two]; exact Nat.lt_succ_sqrt' p
  have hmap : Set.MapsTo (fun ij : ℕ × ℕ => (2 : ZMod ℓ) ^ ij.1 * 3 ^ ij.2) B T := by
    intro ij _
    simp only [T, mem_coe, Polynomial.mem_nthRootsFinset hp.pos]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm ij.1, mul_comm ij.2, pow_mul, pow_mul, h2p, h3p,
      one_pow, one_pow, one_mul]
  obtain ⟨⟨i, j⟩, hij, ⟨i', j'⟩, hij', hne, heq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (lt_of_le_of_lt hT hB) hmap
  simp only [B, mem_product, mem_range] at hij hij'
  simp only at heq
  refine ⟨i, j, i', j', by omega, by omega, by omega, by omega, ?_, ?_⟩
  · intro h0
    have h0' : 2 ^ (i - i') * 3 ^ (j - j') = 2 ^ (i' - i) * 3 ^ (j' - j) := by exact_mod_cast
      (sub_eq_zero.mp h0)
    obtain ⟨e1, e2⟩ := two_three_pow_inj h0'
    exact hne (Prod.ext (by simp only; omega) (by simp only; omega))
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have h20 : (2 : ZMod ℓ) ≠ 0 := by
      intro h0
      have h0' : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h0
      rw [ZMod.natCast_eq_zero_iff] at h0'
      exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h0')
    have h30 : (3 : ZMod ℓ) ≠ 0 := by
      intro h0
      have h0' : ((3 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h0
      rw [ZMod.natCast_eq_zero_iff] at h0'
      exact hℓ3 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp h0')
    have hc : (2 : ZMod ℓ) ^ min i i' * 3 ^ min j j' ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ h20) (pow_ne_zero _ h30)
    have key : (2 : ZMod ℓ) ^ min i i' * 3 ^ min j j' *
        (2 ^ (i - i') * 3 ^ (j - j') - 2 ^ (i' - i) * 3 ^ (j' - j)) =
        2 ^ i * 3 ^ j - 2 ^ i' * 3 ^ j' := by
      have ei : (2 : ZMod ℓ) ^ i = 2 ^ min i i' * 2 ^ (i - i') := by
        rw [← pow_add]; congr 1; omega
      have ei' : (2 : ZMod ℓ) ^ i' = 2 ^ min i i' * 2 ^ (i' - i) := by
        rw [← pow_add]; congr 1; omega
      have ej : (3 : ZMod ℓ) ^ j = 3 ^ min j j' * 3 ^ (j - j') := by
        rw [← pow_add]; congr 1; omega
      have ej' : (3 : ZMod ℓ) ^ j' = 3 ^ min j j' * 3 ^ (j' - j) := by
        rw [← pow_add]; congr 1; omega
      rw [ei, ei', ej, ej']
      ring
    rw [heq, sub_self] at key
    exact (mul_eq_zero.mp key).resolve_left hc

/-- **Lemma M, size consequence (pigeonhole constant).** Every witness `ℓ` of a prime `p`
satisfies `ℓ < 6^⌊√p⌋`. -/
theorem witness_lt_six_pow {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (h : ℓ ∣ G p) :
    ℓ < 6 ^ Nat.sqrt p := by
  obtain ⟨i, j, i', j', hi, hj, hi', hj', hne, hdvd⟩ := exists_small_relation hp hℓ h
  set s := Nat.sqrt p
  set u : ℤ := 2 ^ (i - i') * 3 ^ (j - j')
  set v : ℤ := 2 ^ (i' - i) * 3 ^ (j' - j)
  have hu1 : 1 ≤ u := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (by norm_num))
  have hv1 : 1 ≤ v := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (by norm_num))
  have hbound : ∀ x y : ℕ, x ≤ s → y ≤ s → (2 : ℤ) ^ x * 3 ^ y ≤ 6 ^ s := by
    intro x y hx hy
    calc (2 : ℤ) ^ x * 3 ^ y ≤ 2 ^ s * 3 ^ s := by
          apply mul_le_mul (pow_le_pow_right₀ (by norm_num) hx)
            (pow_le_pow_right₀ (by norm_num) hy) (by positivity) (by positivity)
      _ = 6 ^ s := by rw [← mul_pow]; norm_num
  have hu : u ≤ 6 ^ s := hbound _ _ (by omega) (by omega)
  have hv : v ≤ 6 ^ s := hbound _ _ (by omega) (by omega)
  have hle : (ℓ : ℤ) ≤ |u - v| := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdvd)
  have habs : |u - v| < 6 ^ s := by
    rw [abs_lt]; constructor <;> linarith
  exact_mod_cast lt_of_le_of_lt hle habs

/-- **Lemma M, logarithmic form (pigeonhole constant `log 6 = 1.79…` in place of
`c_M = 1.0076…`).** Every witness of a prime `p` satisfies `log ℓ < log 6 · √p`. -/
theorem witness_log_lt {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (h : ℓ ∣ G p) :
    Real.log ℓ < Real.log 6 * Real.sqrt p := by
  have hlt := witness_lt_six_pow hp hℓ h
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  have h1 : Real.log ℓ < Real.log ((6 : ℝ) ^ Nat.sqrt p) :=
    Real.log_lt_log hℓpos (by exact_mod_cast hlt)
  rw [Real.log_pow] at h1
  have h2 : ((Nat.sqrt p : ℕ) : ℝ) ≤ Real.sqrt p := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast Nat.sqrt_le' p
  have h6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  nlinarith

/-- **Rough Mersenne exponents are good (pigeonhole constant).** If `p` is prime and every prime
factor of `2^p - 1` is at least `6^⌊√p⌋`, then `G(p) = 1`. -/
theorem G_eq_one_of_rough {p : ℕ} (hp : p.Prime)
    (hrough : ∀ ℓ, ℓ.Prime → ℓ ∣ 2 ^ p - 1 → 6 ^ Nat.sqrt p ≤ ℓ) : G p = 1 := by
  by_contra hne
  obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd hne
  have := hrough ℓ hℓ (hdvd.trans (Nat.gcd_dvd_left _ _))
  have := witness_lt_six_pow hp hℓ hdvd
  omega

/-- `E(c) = {p : every prime ℓ ∣ 2^p - 1 has log ℓ ≥ c√p}`. -/
def E (c : ℝ) : Set ℕ :=
  {p | ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ 2 ^ p - 1 → c * Real.sqrt p ≤ Real.log ℓ}

/-- `E₂₄(c) = {p : no prime ℓ ∣ 2^p - 1 with log ℓ < c√p is ≡ ±1 (mod 24)}`. -/
def E24 (c : ℝ) : Set ℕ :=
  {p | ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ 2 ^ p - 1 → Real.log ℓ < c * Real.sqrt p →
    ¬ (ℓ % 24 = 1 ∨ ℓ % 24 = 23)}

/-- **Ladder, first inclusion.** `E(c) ⊆ E₂₄(c)`. -/
theorem E_subset_E24 (c : ℝ) : E c ⊆ E24 c := by
  intro p hp ℓ hℓ hdvd hlt
  exact absurd (hp ℓ hℓ hdvd) (not_le.mpr hlt)

/-- **Ladder, second inclusion, relative form.** If every witness `ℓ` of the prime `p` satisfies
`log ℓ < c√p` (Lemma M), then `p ∈ E₂₄(c)` implies `G(p) = 1`. -/
theorem E24_good_of_bound {c : ℝ} {p : ℕ} (hp : p.Prime)
    (hbound : ∀ ℓ, ℓ.Prime → ℓ ∣ G p → Real.log ℓ < c * Real.sqrt p) (hE : p ∈ E24 c) :
    G p = 1 := by
  by_contra hne
  obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd hne
  rcases hp.eq_two_or_odd' with rfl | hodd
  · exact hne (by decide)
  have hp2 : p ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
  exact hE ℓ hℓ (hdvd.trans (Nat.gcd_dvd_left _ _)) (hbound ℓ hℓ hdvd)
    (witness_mod24 hp hp2 hℓ hdvd)

/-- **Ladder `E(c) ⊆ E₂₄(c) ⊆ good`, unconditional for `c ≥ log 6`.** -/
theorem E24_good {c : ℝ} (hc : Real.log 6 ≤ c) {p : ℕ} (hp : p.Prime) (hE : p ∈ E24 c) :
    G p = 1 := by
  refine E24_good_of_bound hp (fun ℓ hℓ hdvd => ?_) hE
  have := witness_log_lt hp hℓ hdvd
  have : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  nlinarith

theorem E_good {c : ℝ} (hc : Real.log 6 ≤ c) {p : ℕ} (hp : p.Prime) (hE : p ∈ E c) : G p = 1 :=
  E24_good hc hp (E_subset_E24 c hE)

end NonWieferich
