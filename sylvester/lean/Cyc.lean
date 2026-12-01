import NW
import FactK

/-!
# Valuations of `Φ_n(2)` and the primitive part (nw:lem:cyc)

For an odd prime `q` with `e = ord_q(2)` and `w = w_q`:

* `cyc_valuation`: `v_q(Φ_n(2)) = w` if `n = e`, `= 1` if `n = e q^a` with `a ≥ 1`, `= 0` otherwise.
* `primitive_part`: a prime `p ∣ Φ_n(2)` with `p ∤ n` has `ord_p(2) = n` and `v_p(Φ_n(2)) = w_p`;
  `nonprimitive_part`: a prime `p ∣ Φ_n(2)` with `p ∣ n` has `v_p(Φ_n(2)) = 1`, `n = ord_p(2)·p^a`
  (`a ≥ 1`), and `p` is the largest prime factor of `n`; so `Φ_n(2) = r P_n` with `r ∈ {1, P(n)}`.
-/

namespace NonWieferich

open Polynomial Finset

/-- `Φ_n(2)`. -/
noncomputable def Phi2 (n : ℕ) : ℤ := (cyclotomic n ℤ).eval 2

lemma Phi2_pos (n : ℕ) : 0 < Phi2 n := cyclotomic_pos' n (by norm_num)

lemma prod_Phi2 {n : ℕ} (hn : 0 < n) : ∏ d ∈ n.divisors, Phi2 d = 2 ^ n - 1 := by
  have := congrArg (eval (2 : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
  rw [eval_prod] at this
  simp only [eval_sub, eval_pow, eval_X, eval_one] at this
  exact this

lemma mult_prod {q : ℕ} (hq : q.Prime) (s : Finset ℕ) (f : ℕ → ℤ) (hf : ∀ d ∈ s, f d ≠ 0) :
    multiplicity (q : ℤ) (∏ d ∈ s, f d) = ∑ d ∈ s, multiplicity (q : ℤ) (f d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have hne : ∏ d ∈ s, f d ≠ 0 := prod_ne_zero_iff.mpr fun d hd => hf d (mem_insert_of_mem hd)
    rw [multiplicity_mul (Nat.prime_iff_prime_int.mp hq)
      (Int.finiteMultiplicity_iff.mpr ⟨by simp [hq.ne_one],
        mul_ne_zero (hf a (mem_insert_self a s)) hne⟩),
      ih fun d hd => hf d (mem_insert_of_mem hd)]

/-- Uniqueness of divisor-sum inversion. -/
lemma eq_of_divisor_sums {f F : ℕ → ℕ} (h : ∀ n, 0 < n → ∑ d ∈ n.divisors, f d = ∑ d ∈ n.divisors, F d) :
    ∀ n, 0 < n → f n = F n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have h1 := h n hn
    rw [← Nat.insert_self_properDivisors hn.ne', sum_insert Nat.self_notMem_properDivisors,
      sum_insert Nat.self_notMem_properDivisors] at h1
    have h2 : ∑ d ∈ n.properDivisors, f d = ∑ d ∈ n.properDivisors, F d := by
      apply sum_congr rfl
      intro d hd
      rw [Nat.mem_properDivisors] at hd
      exact ih d hd.2 (Nat.pos_of_dvd_of_pos hd.1 hn)
    omega

variable {q : ℕ}

open Classical in
/-- The predicted valuation: `w` at `n = e`, `1` at `n = e q^a` (`a ≥ 1`), `0` otherwise. -/
noncomputable def predicted (q n : ℕ) : ℕ :=
  (if n = ordTwo q then wTwo q else 0) +
    (if ∃ a, 1 ≤ a ∧ n = ordTwo q * q ^ a then 1 else 0)

lemma sum_predicted (hq : q.Prime) (hq2 : q ≠ 2) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, predicted q d =
      if ordTwo q ∣ n then wTwo q + multiplicity q n else 0 := by
  classical
  have := Fact.mk hq
  set e := ordTwo q
  have he := ordTwo_pos hq hq2
  have hqe : ¬ q ∣ e := not_dvd_ordTwo hq hq2
  unfold predicted
  rw [sum_add_distrib, sum_ite_eq']
  simp only [Nat.mem_divisors, ne_eq, hn.ne', not_false_eq_true, and_true]
  rw [sum_boole]
  have hcard : ((n.divisors).filter (fun d => ∃ a, 1 ≤ a ∧ d = e * q ^ a)).card =
      if e ∣ n then multiplicity q n else 0 := by
    split_ifs with hen
    · have : (n.divisors).filter (fun d => ∃ a, 1 ≤ a ∧ d = e * q ^ a) =
          (Icc 1 (multiplicity q n)).image (fun a => e * q ^ a) := by
        ext d
        simp only [mem_filter, Nat.mem_divisors, mem_image, mem_Icc]
        constructor
        · rintro ⟨⟨hd, _⟩, a, ha, rfl⟩
          refine ⟨a, ⟨ha, ?_⟩, rfl⟩
          rw [← multiplicity_dvd_iff_le hn.ne']
          exact (dvd_mul_left _ _).trans hd
        · rintro ⟨a, ⟨ha, hav⟩, rfl⟩
          refine ⟨⟨?_, hn.ne'⟩, a, ha, rfl⟩
          have h1 : q ^ a ∣ n := (multiplicity_dvd_iff_le hn.ne').mpr hav
          exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
            (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqe).symm) hen h1
      rw [this, card_image_of_injective _ (fun a b h => by
        have := Nat.pow_right_injective hq.two_le (Nat.eq_of_mul_eq_mul_left he h)
        exact this), Nat.card_Icc]
      omega
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro d hd ⟨a, _, rfl⟩
      exact hen ((dvd_mul_right _ _).trans (Nat.dvd_of_mem_divisors hd))
  rw [hcard]
  split_ifs <;> simp

/-- **nw:lem:cyc, valuations.** For an odd prime `q`, `e = ord_q(2)` and every `n ≥ 1`:
`v_q(Φ_n(2)) = w_q` if `n = e`, `1` if `n = e q^a` with `a ≥ 1`, and `0` otherwise. -/
theorem cyc_valuation (hq : q.Prime) (hq2 : q ≠ 2) {n : ℕ} (hn : 0 < n) :
    multiplicity (q : ℤ) (Phi2 n) = predicted q n := by
  have key : ∀ m, 0 < m → ∑ d ∈ m.divisors, multiplicity (q : ℤ) (Phi2 d) =
      ∑ d ∈ m.divisors, predicted q d := by
    intro m hm
    rw [← mult_prod hq _ _ (fun d _ => (Phi2_pos d).ne'), prod_Phi2 hm, sum_predicted hq hq2 hm]
    have hcast : ((2 ^ m - 1 : ℕ) : ℤ) = 2 ^ m - 1 := by push_cast [Nat.one_le_two_pow]; ring
    rw [← hcast, Int.natCast_multiplicity]
    split_ifs with h
    · exact lte hq hq2 h hm.ne'
    · apply multiplicity_eq_zero_of_not_dvd
      rwa [dvd_two_pow_sub_one_iff]
  exact eq_of_divisor_sums key n hn

theorem cyc_valuation_e (hq : q.Prime) (hq2 : q ≠ 2) :
    multiplicity (q : ℤ) (Phi2 (ordTwo q)) = wTwo q := by
  rw [cyc_valuation hq hq2 (ordTwo_pos hq hq2), predicted, if_pos rfl]
  have : ¬ ∃ a, 1 ≤ a ∧ ordTwo q = ordTwo q * q ^ a := by
    rintro ⟨a, ha, h⟩
    have h1 : 1 < q ^ a := Nat.one_lt_pow (by omega) hq.one_lt
    have := ordTwo_pos hq hq2
    nlinarith
  rw [if_neg this, add_zero]

theorem cyc_valuation_eqa (hq : q.Prime) (hq2 : q ≠ 2) {a : ℕ} (ha : 1 ≤ a) :
    multiplicity (q : ℤ) (Phi2 (ordTwo q * q ^ a)) = 1 := by
  have he := ordTwo_pos hq hq2
  have hne : ordTwo q * q ^ a ≠ ordTwo q := by
    intro h
    have h1 : 1 < q ^ a := Nat.one_lt_pow (by omega) hq.one_lt
    nlinarith
  rw [cyc_valuation hq hq2 (Nat.pos_of_ne_zero (mul_ne_zero he.ne' (pow_ne_zero _ hq.ne_zero))),
    predicted, if_neg hne, if_pos ⟨a, ha, rfl⟩]

theorem cyc_valuation_zero (hq : q.Prime) (hq2 : q ≠ 2) {n : ℕ} (hn : 0 < n)
    (h1 : n ≠ ordTwo q) (h2 : ∀ a, 1 ≤ a → n ≠ ordTwo q * q ^ a) :
    multiplicity (q : ℤ) (Phi2 n) = 0 := by
  rw [cyc_valuation hq hq2 hn, predicted, if_neg h1, if_neg (by
    rintro ⟨a, ha, rfl⟩; exact h2 a ha rfl)]

/-- **nw:lem:cyc, primitive primes.** A prime `p ∣ Φ_n(2)` with `p ∤ n` has `ord_p(2) = n` and
`v_p(Φ_n(2)) = w_p`. -/
theorem primitive_part {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hpd : (p : ℤ) ∣ Phi2 n)
    (hpn : ¬ p ∣ n) : ordTwo p = n ∧ multiplicity (p : ℤ) (Phi2 n) = wTwo p := by
  have hord : ordTwo p = n := by
    have := (dvd_cyclotomic_iff_orderOf hp n hpn 2).mp hpd
    simpa [ordTwo] using this
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : (2 : ℤ) ∣ 2 ^ n - 1 := by
      rw [← prod_Phi2 hn]
      exact hpd.trans (dvd_prod_of_mem _ (Nat.mem_divisors_self n hn.ne'))
    have : (2 : ℤ) ∣ 2 ^ n := ⟨2 ^ (n - 1), by rw [← pow_succ']; congr 1; omega⟩
    omega
  refine ⟨hord, ?_⟩
  rw [← hord]; exact cyc_valuation_e hp hp2

/-- **nw:lem:cyc, the non-primitive prime.** A prime `p ∣ Φ_n(2)` with `p ∣ n` (`n ≥ 2`) has
`v_p(Φ_n(2)) = 1` and `n = ord_p(2) p^a` with `a ≥ 1`, and `p` is the largest prime factor of `n`.
Hence `Φ_n(2) = r P_n` with `r ∈ {1, P(n)}`. -/
theorem nonprimitive_part {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hpd : (p : ℤ) ∣ Phi2 n)
    (hpn : p ∣ n) :
    multiplicity (p : ℤ) (Phi2 n) = 1 ∧ (∃ a, 1 ≤ a ∧ n = ordTwo p * p ^ a) ∧
      ∀ r, r.Prime → r ∣ n → r ≤ p := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : (2 : ℤ) ∣ 2 ^ n - 1 := by
      rw [← prod_Phi2 hn]
      exact hpd.trans (dvd_prod_of_mem _ (Nat.mem_divisors_self n hn.ne'))
    have : (2 : ℤ) ∣ 2 ^ n := ⟨2 ^ (n - 1), by rw [← pow_succ']; congr 1; omega⟩
    omega
  have hv := cyc_valuation hp hp2 hn
  have hpos : 1 ≤ multiplicity (p : ℤ) (Phi2 n) := by
    have := Fact.mk hp
    have hne : (Phi2 n).toNat ≠ 0 := by have := Phi2_pos n; omega
    have h1 : ((Phi2 n).toNat : ℤ) = Phi2 n := Int.toNat_of_nonneg (Phi2_pos n).le
    have h2 : p ∣ (Phi2 n).toNat := by rw [← Int.natCast_dvd_natCast, h1]; exact hpd
    rw [← h1, Int.natCast_multiplicity]
    exact (multiplicity_dvd_iff_le hne).mp (by simpa using h2)
  have hne : n ≠ ordTwo p := by
    rintro rfl; exact not_dvd_ordTwo hp hp2 hpn
  rw [predicted, if_neg hne, zero_add] at hv
  split_ifs at hv with hex
  · refine ⟨hv, hex, ?_⟩
    obtain ⟨a, _, rfl⟩ := hex
    intro r hr hrn
    rcases (Nat.Prime.dvd_mul hr).mp hrn with h | h
    · have h1 := Nat.le_of_dvd (ordTwo_pos hp hp2) h
      have h2 := Nat.le_of_dvd (by have := hp.two_le; omega) (ordTwo_dvd hp hp2)
      omega
    · exact Nat.le_of_eq ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h))
  · omega

end NonWieferich
