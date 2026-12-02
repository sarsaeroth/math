import Witness
import PastenC2

/-!
# Non-Wieferich primes: lifting the exponent and powerful values of `2^n - 1`

`d_p = ord_p(2)` (`ordTwo p`), `w_p = v_p(2^{d_p} - 1)` (`wTwo p`); `p` is non-Wieferich iff `w_p = 1`.

* `lte` (nw:lem:lte): for an odd prime `p` and `d_p ∣ n ≠ 0`, `v_p(2^n - 1) = w_p + v_p(n)`.
* `dvd_two_pow_sub_one_iff`: `p ∣ 2^n - 1 ↔ d_p ∣ n`.
* `mem_E_iff` (nw:thm:E): `2^n - 1` is powerful iff every non-Wieferich odd prime `q` with
  `d_q ∣ n` divides `n`; `E_of_finite` (if the non-Wieferich primes are finite with product `Q`,
  every multiple of `Q` is in `E`) and `not_mem_E_of_infinite` (if they are infinite, every
  `aℤ_{>0}` meets the complement of `E`).
* `chain_step` (nw:thm:chain, first statement): if `n ∈ E` and `m ∣ n` then every non-Wieferich
  `q` with `d_q ∣ m` divides `n`.
* `sdc2d` (nw:thm:sdc2(d) as stated in the preprint): `n` odd, `M_n = pq`, `p < q` primes,
  `q > np²(n + 2p)` ⇒ `m_n = np²`; the hypothesis `gcd(n, 2p) = 1` of `C2d_min_norm` is derived
  from `lte`.
-/

namespace NonWieferich

/-- `d_p = ord_p(2)`. -/
noncomputable def ordTwo (p : ℕ) : ℕ := orderOf (2 : ZMod p)

/-- `w_p = v_p(2^{d_p} - 1)`. -/
noncomputable def wTwo (p : ℕ) : ℕ := multiplicity p (2 ^ ordTwo p - 1)

/-- `2^n - 1` is powerful. -/
def Powerful (N : ℕ) : Prop := ∀ p, p.Prime → p ∣ N → p ^ 2 ∣ N

/-- `E = {n ≥ 1 : 2^n - 1 is powerful}`. -/
def Eset : Set ℕ := {n | 1 ≤ n ∧ Powerful (2 ^ n - 1)}

lemma two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have h0' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
  rw [ZMod.natCast_eq_zero_iff] at h0'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h0')

lemma ordTwo_pos {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 0 < ordTwo p := by
  have := Fact.mk hp
  exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p - 1, by have := hp.two_le; omega, ZMod.pow_card_sub_one_eq_one (two_ne_zero_zmod hp hp2)⟩)

lemma ordTwo_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ordTwo p ∣ p - 1 := by
  have := Fact.mk hp
  exact ZMod.orderOf_dvd_card_sub_one (two_ne_zero_zmod hp hp2)

lemma dvd_two_pow_sub_one_iff {p : ℕ} (n : ℕ) : p ∣ 2 ^ n - 1 ↔ ordTwo p ∣ n := by
  rw [pow_sub_one_dvd_iff n (by norm_num), ordTwo, orderOf_dvd_iff_pow_eq_one]
  push_cast; rfl

lemma not_dvd_ordTwo {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ ordTwo p := by
  intro h
  have h1 := Nat.le_of_dvd (ordTwo_pos hp hp2) h
  have h2 := Nat.le_of_dvd (by have := hp.two_le; omega) (ordTwo_dvd hp hp2)
  have := hp.two_le
  omega

/-- **Lemma nw:lem:lte (lifting the exponent).** For an odd prime `p` and `d_p ∣ n ≠ 0`:
`v_p(2^n - 1) = w_p + v_p(n)`. -/
theorem lte {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : ordTwo p ∣ n) (hn : n ≠ 0) :
    multiplicity p (2 ^ n - 1) = wTwo p + multiplicity p n := by
  have := Fact.mk hp
  set d := ordTwo p
  obtain ⟨k, rfl⟩ := hd
  have hk : k ≠ 0 := by rintro rfl; simp at hn
  have hd0 := ordTwo_pos hp hp2
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have h1 : 1 < 2 ^ d := Nat.one_lt_two_pow (by omega)
  have hxy : p ∣ 2 ^ d - 1 := (dvd_two_pow_sub_one_iff d).mpr dvd_rfl
  have hx : ¬ p ∣ 2 ^ d := by
    intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have key := Nat.multiplicity_pow_sub_pow hodd h1 (y := 1) (by simpa using hxy) hx hk
  rw [one_pow, ← pow_mul] at key
  rw [key, wTwo]
  congr 1
  rw [multiplicity_mul (Nat.prime_iff.mp hp)
    (Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, by positivity⟩),
    multiplicity_eq_zero_of_not_dvd (not_dvd_ordTwo hp hp2), zero_add]

lemma two_pow_sub_one_ne_zero {n : ℕ} (hn : 1 ≤ n) : 2 ^ n - 1 ≠ 0 := by
  have := Nat.one_lt_two_pow (n := n) (by omega); omega

/-- `p² ∣ 2^n - 1 ↔ w_p + v_p(n) ≥ 2`, for `p ∣ 2^n - 1` odd. -/
lemma sq_dvd_iff {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : ordTwo p ∣ n) (hn : 1 ≤ n) :
    p ^ 2 ∣ 2 ^ n - 1 ↔ 2 ≤ wTwo p + multiplicity p n := by
  have := Fact.mk hp
  rw [← lte hp hp2 hd (by omega), multiplicity_dvd_iff_le (two_pow_sub_one_ne_zero hn)]

lemma one_le_wTwo {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 1 ≤ wTwo p := by
  have := Fact.mk hp
  rw [wTwo, ← multiplicity_dvd_iff_le (two_pow_sub_one_ne_zero (ordTwo_pos hp hp2)), pow_one]
  exact (dvd_two_pow_sub_one_iff _).mpr dvd_rfl

/-- **Theorem nw:thm:E.** `n ∈ E` iff every odd non-Wieferich prime `q` with `d_q ∣ n` divides `n`. -/
theorem mem_E_iff {n : ℕ} (hn : 1 ≤ n) :
    n ∈ Eset ↔ ∀ q, q.Prime → q ≠ 2 → wTwo q = 1 → ordTwo q ∣ n → q ∣ n := by
  constructor
  · rintro ⟨_, hpow⟩ q hq hq2 hw hd
    have h2 := hpow q hq ((dvd_two_pow_sub_one_iff n).mpr hd)
    rw [sq_dvd_iff hq hq2 hd hn, hw] at h2
    have := Fact.mk hq
    have : 1 ≤ multiplicity q n := by omega
    rw [← multiplicity_dvd_iff_le (by omega), pow_one] at this
    exact this
  · intro h
    refine ⟨hn, fun p hp hpd => ?_⟩
    have hp2 : p ≠ 2 := by rintro rfl; exact two_pow_sub_one_odd n hn hpd
    have hd := (dvd_two_pow_sub_one_iff n).mp hpd
    rw [sq_dvd_iff hp hp2 hd hn]
    have hw := one_le_wTwo hp hp2
    by_cases hw1 : wTwo p = 1
    · have := Fact.mk hp
      have hpn := h p hp hp2 hw1 hd
      have : 1 ≤ multiplicity p n := by
        rw [← multiplicity_dvd_iff_le (by omega), pow_one]; exact hpn
      omega
    · omega

/-- **nw:thm:E, finite case.** If every odd non-Wieferich prime divides `Q`, then every
`n = Qj ≥ 1` lies in `E`. -/
theorem E_of_finite {Q : ℕ} (hQ : ∀ q, q.Prime → q ≠ 2 → wTwo q = 1 → q ∣ Q) {j : ℕ}
    (hj : 1 ≤ Q * j) : Q * j ∈ Eset :=
  (mem_E_iff hj).mpr fun q hq hq2 hw _ => (hQ q hq hq2 hw).trans (dvd_mul_right _ _)

/-- **nw:thm:E, infinite case.** If the odd non-Wieferich primes are not all divisors of `a ≥ 1`
(in particular if there are infinitely many), then some multiple of `a` is not in `E`. -/
theorem not_mem_E_of_infinite {a : ℕ} (ha : 1 ≤ a) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hw : wTwo q = 1) (hqa : ¬ q ∣ a) : a * ordTwo q ∉ Eset := by
  have hd := ordTwo_pos hq hq2
  rw [mem_E_iff (Nat.one_le_iff_ne_zero.mpr (by positivity))]
  intro h
  have := h q hq hq2 hw (dvd_mul_left _ _)
  rcases (Nat.Prime.dvd_mul hq).mp this with h' | h'
  · exact hqa h'
  · exact not_dvd_ordTwo hq hq2 h'

theorem F_infinite_iff_no_progression :
    (∀ a, 1 ≤ a → ∃ n, a ∣ n ∧ 1 ≤ n ∧ n ∉ Eset) ↔
      ∀ Q, 1 ≤ Q → ∃ q, q.Prime ∧ q ≠ 2 ∧ wTwo q = 1 ∧ ¬ q ∣ Q := by
  constructor
  · intro h Q hQ
    by_contra hall
    push Not at hall
    · obtain ⟨n, ⟨j, rfl⟩, hn1, hn⟩ := h Q hQ
      exact hn (E_of_finite (fun q hq hq2 hw => by
        by_contra hc; exact hc (hall q hq hq2 hw)) hn1)
  · intro h a ha
    obtain ⟨q, hq, hq2, hw, hqa⟩ := h a ha
    refine ⟨a * ordTwo q, dvd_mul_right _ _, ?_, not_mem_E_of_infinite ha hq hq2 hw hqa⟩
    have := ordTwo_pos hq hq2
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)

/-- **nw:thm:chain, the closure step.** If `n ∈ E`, `m ∣ n`, and `q` is an odd non-Wieferich
prime with `d_q ∣ m`, then `q ∣ n`; hence `lcm(m, ∏{q ∈ F : d_q ∣ m}) ∣ n`, and by induction
`E ∩ aℤ ⊆ m_kℤ` for every term `m_k` of the closure chain. -/
theorem chain_step {n m : ℕ} (hn : n ∈ Eset) (hm : m ∣ n) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hw : wTwo q = 1) (hd : ordTwo q ∣ m) : q ∣ n :=
  (mem_E_iff hn.1).mp hn q hq hq2 hw (hd.trans hm)

/-- The hypotheses of nw:thm:sdc2(d) give `gcd(n, 2p) = 1` and `2^n - 1 = pq` in `ℤ`. -/
lemma sdc2_aux (n : ℕ) (hn : 1 ≤ n) (hodd : Odd n) (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (h : 2 ^ n - 1 = p * q) :
    IsCoprime (n : ℤ) (2 * (p : ℤ)) ∧ (2 : ℤ) ^ n - 1 = p * q := by
  have hp2 : p ≠ 2 := by
    rintro rfl; exact two_pow_sub_one_odd n hn (h ▸ dvd_mul_right 2 q)
  have hpn : ¬ p ∣ n := by
    intro hpn
    have := Fact.mk hp
    have hd : ordTwo p ∣ n := (dvd_two_pow_sub_one_iff n).mp (h ▸ dvd_mul_right p q)
    have h2 : p ^ 2 ∣ 2 ^ n - 1 := by
      rw [sq_dvd_iff hp hp2 hd hn]
      have := one_le_wTwo hp hp2
      have : 1 ≤ multiplicity p n := by
        rw [← multiplicity_dvd_iff_le (by omega), pow_one]; exact hpn
      omega
    rw [h, pow_two] at h2
    have := Nat.dvd_of_mul_dvd_mul_left hp.pos h2
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp this
    omega
  have hcop : IsCoprime (n : ℤ) (2 * (p : ℤ)) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime n (2 * p) := by
      apply Nat.Coprime.mul_right
      · exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
          (by have := Nat.odd_iff.mp hodd; omega)).symm
      · exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn))
    exact_mod_cast this
  have h' : (2 : ℤ) ^ n - 1 = p * q := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have : ((2 ^ n - 1 : ℕ) : ℤ) = ((p * q : ℕ) : ℤ) := by rw [h]
    push_cast [Nat.cast_sub h1] at this; exact this
  exact ⟨hcop, h'⟩

/-- **nw:thm:sdc2(d)** in the form stated in the preprint: `n` odd, `M_n = pq` with primes
`p < q`, and `q > np²(n + 2p)`. Then every `ψ ∈ T(1, M_n)` with `t ≠ 0` has `‖ψ‖ ≥ np²`, and
`‖ψ*‖ = np²`. (`p ∤ n` follows from `lte`: otherwise `v_p(M_n) ≥ 2`.) -/
theorem sdc2d (n : ℕ) (hn : 1 ≤ n) (hodd : Odd n) (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (h : 2 ^ n - 1 = p * q) (hbig : (n : ℤ) * p ^ 2 * (n + 2 * p) < q) :
    (∀ ψ ∈ PastenT n p q, ψ.1 ≠ 0 → (n : ℤ) * p ^ 2 ≤ supNorm ψ) ∧
      psiStar n p ∈ PastenT n p q ∧ supNorm (psiStar n p) = (n : ℤ) * p ^ 2 := by
  obtain ⟨hcop, h'⟩ := sdc2_aux n hn hodd p q hp hq hpq h
  exact C2d_min_norm n hn p q h' (by exact_mod_cast hp.two_le) (by exact_mod_cast hq.pos) hcop
    hbig

/-- **nw:thm:sdc2(d), uniqueness.** Under the preprint's hypotheses, `m_n = np²` is attained only
by `±ψ*`. -/
theorem sdc2d_unique (n : ℕ) (hn : 1 ≤ n) (hodd : Odd n) (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (h : 2 ^ n - 1 = p * q) (hbig : (n : ℤ) * p ^ 2 * (n + 2 * p) < q)
    (ψ : ℤ × ℤ × ℤ) (hψ : ψ ∈ PastenT n p q) (hnorm : supNorm ψ = (n : ℤ) * p ^ 2) :
    ψ = psiStar n p ∨ ψ = -psiStar n p := by
  obtain ⟨hcop, h'⟩ := sdc2_aux n hn hodd p q hp hq hpq h
  exact C2d_unique n hn p q h' (by exact_mod_cast hp.two_le) (by exact_mod_cast hq.pos) hcop hbig
    ψ hψ hnorm

/-- The Leibniz map `D_c(N) = Σ_{p ∣ N} c_p v_p(N) N/p` (integer weights `c`). -/
noncomputable def leibniz (c : ℕ → ℤ) (N : ℕ) : ℤ :=
  ∑ p ∈ N.primeFactors, c p * (multiplicity p N : ℤ) * ((N / p : ℕ) : ℤ)

/-- Every term of `D_c(N)` is divisible by `q^{v_q(N) - 1}`. -/
lemma pow_dvd_leibniz {q : ℕ} (hq : q.Prime) (c : ℕ → ℤ) {N : ℕ} (hN : N ≠ 0) :
    ((q : ℤ) ^ (multiplicity q N - 1)) ∣ leibniz c N := by
  have := Fact.mk hq
  apply Finset.dvd_sum
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpN := Nat.dvd_of_mem_primeFactors hp
  apply Dvd.dvd.mul_left
  have hqv : q ^ multiplicity q N ∣ N := pow_multiplicity_dvd q N
  have key : q ^ (multiplicity q N - 1) ∣ N / p := by
    by_cases hpq : p = q
    · subst hpq
      have hv : 1 ≤ multiplicity p N := by
        rw [← multiplicity_dvd_iff_le hN, pow_one]; exact hpN
      rw [Nat.dvd_div_iff_mul_dvd hpN, ← pow_succ']
      exact (pow_dvd_pow _ (by omega)).trans hqv
    · rw [Nat.dvd_div_iff_mul_dvd hpN]
      have hcop : Nat.Coprime p (q ^ (multiplicity q N - 1)) :=
        Nat.Coprime.pow_right _ ((Nat.coprime_primes hpp hq).mpr hpq)
      exact hcop.mul_dvd_of_dvd_of_dvd hpN ((pow_dvd_pow _ (Nat.sub_le _ _)).trans hqv)
  exact_mod_cast key

/-- **ba:thm:additive(a).** Let `q` be an odd prime, `d = ord_q(2)`. If the Leibniz map `D_c` is
additive on `1 + M_d = 2^d`, i.e. `D_c(M_d) = d 2^{d-1} c_2`, then `q^{w_q - 1} ∣ c_2`. -/
theorem additive_a {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (c : ℕ → ℤ)
    (hadd : leibniz c (2 ^ ordTwo q - 1) = (ordTwo q : ℤ) * 2 ^ (ordTwo q - 1) * c 2) :
    (q : ℤ) ^ (wTwo q - 1) ∣ c 2 := by
  have hd := ordTwo_pos hq hq2
  have h := pow_dvd_leibniz hq c (two_pow_sub_one_ne_zero hd)
  rw [hadd, ← wTwo] at h
  have hcop : IsCoprime ((q : ℤ) ^ (wTwo q - 1)) ((ordTwo q : ℤ) * 2 ^ (ordTwo q - 1)) := by
    apply IsCoprime.pow_left
    have hqz := Nat.prime_iff_prime_int.mp hq
    apply IsCoprime.mul_right
    · exact (Prime.coprime_iff_not_dvd hqz).mpr (by exact_mod_cast not_dvd_ordTwo hq hq2)
    · apply IsCoprime.pow_right
      exact (Prime.coprime_iff_not_dvd hqz).mpr (by
        intro h2
        have : q ∣ 2 := by exact_mod_cast h2
        exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this))
  exact hcop.dvd_of_dvd_mul_left h

end NonWieferich
