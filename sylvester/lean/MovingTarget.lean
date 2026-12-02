import Sylvester

/-!
# The moving-target theorem (ar:lem:chain, ar:prop:orbit, ar:thm:mt, ar:cor:lift)

For a prime `p` and `a ∈ ℤ` put `δ(a) = (a - a^p)/p` (`delta`, exact by Fermat) and
`Γ(a) = (f(a^p) - f(a)^p)/p` (`Gam`, exact). Along the orbit `y_k = f^k(x)` of a seed `x` put
`A_0 = 1, A_{k+1} = (2y_k - 1)A_k` and `B_0 = 0, B_{k+1} = (2y_k - 1)B_k + Γ(y_k)`, so that
`A_k = ∏_{j<k}(2y_j - 1)`, `B_k = Σ_{i<k} Γ(y_i)∏_{i<j<k}(2y_j - 1)` (the paper's `A_m, B_m` with
`m = k + 1`).

* `chain_rule` (ar:lem:chain): `δ(f(a)) = (a + a^p - 1)δ(a) + Γ(a)` exactly.
* `Gam_congr`: `Γ(a) mod p` depends only on `a mod p`; `AB_congr`: so do `A_k, B_k mod p`.
* `delta_orbit` (ar:prop:orbit): `δ(y_k) ≡ A_k δ(x) + B_k (mod p)`.
* `moving_target` (ar:thm:mt, (mt)): for `p ∣ s_m`, `m ≥ 2`:
  `s_m/p ≡ -2A_m q_p(2) + B_m (mod p)`; `moving_target_generic` (a); `critical_sq` and
  `critical_orbit` (b).
* `bad_lift` (ar:cor:lift): `f^{m-1}(2 + pt)/p ≡ A_m(t - 2q_p(2)) + B_m (mod p)`, and
  `bad_lift_iff`: `p² ∣ f^{m-1}(2 + pt) ↔ A_m t ≡ 2A_m q_p(2) - B_m (mod p)` (exactly one class
  `t mod p` when `p ∤ A_m`).
-/

namespace Sylvester

open NonWieferich

variable {p : ℕ} [hp : Fact p.Prime]

lemma pow_p_modEq (a : ℤ) : a ^ p ≡ a [ZMOD p] := by
  rw [← ZMod.intCast_eq_intCast_iff]; push_cast; exact ZMod.pow_card _

/-- `δ(a) = (a - a^p)/p`. -/
def delta (p : ℕ) (a : ℤ) : ℤ := (a - a ^ p) / p

/-- `Γ(a) = (f(a^p) - f(a)^p)/p`. -/
def Gam (p : ℕ) (a : ℤ) : ℤ := (f (a ^ p) - f a ^ p) / p

lemma p_mul_delta (a : ℤ) : (p : ℤ) * delta p a = a - a ^ p :=
  Int.mul_ediv_cancel' (Int.ModEq.dvd (pow_p_modEq a))

lemma p_mul_Gam (a : ℤ) : (p : ℤ) * Gam p a = f (a ^ p) - f a ^ p := by
  apply Int.mul_ediv_cancel'
  exact Int.ModEq.dvd ((pow_p_modEq (f a)).trans (f_modEq (pow_p_modEq a)).symm)

lemma p_ne_zero' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero

/-- **ar:lem:chain (exact chain rule).** `δ(f(a)) = (a + a^p - 1)δ(a) + Γ(a)`. -/
theorem chain_rule (a : ℤ) : delta p (f a) = (a + a ^ p - 1) * delta p a + Gam p a := by
  apply mul_left_cancel₀ (p_ne_zero' (p := p))
  rw [p_mul_delta, mul_add, mul_left_comm, p_mul_delta, p_mul_Gam]
  unfold f; ring

lemma chain_rule_mod (a : ℤ) :
    delta p (f a) ≡ (2 * a - 1) * delta p a + Gam p a [ZMOD p] := by
  rw [chain_rule]
  refine Int.ModEq.add_right _ (Int.ModEq.mul_right _ ?_)
  have := (pow_p_modEq (p := p) a).add_left a |>.sub_right 1
  rw [show a + a - 1 = 2 * a - 1 by ring] at this; exact this

/-- `Γ(a) mod p` depends only on `a mod p`. -/
theorem Gam_congr {a b : ℤ} (h : a ≡ b [ZMOD p]) : Gam p a ≡ Gam p b [ZMOD p] := by
  have hd : (p : ℤ) ∣ a - b := (Int.ModEq.dvd h.symm)
  have h1 : ((p : ℤ) ^ 2) ∣ a ^ p - b ^ p := by
    have := dvd_sub_pow_of_dvd_sub hd 1; simpa using this
  have h2 : ((p : ℤ) ^ 2) ∣ f a ^ p - f b ^ p := by
    have hf : (p : ℤ) ∣ f a - f b := Int.ModEq.dvd (f_modEq h).symm
    have := dvd_sub_pow_of_dvd_sub hf 1; simpa using this
  have h3 : ((p : ℤ) ^ 2) ∣ f (a ^ p) - f (b ^ p) :=
    Int.ModEq.dvd (f_modEq (Int.modEq_iff_dvd.mpr h1))
  rw [Int.modEq_iff_dvd]
  have key : (p : ℤ) * (Gam p b - Gam p a) =
      (f (b ^ p) - f (a ^ p)) - (f b ^ p - f a ^ p) := by
    rw [mul_sub, p_mul_Gam, p_mul_Gam]; ring
  have : (p : ℤ) * p ∣ (p : ℤ) * (Gam p b - Gam p a) := by
    rw [key, ← pow_two]
    refine dvd_sub ?_ ?_
    · rw [← neg_sub]; exact (dvd_neg).mpr h3
    · rw [← neg_sub]; exact (dvd_neg).mpr h2
  exact (mul_dvd_mul_iff_left p_ne_zero').mp this

/-- The orbit `y_k = f^k(x)`. -/
def orb (x : ℤ) : ℕ → ℤ
  | 0 => x
  | k + 1 => f (orb x k)

/-- `A_k`. -/
def Aseq (x : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => (2 * orb x k - 1) * Aseq x k

/-- `B_k`. -/
def Bseq (p : ℕ) (x : ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => (2 * orb x k - 1) * Bseq p x k + Gam p (orb x k)

lemma orb_two (k : ℕ) : orb 2 k = sylv (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [orb, ih]; exact (sylv_succ (by omega)).symm

lemma orb_congr {x x' m : ℤ} (h : x ≡ x' [ZMOD m]) (k : ℕ) : orb x k ≡ orb x' k [ZMOD m] := by
  induction k with
  | zero => exact h
  | succ k ih => exact f_modEq ih

/-- `A_k, B_k mod p` depend only on the seed mod `p`. -/
theorem AB_congr {x x' : ℤ} (h : x ≡ x' [ZMOD p]) (k : ℕ) :
    Aseq x k ≡ Aseq x' k [ZMOD p] ∧ Bseq p x k ≡ Bseq p x' k [ZMOD p] := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have ho := orb_congr h k
    have h2 : 2 * orb x k - 1 ≡ 2 * orb x' k - 1 [ZMOD p] := (ho.mul_left 2).sub_right 1
    exact ⟨h2.mul ih.1, (h2.mul ih.2).add (Gam_congr ho)⟩

/-- **ar:prop:orbit.** `δ(y_k) ≡ A_k δ(x) + B_k (mod p)`. -/
theorem delta_orbit (x : ℤ) (k : ℕ) :
    delta p (orb x k) ≡ Aseq x k * delta p x + Bseq p x k [ZMOD p] := by
  induction k with
  | zero => simp [orb, Aseq, Bseq]
  | succ k ih =>
    refine (chain_rule_mod (orb x k)).trans ?_
    have := (ih.mul_left (2 * orb x k - 1)).add_right (Gam p (orb x k))
    have e : (2 * orb x k - 1) * (Aseq x k * delta p x + Bseq p x k) + Gam p (orb x k) =
        Aseq x (k + 1) * delta p x + Bseq p x (k + 1) := by simp only [Aseq, Bseq]; ring
    rw [e] at this; exact this

/-- If `p ∣ y`, then `δ(y) ≡ y/p (mod p)`. -/
lemma delta_of_dvd {y : ℤ} (hy : (p : ℤ) ∣ y) : delta p y ≡ y / p [ZMOD p] := by
  obtain ⟨t, rfl⟩ := hy
  have hp2 := hp.out.two_le
  rw [Int.mul_ediv_cancel_left _ p_ne_zero']
  rw [Int.modEq_iff_dvd]
  refine ⟨(p : ℤ) ^ (p - 2) * t ^ p, ?_⟩
  apply mul_left_cancel₀ (p_ne_zero' (p := p))
  have e := p_mul_delta (p := p) (p * t)
  have : ((p : ℤ) * t) ^ p = (p : ℤ) * ((p : ℤ) * ((p : ℤ) ^ (p - 2) * t ^ p)) := by
    rw [mul_pow, ← mul_assoc, ← mul_assoc, ← pow_two, ← pow_add, show 2 + (p - 2) = p by omega]
    try ring
  rw [mul_sub, e, this]
  try ring

/-- `δ(2) = -2 q_p(2)`. -/
lemma delta_two (hp2 : p ≠ 2) : delta p 2 = -2 * fermatQuotient p 2 := by
  have hp1 := hp.out.one_lt
  have hdiv : (p : ℤ) ∣ (2 : ℤ) ^ (p - 1) - 1 := by
    have := Int.ModEq.pow_card_sub_one_eq_one hp.out (n := 2) (by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp.out).mpr (Ne.symm hp2)
      exact_mod_cast this)
    exact (Int.ModEq.dvd this.symm)
  obtain ⟨c, hc⟩ := hdiv
  have hq : fermatQuotient p 2 = c := by
    rw [fermatQuotient, hc, Int.mul_ediv_cancel_left _ p_ne_zero']
  apply mul_left_cancel₀ (p_ne_zero' (p := p))
  rw [p_mul_delta, hq]
  have : (2 : ℤ) ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ']; congr 1; omega
  rw [this]; linear_combination -2 * hc

lemma sq_dvd_iff_dvd_div {y : ℤ} (hy : (p : ℤ) ∣ y) : (p : ℤ) ^ 2 ∣ y ↔ (p : ℤ) ∣ y / p := by
  obtain ⟨t, rfl⟩ := hy
  rw [Int.mul_ediv_cancel_left _ p_ne_zero', pow_two]
  exact mul_dvd_mul_iff_left p_ne_zero'

/-- **ar:thm:mt, the identity (mt).** For an odd prime `p ∣ s_m`, `m ≥ 2`:
`s_m/p ≡ -2A_m q_p(2) + B_m (mod p)` (seed `2`; `A_m = Aseq 2 (m-1)`, `B_m = Bseq p 2 (m-1)`). -/
theorem moving_target (hp2 : p ≠ 2) {m : ℕ} (hm : 2 ≤ m) (h : (p : ℤ) ∣ sylv m) :
    sylv m / p ≡ -2 * Aseq 2 (m - 1) * fermatQuotient p 2 + Bseq p 2 (m - 1) [ZMOD p] := by
  have ho : orb 2 (m - 1) = sylv m := by rw [orb_two]; congr 1; omega
  have := delta_orbit (p := p) 2 (m - 1)
  rw [ho, delta_two hp2] at this
  rw [show Aseq 2 (m - 1) * (-2 * fermatQuotient p 2) = -2 * Aseq 2 (m - 1) * fermatQuotient p 2
    by ring] at this
  exact (delta_of_dvd h).symm.trans this

/-- **ar:thm:mt(a), generic case.** If `p ∤ A_m` (odd `p ∣ s_m`, `m ≥ 2`), then `p² ∣ s_m` iff
`q_p(2) ≡ τ_p = B_m/(2A_m) (mod p)`. -/
theorem moving_target_generic (hp2 : p ≠ 2) {m : ℕ} (hm : 2 ≤ m) (h : (p : ℤ) ∣ sylv m)
    (hA : ¬ (p : ℤ) ∣ Aseq 2 (m - 1)) :
    (p : ℤ) ^ 2 ∣ sylv m ↔
      ((fermatQuotient p 2 : ℤ) : ZMod p) = (Bseq p 2 (m - 1) : ZMod p) / (2 * Aseq 2 (m - 1)) := by
  rw [sq_dvd_iff_dvd_div h, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (moving_target hp2 hm h)]
  have hA' : ((Aseq 2 (m - 1) : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h0')
  push_cast
  rw [eq_div_iff (mul_ne_zero h2 hA')]
  constructor
  · intro e; linear_combination -e
  · intro e; linear_combination -e

/-- **ar:thm:mt(b), critical case, first step.** If `p ∣ 2s_i - 1` (`i ≥ 1`), then
`p² ∣ 4s_{i+1} - 3`, i.e. `s_{i+1} ≡ f(1/2) = 3/4 (mod p²)`. -/
theorem critical_sq {i : ℕ} (hi : 1 ≤ i) (h : (p : ℤ) ∣ 2 * sylv i - 1) :
    (p : ℤ) ^ 2 ∣ 4 * sylv (i + 1) - 3 := by
  rw [four_mul_sub_three hi]; exact pow_dvd_pow_of_dvd h 2

/-- **ar:thm:mt(b), critical case.** If `p` is odd, `p ∣ 2s_i - 1` (`i ≥ 1`), and `z` is any
integer with `4z ≡ 3 (mod p²)` (i.e. `z ≡ c₁`), then `s_{i+1+j} ≡ f^j(z) (mod p²)` for all `j`:
so `s_m ≡ c_k (mod p²)`, independently of `q_p(2)`. -/
theorem critical_orbit (hp2 : p ≠ 2) {i : ℕ} (hi : 1 ≤ i) (h : (p : ℤ) ∣ 2 * sylv i - 1)
    {z : ℤ} (hz : (p : ℤ) ^ 2 ∣ 4 * z - 3) (j : ℕ) :
    sylv (i + 1 + j) ≡ orb z j [ZMOD (p : ℤ) ^ 2] := by
  have h1 := critical_sq hi h
  have hcop : IsCoprime ((p : ℤ) ^ 2) 4 := by
    apply IsCoprime.pow_left
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    apply IsCoprime.pow_right
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime p 2 := (Nat.coprime_primes hp.out Nat.prime_two).mpr hp2
    exact_mod_cast this
  have hs : sylv (i + 1) ≡ z [ZMOD (p : ℤ) ^ 2] := by
    rw [Int.modEq_iff_dvd]
    have : (p : ℤ) ^ 2 ∣ 4 * (z - sylv (i + 1)) := by
      have := dvd_sub hz h1; rw [show 4 * z - 3 - (4 * sylv (i + 1) - 3) =
        4 * (z - sylv (i + 1)) by ring] at this; exact this
    exact hcop.dvd_of_dvd_mul_left this
  have e : ∀ j, orb (sylv (i + 1)) j = sylv (i + 1 + j) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [orb, ih, ← add_assoc]; exact (sylv_succ (by omega)).symm
  rw [← e]
  exact orb_congr hs j

/-- **ar:cor:lift (the bad lift).** For an odd prime `p ∣ s_m` (`m ≥ 2`) and `t ∈ ℤ`, the seed
`x = 2 + pt` has `p ∣ f^{m-1}(x)` and `f^{m-1}(x)/p ≡ A_m(t - 2q_p(2)) + B_m (mod p)`. -/
theorem bad_lift (hp2 : p ≠ 2) {m : ℕ} (hm : 2 ≤ m) (h : (p : ℤ) ∣ sylv m) (t : ℤ) :
    (p : ℤ) ∣ orb (2 + p * t) (m - 1) ∧
      orb (2 + p * t) (m - 1) / p ≡
        Aseq 2 (m - 1) * (t - 2 * fermatQuotient p 2) + Bseq p 2 (m - 1) [ZMOD p] := by
  have hx : 2 + p * t ≡ 2 [ZMOD p] := by
    rw [Int.modEq_iff_dvd]; exact ⟨-t, by ring⟩
  have ho : orb 2 (m - 1) = sylv m := by rw [orb_two]; congr 1; omega
  have hdiv : (p : ℤ) ∣ orb (2 + p * t) (m - 1) := by
    have := orb_congr hx (m - 1)
    rw [ho] at this
    have h3 := dvd_sub h (Int.ModEq.dvd this)
    rwa [sub_sub_cancel] at h3
  refine ⟨hdiv, ?_⟩
  -- `δ(2 + pt) ≡ δ(2) + t`
  have hd : delta p (2 + p * t) ≡ delta p 2 + t [ZMOD p] := by
    rw [Int.modEq_iff_dvd]
    have h2 : (p : ℤ) ^ 2 ∣ (2 + p * t) ^ p - 2 ^ p := by
      have := dvd_sub_pow_of_dvd_sub (p := p) (a := 2 + p * t) (b := 2) ⟨t, by ring⟩ 1
      simpa using this
    have key : (p : ℤ) * (delta p 2 + t - delta p (2 + p * t)) = (2 + p * t) ^ p - 2 ^ p := by
      rw [mul_sub, mul_add, p_mul_delta, p_mul_delta]; ring
    have : (p : ℤ) * p ∣ (p : ℤ) * (delta p 2 + t - delta p (2 + p * t)) := by
      rw [key, ← pow_two]; exact h2
    exact (mul_dvd_mul_iff_left p_ne_zero').mp this
  obtain ⟨hA, hB⟩ := AB_congr hx (m - 1)
  have := delta_orbit (p := p) (2 + p * t) (m - 1)
  refine (delta_of_dvd hdiv).symm.trans (this.trans ?_)
  rw [delta_two hp2] at hd
  have := (hA.mul hd).add hB
  rw [show Aseq 2 (m - 1) * (-2 * fermatQuotient p 2 + t) =
    Aseq 2 (m - 1) * (t - 2 * fermatQuotient p 2) by ring] at this
  exact this

/-- **ar:cor:lift, the bad class.** `p² ∣ f^{m-1}(2 + pt) ↔ A_m t ≡ 2A_m q_p(2) - B_m (mod p)`;
when `p ∤ A_m` this singles out exactly one class `t mod p`. -/
theorem bad_lift_iff (hp2 : p ≠ 2) {m : ℕ} (hm : 2 ≤ m) (h : (p : ℤ) ∣ sylv m) (t : ℤ) :
    (p : ℤ) ^ 2 ∣ orb (2 + p * t) (m - 1) ↔
      Aseq 2 (m - 1) * t ≡ 2 * Aseq 2 (m - 1) * fermatQuotient p 2 - Bseq p 2 (m - 1) [ZMOD p] := by
  obtain ⟨hdiv, hcong⟩ := bad_lift hp2 hm h t
  rw [sq_dvd_iff_dvd_div hdiv, ← Int.modEq_zero_iff_dvd]
  constructor
  · intro h0
    have := hcong.symm.trans h0
    have := this.add_right (2 * Aseq 2 (m - 1) * fermatQuotient p 2 - Bseq p 2 (m - 1))
    simp only [zero_add] at this
    rw [show Aseq 2 (m - 1) * (t - 2 * fermatQuotient p 2) + Bseq p 2 (m - 1) +
      (2 * Aseq 2 (m - 1) * fermatQuotient p 2 - Bseq p 2 (m - 1)) = Aseq 2 (m - 1) * t
      by ring] at this
    exact this
  · intro h1
    refine hcong.trans ?_
    have := (h1.sub_right (2 * Aseq 2 (m - 1) * fermatQuotient p 2 - Bseq p 2 (m - 1)))
    rw [sub_self, show Aseq 2 (m - 1) * t - (2 * Aseq 2 (m - 1) * fermatQuotient p 2 -
      Bseq p 2 (m - 1)) = Aseq 2 (m - 1) * (t - 2 * fermatQuotient p 2) + Bseq p 2 (m - 1)
      by ring] at this
    exact this

end Sylvester
