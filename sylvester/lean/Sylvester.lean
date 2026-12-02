import Prop5

/-!
# Sylvester's sequence: basic facts, residues, the Fermat-quotient criterion

`f(x) = x² - x + 1`, `s₁ = 2`, `s_{n+1} = f(s_n)` (`sylv n`, with the dummy value `sylv 0 = 1`).

* `ar:lem:basic`: `sylv_succ_sub_one`, `sylv_succ_sub_one_prod`, `four_mul_sub_three` (a);
  `sylv_modEq_one`, `sylv_coprime` (b); `three_dvd_sylv_iff`, `orderOf_sylv_eq_six`,
  `six_dvd_pred` (c); `sylv_ne_mod`, `sylv_ne_one_mod`, `two_mul_le` (d).
* `ar:thm:residues`: `sylv_mod_eight`, `sylv_mod_nine`.
* `ar:thm:fq`: `fq_valuation` (`v_p(s_{n+1}) = 1 + v_p(q_p(s_n))`), and the congruences
  `fq_tp` (`t_p ≡ q_p(s_{n+1} - 1)`) and `fq_sum` (`t_p ≡ Σ_{k ≤ n} q_p(s_k)`).
-/

namespace Sylvester

open NonWieferich Finset

/-- `f(x) = x² - x + 1`. -/
def f (x : ℤ) : ℤ := x ^ 2 - x + 1

/-- Sylvester's sequence, `s₁ = 2`, `s_{n+1} = f(s_n)` (`sylv 0 = 1` is a dummy value). -/
def sylv : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | (n + 2) => f (sylv (n + 1))

@[simp] lemma sylv_one : sylv 1 = 2 := rfl
lemma sylv_succ {n : ℕ} (hn : 1 ≤ n) : sylv (n + 1) = f (sylv n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rfl
lemma sylv_two : sylv 2 = 3 := rfl
lemma sylv_three : sylv 3 = 7 := rfl

/-- **ar:lem:basic(a).** `s_{n+1} - 1 = s_n(s_n - 1)`. -/
theorem sylv_succ_sub_one {n : ℕ} (hn : 1 ≤ n) : sylv (n + 1) - 1 = sylv n * (sylv n - 1) := by
  rw [sylv_succ hn, f]; ring

/-- **ar:lem:basic(a).** `s_{n+1} - 1 = s_1 s_2 ⋯ s_n`. -/
theorem sylv_succ_sub_one_prod (n : ℕ) (hn : 1 ≤ n) :
    sylv (n + 1) - 1 = ∏ k ∈ Icc 1 n, sylv k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [sylv]; decide
    rw [Finset.prod_Icc_succ_top (by omega), ← ih hpos, sylv_succ_sub_one (by omega),
      sylv_succ hpos]
    simp only [f]; ring

/-- **ar:lem:basic(a).** `4 s_{n+1} - 3 = (2 s_n - 1)²`. -/
theorem four_mul_sub_three {n : ℕ} (hn : 1 ≤ n) :
    4 * sylv (n + 1) - 3 = (2 * sylv n - 1) ^ 2 := by
  rw [sylv_succ hn, f]; ring

lemma f_modEq {a b m : ℤ} (h : a ≡ b [ZMOD m]) : f a ≡ f b [ZMOD m] := by
  unfold f; exact ((h.pow 2).sub h).add_right 1

/-- **ar:lem:basic(b).** `s_n ≡ 1 (mod s_m)` for `1 ≤ m < n`. -/
theorem sylv_modEq_one {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) : sylv n ≡ 1 [ZMOD sylv m] := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sylv_succ (by omega)]
    rcases Nat.lt_or_ge m n with h | h
    · have := f_modEq (ih h); simpa [f] using this
    · have e : m = n := by omega
      subst e
      have : sylv m ≡ 0 [ZMOD sylv m] := Int.modEq_zero_iff_dvd.mpr dvd_rfl
      have := f_modEq this; simpa [f] using this

/-- **ar:lem:basic(b).** The terms are pairwise coprime. -/
theorem sylv_coprime {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) : IsCoprime (sylv m) (sylv n) := by
  obtain ⟨c, hc⟩ := (Int.modEq_iff_dvd.mp (sylv_modEq_one hm hmn).symm)
  exact ⟨-c, 1, by linear_combination hc⟩

lemma sylv_pos (n : ℕ) : 1 ≤ sylv n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [sylv]
    | 1 => simp
    | k + 2 =>
      show 1 ≤ f (sylv (k + 1))
      have := ih (k + 1) (by omega)
      unfold f; nlinarith

lemma sylv_odd {n : ℕ} (hn : 2 ≤ n) : sylv n % 2 = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> first | omega | decide
    rw [sylv_succ (by omega), f]
    have := ih h
    have : (sylv n ^ 2 - sylv n + 1) = sylv n * (sylv n - 1) + 1 := by ring
    rw [this]
    rcases Int.emod_two_eq_zero_or_one (sylv n) with h' | h' <;> simp [Int.add_emod, Int.mul_emod,
      Int.sub_emod, h']

/-- **ar:lem:basic(c).** `3 ∣ s_n` only for `n = 2`. -/
theorem three_dvd_sylv_iff {n : ℕ} (hn : 1 ≤ n) : (3 : ℤ) ∣ sylv n ↔ n = 2 := by
  constructor
  · intro h
    by_contra hne
    rcases Nat.lt_or_ge n 2 with h' | h'
    · have : n = 1 := by omega
      subst this; norm_num at h
    · have hlt : 2 < n := by omega
      have h1 := sylv_modEq_one (by norm_num : 1 ≤ 2) hlt
      rw [sylv_two] at h1
      have h2 : (3 : ℤ) ∣ sylv n - 1 := Int.ModEq.dvd h1.symm
      have : (3 : ℤ) ∣ 1 := by have := dvd_sub h h2; simpa using this
      norm_num at this
  · rintro rfl; rw [sylv_two]

/-- **ar:lem:basic(c).** If `p ∣ s_{n+1}` (`n ≥ 2`, `p` prime), then `s_n` has order `6`
modulo `p`. -/
theorem orderOf_sylv_eq_six {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (h : (p : ℤ) ∣ sylv (n + 1)) :
    orderOf (sylv n : ZMod p) = 6 := by
  have := Fact.mk hp
  set x : ZMod p := ((sylv n : ℤ) : ZMod p)
  have hx : x ^ 2 - x + 1 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
    rw [sylv_succ (by omega), f] at this; push_cast at this; exact this
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := sylv_odd (show 2 ≤ n + 1 by omega)
    have h' : (2 : ℤ) ∣ sylv (n + 1) := by exact_mod_cast h
    omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    have := (three_dvd_sylv_iff (n := n + 1) (by omega)).mp (by exact_mod_cast h)
    omega
  have h3 : x ^ 3 = -1 := by linear_combination (x + 1) * hx
  have h6 : x ^ 6 = 1 := by
    have : x ^ 6 = (x ^ 3) ^ 2 := by ring
    rw [this, h3]; ring
  have two_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h0')
  have three_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have h0' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h0')
  have hd : orderOf x ∣ 6 := orderOf_dvd_of_pow_eq_one h6
  have hn2 : ¬ orderOf x ∣ 2 := by
    intro h2
    have hx2 : x ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp h2
    -- then `x = 2` from `x² - x + 1 = 0`, and `4 = 1`
    have hx' : x = 2 := by linear_combination -hx + hx2
    rw [hx'] at hx2
    apply three_ne; linear_combination hx2
  have hn3 : ¬ orderOf x ∣ 3 := by
    intro h3'
    have : x ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp h3'
    rw [h3] at this
    apply two_ne; linear_combination -this
  have hdivs : orderOf x ∈ Nat.divisors 6 := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
  have : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  rw [this] at hdivs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdivs
  rcases hdivs with h1 | h1 | h1 | h1
  · exact absurd (h1 ▸ one_dvd 2) hn2
  · exact absurd (h1 ▸ dvd_rfl) hn2
  · exact absurd (h1 ▸ dvd_rfl) hn3
  · exact h1

/-- **ar:lem:basic(c).** Such `p` satisfy `p ≡ 1 (mod 6)`. -/
theorem six_dvd_pred {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (h : (p : ℤ) ∣ sylv (n + 1)) :
    6 ∣ p - 1 := by
  have := Fact.mk hp
  rw [← orderOf_sylv_eq_six hp hn h]
  apply ZMod.orderOf_dvd_card_sub_one
  intro h0
  have := orderOf_sylv_eq_six hp hn h
  rw [h0, orderOf_eq_zero_iff'.mpr] at this
  · omega
  · intro k hk hk'; rw [zero_pow hk.ne'] at hk'; exact zero_ne_one hk'

/-- Iterating `f` preserves congruences: if `s_a ≡ s_b (mod p)` then `s_{a+j} ≡ s_{b+j}`. -/
lemma sylv_shift {p : ℤ} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : sylv a ≡ sylv b [ZMOD p]) :
    ∀ j, sylv (a + j) ≡ sylv (b + j) [ZMOD p] := by
  intro j
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [← add_assoc, ← add_assoc, sylv_succ (by omega), sylv_succ (by omega)]
    exact f_modEq ih

lemma not_dvd_of_dvd_later {p : ℤ} (hp : p ≠ 1 ∧ p ≠ -1) {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m)
    (hdk : p ∣ sylv k) (hdm : p ∣ sylv m) : False := by
  have h1 := sylv_modEq_one hk hkm
  have : p ∣ 1 := by
    have h2 : p ∣ sylv m - 1 := hdk.trans (Int.ModEq.dvd h1.symm)
    have := dvd_sub hdm h2
    simpa using this
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one this) with h | h
  · exact hp.1 h
  · exact hp.2 h

/-- **ar:lem:basic(d).** If `p ∣ s_m` (`p > 1`), then `s_1, …, s_m` are pairwise distinct mod `p`. -/
theorem sylv_ne_mod {p : ℤ} (hp : 1 < p) {m a b : ℕ} (hdm : p ∣ sylv m) (ha : 1 ≤ a)
    (hab : a < b) (hbm : b ≤ m) : ¬ sylv a ≡ sylv b [ZMOD p] := by
  intro h
  have := sylv_shift ha (by omega) h (m - b)
  rw [show b + (m - b) = m by omega] at this
  have hd : p ∣ sylv (a + (m - b)) := by
    have := dvd_sub hdm (Int.ModEq.dvd this)
    rwa [sub_sub_cancel] at this
  exact not_dvd_of_dvd_later ⟨by omega, by omega⟩ (by omega) (by omega) hd hdm

/-- **ar:lem:basic(d).** If `p ∣ s_m` (`p > 1`), no `s_a` with `a ≤ m` is `≡ 1 (mod p)`. -/
theorem sylv_ne_one_mod {p : ℤ} (hp : 1 < p) {m a : ℕ} (hdm : p ∣ sylv m) (ha : 1 ≤ a)
    (ham : a ≤ m) : ¬ sylv a ≡ 1 [ZMOD p] := by
  intro h
  have key : ∀ j, sylv (a + j) ≡ 1 [ZMOD p] := by
    intro j
    induction j with
    | zero => simpa using h
    | succ j ih =>
      rw [← add_assoc, sylv_succ (by omega)]
      have := f_modEq ih; simpa [f] using this
  have := key (m - a)
  rw [show a + (m - a) = m by omega] at this
  have : p ∣ 1 := by
    have := dvd_sub hdm (Int.ModEq.dvd this.symm)
    simpa using this
  have := Int.le_of_dvd one_pos this
  omega

/-- **ar:lem:basic(d).** If an odd prime `p` divides `s_m` (`m ≥ 1`), then `p ≥ 2m - 1`:
`s_2, …, s_{m+1}` are `m` distinct values of `f` on `𝔽_p`, and `f(x) = f(1 - x)` gives
`#f(𝔽_p) ≤ (p + 1)/2`. -/
theorem two_mul_le {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 1 ≤ m) (hdm : (p : ℤ) ∣ sylv m) :
    2 * m ≤ p + 1 := by
  classical
  have := Fact.mk hp
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  set F : ZMod p → ZMod p := fun x => x ^ 2 - x + 1
  set g : ℕ → ZMod p := fun k => ((sylv (k + 2) : ℤ) : ZMod p)
  -- injectivity of `g` on `range m`
  have hcast : ∀ a b : ℕ, ((sylv a : ℤ) : ZMod p) = ((sylv b : ℤ) : ZMod p) →
      sylv a ≡ sylv b [ZMOD p] := fun a b h => (ZMod.intCast_eq_intCast_iff _ _ _).mp h
  have hinj : Set.InjOn g (range m) := by
    intro k hk k' hk' hkk
    simp only [coe_range, Set.mem_Iio] at hk hk'
    by_contra hne
    have key : ∀ a b : ℕ, a < b → b < m → g a = g b → False := by
      intro a b hab hbm hg
      rcases Nat.lt_or_ge (b + 2) (m + 1) with hb | hb
      · exact sylv_ne_mod (a := a + 2) (b := b + 2) hp1 hdm (by omega) (by omega) (by omega)
          (hcast _ _ hg)
      · have hb' : b + 2 = m + 1 := by omega
        have h1 : sylv (b + 2) ≡ 1 [ZMOD p] := by
          rw [hb']; exact Int.ModEq.of_dvd hdm (sylv_modEq_one hm (lt_add_one m))
        exact sylv_ne_one_mod (a := a + 2) hp1 hdm (by omega) (by omega) ((hcast _ _ hg).trans h1)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact key k k' h hk' hkk
    · exact key k' k h hk hkk.symm
  -- the image of `g` lies in the image of `F`
  have hsub : (range m).image g ⊆ (Finset.univ : Finset (ZMod p)).image F := by
    intro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨((sylv (k + 1) : ℤ) : ZMod p), Finset.mem_univ _, ?_⟩
    simp only [g, F, sylv_succ (show 1 ≤ k + 1 by omega), f]; push_cast; ring
  -- `#F(𝔽_p) ≤ (p+1)/2`
  set T : Finset (ZMod p) := (Icc 1 ((p + 1) / 2)).image (fun j : ℕ => (j : ZMod p))
  have hT : (Finset.univ : Finset (ZMod p)).image F ⊆ T.image F := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    apply Finset.mem_image.mpr
    have hv := ZMod.val_lt x
    by_cases h0 : x.val = 0
    · refine ⟨1, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp⟩, ?_⟩
      have : x = 0 := (ZMod.val_eq_zero x).mp h0
      simp [F, this]
    by_cases h1 : x.val ≤ (p + 1) / 2
    · exact ⟨x, Finset.mem_image.mpr ⟨x.val, Finset.mem_Icc.mpr ⟨by omega, h1⟩,
        ZMod.natCast_zmod_val x⟩, rfl⟩
    · refine ⟨((p + 1 - x.val : ℕ) : ZMod p), Finset.mem_image.mpr ⟨p + 1 - x.val,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩, ?_⟩
      have e : ((p + 1 - x.val : ℕ) : ZMod p) = 1 - x := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, ZMod.natCast_zmod_val]
        ring
      rw [e]; simp only [F]; ring
  have hcardT : T.card ≤ (p + 1) / 2 := Finset.card_image_le.trans (by simp)
  have := Finset.card_image_of_injOn hinj
  rw [Finset.card_range] at this
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_le_card hT
  have h3 : (T.image F).card ≤ T.card := Finset.card_image_le
  omega

/-- **ar:thm:residues(i).** For `m ≥ 2`: `s_m ≡ 3 (mod 8)` if `m` is even, `≡ 7` if `m` is odd. -/
theorem sylv_mod_eight {m : ℕ} (hm : 2 ≤ m) :
    sylv m ≡ (if Even m then 3 else 7) [ZMOD 8] := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge m 2 with h | h
    · have : m = 1 := by omega
      subst this; decide
    rw [sylv_succ (by omega)]
    have := f_modEq (ih h)
    refine this.trans ?_
    rcases Nat.even_or_odd m with he | ho
    · have : ¬ Even (m + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
      rw [ite_eq_left_of_eq_true _ _ (eq_true he), ite_eq_right_of_eq_false _ _ (eq_false this)]; decide
    · have : Even (m + 1) := ho.add_one
      rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_even_iff_odd.mpr ho)), ite_eq_left_of_eq_true _ _ (eq_true this)]; decide

/-- **ar:thm:residues(ii).** For `m ≥ 3`: `s_m ≡ 7 (mod 9)`. -/
theorem sylv_mod_nine {m : ℕ} (hm : 3 ≤ m) : sylv m ≡ 7 [ZMOD 9] := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge m 3 with h | h
    · have : m = 2 := by omega
      subst this; decide
    rw [sylv_succ (by omega)]
    exact (f_modEq (ih h)).trans (by decide)

/-- Additivity of Fermat quotients: `q_p(ab) ≡ q_p(a) + q_p(b) (mod p)` for `p ∤ ab`. -/
lemma fq_mul {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    fermatQuotient p (a * b) ≡ fermatQuotient p a + fermatQuotient p b [ZMOD p] := by
  have hpa := pow_eq_one_add_fermatQuotient hp ha
  have hpb := pow_eq_one_add_fermatQuotient hp hb
  have hpab := pow_eq_one_add_fermatQuotient hp
    (fun h => ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).elim ha hb)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have key : fermatQuotient p (a * b) =
      fermatQuotient p a + fermatQuotient p b + p * (fermatQuotient p a * fermatQuotient p b) := by
    apply mul_left_cancel₀ hp0
    have : (a * b) ^ (p - 1) = a ^ (p - 1) * b ^ (p - 1) := mul_pow _ _ _
    linear_combination -hpab + this + b ^ (p - 1) * hpa + (1 + p * fermatQuotient p a) * hpb
  rw [key]
  exact (Int.modEq_iff_dvd.mpr ⟨-(fermatQuotient p a * fermatQuotient p b), by ring⟩)

/-- **ar:thm:fq, the congruence `t_p ≡ q_p(s_{n+1} - 1)`.** If `p` is an odd prime and
`s_{n+1} = p t`, then `q_p(s_{n+1} - 1) ≡ t (mod p)`. -/
theorem fq_tp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {S t : ℤ} (hS : S = p * t) :
    fermatQuotient p (S - 1) ≡ t [ZMOD p] := by
  obtain ⟨k, hk⟩ : ∃ k, p - 1 = 2 * k := ⟨(p - 1) / 2, by
    have := hp.eq_two_or_odd; omega⟩
  obtain ⟨c, hc⟩ := sq_dvd_one_add_pow_sub (-S) (p - 1)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpow : (S - 1) ^ (p - 1) = (1 + -S) ^ (p - 1) := by
    rw [hk, pow_mul, pow_mul]; congr 1; ring
  push_cast [Nat.cast_sub hp.one_lt.le] at hc
  have hq : fermatQuotient p (S - 1) = -(p - 1) * t + p * t ^ 2 * c := by
    rw [fermatQuotient, hpow]
    have : (1 + -S) ^ (p - 1) - 1 = p * (-(p - 1) * t + p * t ^ 2 * c) := by
      rw [hS] at hc ⊢; linear_combination hc
    rw [this, Int.mul_ediv_cancel_left _ hp0]
  rw [hq]
  exact Int.modEq_iff_dvd.mpr ⟨t - t ^ 2 * c, by ring⟩

/-- **ar:thm:fq, the sum.** If `p` is a prime dividing `s_{n+1}` (`n ≥ 1`), then
`q_p(s_{n+1} - 1) ≡ Σ_{k=1}^{n} q_p(s_k) (mod p)`. -/
theorem fq_sum {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (h : (p : ℤ) ∣ sylv (n + 1)) :
    fermatQuotient p (sylv (n + 1) - 1) ≡ ∑ k ∈ Icc 1 n, fermatQuotient p (sylv k) [ZMOD p] := by
  rw [sylv_succ_sub_one_prod n hn]
  have hnd : ∀ k ∈ Icc 1 n, ¬ (p : ℤ) ∣ sylv k := by
    intro k hk hpk
    rw [Finset.mem_Icc] at hk
    exact not_dvd_of_dvd_later ⟨by have := hp.one_lt; omega, by have := hp.one_lt; omega⟩
      hk.1 (by omega) hpk h
  clear h
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    rw [Finset.prod_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    have hprod : ¬ (p : ℤ) ∣ ∏ k ∈ Icc 1 n, sylv k := by
      intro hd
      obtain ⟨k, hk, hpk⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff_prime_int.mp hp) _).mp hd
      exact hnd k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
        have := (Finset.mem_Icc.mp hk).2; omega⟩) hpk
    refine (fq_mul hp hprod (hnd (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))).trans ?_
    exact Int.ModEq.add_right _ (ih hpos fun k hk => hnd k (by
      rw [Finset.mem_Icc] at hk ⊢; omega))

lemma two_le_sylv {n : ℕ} (hn : 1 ≤ n) : 2 ≤ sylv n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    rw [sylv_succ hpos, f]; have := ih hpos; nlinarith

lemma three_le_sylv {n : ℕ} (hn : 2 ≤ n) : 3 ≤ sylv n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · have : n = 1 := by omega
      subst this; decide
    rw [sylv_succ (by omega), f]; have := ih h; nlinarith

lemma mult_of_factor {p : ℕ} (hp : p.Prime) {A B C : ℤ} (hA : A = B * C) (hA0 : A ≠ 0)
    (hC : ¬ (p : ℤ) ∣ C) : multiplicity (p : ℤ) A = multiplicity (p : ℤ) B := by
  have hpz := Nat.prime_iff_prime_int.mp hp
  have hfin : FiniteMultiplicity (p : ℤ) (B * C) :=
    Int.finiteMultiplicity_iff.mpr ⟨by simp [hp.ne_one], hA ▸ hA0⟩
  rw [hA, multiplicity_mul hpz hfin, multiplicity_eq_zero_of_not_dvd hC, add_zero]

lemma mult_fq {p : ℕ} (hp : p.Prime) {x : ℤ} (hx : (p : ℤ) ∣ x ^ (p - 1) - 1)
    (hne : x ^ (p - 1) - 1 ≠ 0) :
    multiplicity (p : ℤ) (x ^ (p - 1) - 1) = 1 + multiplicity (p : ℤ) (fermatQuotient p x) := by
  have hpz := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨q, hq⟩ := hx
  have hfq : fermatQuotient p x = q := by rw [fermatQuotient, hq, Int.mul_ediv_cancel_left _ hp0]
  rw [hfq, hq, multiplicity_mul hpz (Int.finiteMultiplicity_iff.mpr ⟨by simp [hp.ne_one], hq ▸ hne⟩),
    multiplicity_self (Int.finiteMultiplicity_iff.mpr ⟨by simp [hp.ne_one], hp0⟩)]

lemma geom_ne_zero {p : ℕ} [Fact p.Prime] {y : ZMod p} (hy : y = 1) {k : ℕ} (hk0 : 0 < k)
    (hkp : k < p) : (∑ i ∈ range k, y ^ i) ≠ 0 := by
  rw [hy]; simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h; have := Nat.le_of_dvd hk0 h; omega

/-- **ar:thm:fq, valuations.** For `n ≥ 2` and a prime `p ∣ s_{n+1}`:
`v_p(s_{n+1}) = 1 + v_p(q_p(s_n)) = 1 + v_p(q_p(s_n - 1))`. In particular `p² ∣ s_{n+1}` iff
`p ∣ q_p(s_n)`. -/
theorem fq_valuation {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (h : (p : ℤ) ∣ sylv (n + 1)) :
    multiplicity (p : ℤ) (sylv (n + 1)) = 1 + multiplicity (p : ℤ) (fermatQuotient p (sylv n)) ∧
    multiplicity (p : ℤ) (sylv (n + 1)) =
      1 + multiplicity (p : ℤ) (fermatQuotient p (sylv n - 1)) := by
  have := Fact.mk hp
  have h6 := six_dvd_pred hp hn h
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := sylv_odd (show 2 ≤ n + 1 by omega)
    have h' : (2 : ℤ) ∣ sylv (n + 1) := by exact_mod_cast h
    omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    have := (three_dvd_sylv_iff (n := n + 1) (by omega)).mp (by exact_mod_cast h)
    omega
  have hp7 : 7 ≤ p := by
    have := hp.two_le
    obtain ⟨c, hc⟩ := h6
    rcases c with _ | c
    · omega
    · omega
  have hsucc : sylv (n + 1) = sylv n ^ 2 - sylv n + 1 := by rw [sylv_succ (by omega), f]
  set x := sylv n with hxdef
  have hx2 := two_le_sylv (show 1 ≤ n by omega)
  set X : ZMod p := ((x : ℤ) : ZMod p)
  have hX : X ^ 2 - X + 1 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
    rw [hsucc] at this; push_cast at this; exact this
  have hX3 : X ^ 3 = -1 := by linear_combination (X + 1) * hX
  have cast0 : ∀ z : ℤ, ¬ (p : ℤ) ∣ z ↔ (z : ZMod p) ≠ 0 := fun z => by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have two_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h0')
  have three_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have h0' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h0')
  obtain ⟨k, hk⟩ := h6
  have hk0 : 0 < k := by omega
  have hkp : k < p := by omega
  -- first formula
  have e1 : x ^ (p - 1) - 1 = sylv (n + 1) * ((x ^ 3 - 1) * (x + 1) * ∑ i ∈ range k, (x ^ 6) ^ i) := by
    rw [hk, pow_mul, ← geom_sum_mul, hsucc]; ring
  have ne1 : x ^ (p - 1) - 1 ≠ 0 := by
    have : 2 ≤ x ^ (p - 1) := le_trans hx2 (le_self_pow₀ (by omega) (by omega))
    omega
  have nd1 : ¬ (p : ℤ) ∣ (x ^ 3 - 1) * (x + 1) * ∑ i ∈ range k, (x ^ 6) ^ i := by
    rw [cast0]; push_cast
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (geom_ne_zero ?_ hk0 hkp)
    · rw [hX3]; intro h0; apply two_ne; linear_combination -h0
    · intro h0
      have : X = -1 := by linear_combination h0
      rw [this] at hX; apply three_ne; linear_combination hX
    · have : X ^ 6 = (X ^ 3) ^ 2 := by ring
      rw [this, hX3]; ring
  have dv1 : (p : ℤ) ∣ x ^ (p - 1) - 1 := e1 ▸ dvd_mul_of_dvd_left h _
  -- second formula, with `P = x - 1`, `P² + P + 1 = s_{n+1}`
  obtain ⟨k', hk'⟩ : 3 ∣ p - 1 := ⟨2 * k, by omega⟩
  have hk'0 : 0 < k' := by omega
  have hk'p : k' < p := by omega
  have e2 : (x - 1) ^ (p - 1) - 1 =
      sylv (n + 1) * ((x - 2) * ∑ i ∈ range k', ((x - 1) ^ 3) ^ i) := by
    rw [hk', pow_mul, ← geom_sum_mul, hsucc]; ring
  have ne2 : (x - 1) ^ (p - 1) - 1 ≠ 0 := by
    have h3 : 3 ≤ x := three_le_sylv hn
    have : 2 ≤ (x - 1) ^ (p - 1) := le_trans (by omega) (le_self_pow₀ (by omega) (by omega))
    omega
  have nd2 : ¬ (p : ℤ) ∣ (x - 2) * ∑ i ∈ range k', ((x - 1) ^ 3) ^ i := by
    rw [cast0]; push_cast
    refine mul_ne_zero ?_ (geom_ne_zero ?_ hk'0 hk'p)
    · intro h0
      have : X = 2 := by linear_combination h0
      rw [this] at hX; apply three_ne; linear_combination hX
    · linear_combination hX3 - 3 * hX
  have dv2 : (p : ℤ) ∣ (x - 1) ^ (p - 1) - 1 := e2 ▸ dvd_mul_of_dvd_left h _
  constructor
  · rw [← mult_of_factor hp e1 ne1 nd1, mult_fq hp dv1 ne1]
  · rw [← mult_of_factor hp e2 ne2 nd2, mult_fq hp dv2 ne2]

end Sylvester
