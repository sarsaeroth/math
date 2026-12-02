import Mathlib

/-!
# k-items, the telescoping lemma, and `F(U_k) = O₁(k) + 2·g(k−1)`

Paper statements covered (preprint, Part II, section on A255305).  Notation: `T_j` = odd squarefree `j`-prime numbers
(`oddItems j`), `S_j = ⟨T_j⟩` (`S j`), `R_j` = sums of distinct elements of `T_j`
(`distinctSums (oddItems j)`), `U_k = ⟨k-items⟩` (`U k`), `O₁(k) = 3·5⋯p_{k+1}`.

The set `{3, …, p_{k+1}}` is abstracted as any finite set `P` of odd primes such that every odd
prime outside `P` exceeds every element of `P` (`FirstOddPrimes P`, `|P| = k = j + 1`); the
concrete instance is `firstOddPrimes k` with product `O₁ k` (`firstOddPrimes_spec`,
`card_firstOddPrimes`, `O₁_two : O₁ 2 = 15`, …).  Frobenius numbers are taken as hypotheses
(`g ∉ S_j` and every `n > g` is in `S_j`), not computed.

* Items: `k`-items = products of `k` distinct primes (`mem_items_iff`, `mem_oddItems_iff`); even
  `(j+1)`-items are exactly `2·T_j` (`two_mul_mem_items`, `items_cases`).
* **§2 Telescoping lemma.** For every odd `k`-item `y`, `(y − O₁)/2 ∈ S_{k−1}` (`telescoping`);
  the same for every sum of an odd number of odd `k`-items, repetition allowed
  (`telescoping_odd_sum`).  Also every odd `k`-item is `≥ O₁(k)` (`prod_le_of_mem_oddItems`) and
  `B₁ = O₁/p_{k+1}` is the least odd `(k−1)`-item (`B₁_le`).
* **§3 Theorem `F(U_k) = O₁(k) + 2g(k−1)`** (`frobenius_U`, concrete form `frobenius_U_O₁`), via
  the two halves `not_mem_U_of_not_mem_S` (`h ∉ S_j ⇒ O₁ + 2h ∉ U_k`) and `mem_U_of_gt`.
* **Upper bound `a(k) ≤ O₁(k) + 2b(k−1)`** (`mem_distinctSums_of_gt`, `upper_bound_O₁`), and
  `F(U_k) ≤ a(k)` (`not_mem_distinctSums_of_not_mem_S`).
* **§1 Exact criterion** (`criterion`): `O₁ + 2b` is a sum of distinct `k`-items iff some odd
  number of distinct odd `k`-items has sum `y` with `O₁ + 2b = y + 2r`, `r ∈ R_{k−1}`.
* **Sandwich corollary**: `a(k) = O₁ + 2b(k−1)` whenever `b(k−1) ∉ S_{k−1}` (`sandwich_exact`).
* **Avoidance lemma** (`avoidance`): for `x ≠ B₁` and every odd-count sum `y` of odd `k`-items,
  `(y − O₁)/2 ∈ G_x = ⟨T_{k−1} ∖ {x}⟩`.  (The hypothesis that `x` is an item is not needed.)
* **Improved sandwich**: `h ∉ S_{≤1}(x) = R + G_x ⇒ O₁ + 2h` is not a sum of distinct `k`-items
  (`not_mem_distinctSums_of_not_mem_SOne`), i.e. `O₁ + 2H(k−1) ≤ a(k)`; and the corollary
  `(H_{k−1}) ⇒ a(k) = O₁(k) + 2b(k−1)` (`exact_of_H`).  `R ⊆ S_{≤1}(x) ⊆ S`
  (`distinctSums_subset_SOne`, `SOne_subset_S`).

Not formalised: the numerical values `b(j)`, `g(j)`, `a(9)` and the verification of `(H_j)` for
`j ≤ 8` (computational), and the equivalent reformulations of `(H_j)`.
-/

namespace Egyptian.ItemsTelescoping

open Finset

/-! ### Items -/

/-- `k`-items: squarefree numbers with exactly `k` prime factors. -/
def items (k : ℕ) : Set ℕ := {n | Squarefree n ∧ n.primeFactors.card = k}

/-- Odd `k`-items (the set `T_k` of the paper). -/
def oddItems (k : ℕ) : Set ℕ := {n | Squarefree n ∧ n.primeFactors.card = k ∧ Odd n}

/-- A finite set of odd primes. -/
def OddPrimeSet (Q : Finset ℕ) : Prop := ∀ q ∈ Q, q.Prime ∧ q ≠ 2

theorem squarefree_prod_primes {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) :
    Squarefree (∏ q ∈ Q, q) := by
  have := Nat.squarefree_prod_primeFactors (∏ q ∈ Q, q)
  rwa [Nat.primeFactors_prod hQ] at this

theorem odd_prod_oddPrimes {Q : Finset ℕ} (hQ : OddPrimeSet Q) : Odd (∏ q ∈ Q, q) := by
  rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
  intro h
  obtain ⟨q, hq, h2⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h
  exact (hQ q hq).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hQ q hq).1).mp h2).symm

/-- Odd `k`-items are exactly products of `k` distinct odd primes. -/
theorem mem_oddItems_iff {k n : ℕ} :
    n ∈ oddItems k ↔ ∃ Q : Finset ℕ, OddPrimeSet Q ∧ Q.card = k ∧ n = ∏ q ∈ Q, q := by
  constructor
  · rintro ⟨hsq, hcard, hodd⟩
    refine ⟨n.primeFactors, fun q hq => ⟨Nat.prime_of_mem_primeFactors hq, ?_⟩, hcard,
      (Nat.prod_primeFactors_of_squarefree hsq).symm⟩
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hq))
  · rintro ⟨Q, hQ, hcard, rfl⟩
    have hp : ∀ q ∈ Q, q.Prime := fun q hq => (hQ q hq).1
    exact ⟨squarefree_prod_primes hp, by rw [Nat.primeFactors_prod hp, hcard],
      odd_prod_oddPrimes hQ⟩

/-- `k`-items are exactly products of `k` distinct primes. -/
theorem mem_items_iff {k n : ℕ} :
    n ∈ items k ↔ ∃ Q : Finset ℕ, (∀ q ∈ Q, q.Prime) ∧ Q.card = k ∧ n = ∏ q ∈ Q, q := by
  constructor
  · rintro ⟨hsq, hcard⟩
    exact ⟨n.primeFactors, fun q hq => Nat.prime_of_mem_primeFactors hq, hcard,
      (Nat.prod_primeFactors_of_squarefree hsq).symm⟩
  · rintro ⟨Q, hQ, hcard, rfl⟩
    exact ⟨squarefree_prod_primes hQ, by rw [Nat.primeFactors_prod hQ, hcard]⟩

theorem oddItems_subset_items (k : ℕ) : oddItems k ⊆ items k := fun _ h => ⟨h.1, h.2.1⟩

/-- The product of a set of primes determines the set. -/
theorem prod_primes_inj {Q Q' : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) (hQ' : ∀ q ∈ Q', q.Prime)
    (h : ∏ q ∈ Q, q = ∏ q ∈ Q', q) : Q = Q' := by
  rw [← Nat.primeFactors_prod hQ, ← Nat.primeFactors_prod hQ', h]

theorem erase_mem_oddItems {Q : Finset ℕ} {j q : ℕ} (hQ : OddPrimeSet Q) (hcard : Q.card = j + 1)
    (hq : q ∈ Q) : ∏ x ∈ Q.erase q, x ∈ oddItems j :=
  mem_oddItems_iff.mpr ⟨Q.erase q, fun x hx => hQ x (Finset.mem_of_mem_erase hx),
    by rw [Finset.card_erase_of_mem hq, hcard]; rfl, rfl⟩

/-- `m ↦ 2m` maps odd `j`-items to (even) `(j+1)`-items. -/
theorem two_mul_mem_items {j m : ℕ} (hm : m ∈ oddItems j) : 2 * m ∈ items (j + 1) := by
  obtain ⟨Q, hQ, hcard, rfl⟩ := mem_oddItems_iff.mp hm
  have h2 : 2 ∉ Q := fun h => (hQ 2 h).2 rfl
  refine mem_items_iff.mpr ⟨insert 2 Q, ?_, by rw [Finset.card_insert_of_notMem h2, hcard], ?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Nat.prime_two
    · exact (hQ q hq).1
  · rw [Finset.prod_insert h2]

/-- Every `(j+1)`-item is an odd `(j+1)`-item or twice an odd `j`-item. -/
theorem items_cases {j n : ℕ} (hn : n ∈ items (j + 1)) :
    n ∈ oddItems (j + 1) ∨ ∃ m ∈ oddItems j, n = 2 * m := by
  obtain ⟨Q, hQ, hcard, rfl⟩ := mem_items_iff.mp hn
  by_cases h2 : 2 ∈ Q
  · right
    refine ⟨∏ q ∈ Q.erase 2, q, mem_oddItems_iff.mpr ⟨Q.erase 2, ?_, ?_, rfl⟩, ?_⟩
    · intro q hq
      exact ⟨hQ q (Finset.mem_of_mem_erase hq), Finset.ne_of_mem_erase hq⟩
    · rw [Finset.card_erase_of_mem h2, hcard]; rfl
    · rw [Finset.mul_prod_erase Q (fun q => q) h2]
  · left
    exact mem_oddItems_iff.mpr ⟨Q, fun q hq => ⟨hQ q hq, fun h => h2 (h ▸ hq)⟩, hcard, rfl⟩

/-! ### The `k` smallest odd primes -/

/-- `P` consists of odd primes and every odd prime outside `P` exceeds every element of `P`;
i.e. `P = {3, 5, …, p_{k+1}}` with `k = |P|`. -/
structure FirstOddPrimes (P : Finset ℕ) : Prop where
  odd : OddPrimeSet P
  min : ∀ q, q.Prime → q ≠ 2 → q ∉ P → ∀ p ∈ P, p < q

/-- The concrete set `{p₂, …, p_{k+1}} = {3, 5, …, p_{k+1}}` (with `p₁ = 2`). -/
noncomputable def firstOddPrimes (k : ℕ) : Finset ℕ :=
  (Finset.range k).image (fun i => Nat.nth Nat.Prime (i + 1))

/-- `O₁(k) = 3 · 5 ⋯ p_{k+1}`. -/
noncomputable def O₁ (k : ℕ) : ℕ := ∏ p ∈ firstOddPrimes k, p

theorem card_firstOddPrimes (k : ℕ) : (firstOddPrimes k).card = k := by
  rw [firstOddPrimes, Finset.card_image_of_injective _ (fun a b h => by
    simpa using Nat.nth_injective Nat.infinite_setOfPred_prime h), Finset.card_range]

theorem firstOddPrimes_spec (k : ℕ) : FirstOddPrimes (firstOddPrimes k) := by
  have hinf := Nat.infinite_setOfPred_prime
  refine ⟨?_, ?_⟩
  · intro q hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
    refine ⟨Nat.nth_mem_of_infinite hinf _, fun h => ?_⟩
    rw [← Nat.nth_prime_zero_eq_two] at h
    exact Nat.succ_ne_zero i (Nat.nth_injective hinf h)
  · intro q hq hq2 hqP p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_range] at hi
    have hcq := Nat.nth_count hq
    set c := Nat.count Nat.Prime q
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, Nat.nth_prime_zero_eq_two] at hcq
      exact hq2 hcq.symm
    have hck : k < c := by
      by_contra hle
      push Not at hle
      apply hqP
      refine Finset.mem_image.mpr ⟨c - 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hc0), hcq]
    rw [← hcq]
    exact Nat.nth_strictMono hinf (by omega)

theorem O₁_one : O₁ 1 = 3 := by
  simp [O₁, firstOddPrimes, Nat.nth_prime_one_eq_three]

theorem O₁_two : O₁ 2 = 15 := by
  simp [O₁, firstOddPrimes, Finset.range_add_one, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five]

theorem O₁_three : O₁ 3 = 105 := by
  simp [O₁, firstOddPrimes, Finset.range_add_one, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]

/-! ### The swap step and the telescoping lemma -/

/-- Replacing the prime `q ∈ Q` by a smaller odd prime `p ∉ Q` changes the product by
`2 · ((q − p)/2) · ∏ (Q ∖ {q})`, and strictly decreases the sum of the primes. -/
theorem swap_step {Q : Finset ℕ} (hQ : OddPrimeSet Q) {q p : ℕ} (hq : q ∈ Q) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpQ : p ∉ Q) (hpq : p < q) :
    OddPrimeSet (insert p (Q.erase q)) ∧ (insert p (Q.erase q)).card = Q.card ∧
    ∑ x ∈ insert p (Q.erase q), x < ∑ x ∈ Q, x ∧
    ∏ x ∈ Q, x = ∏ x ∈ insert p (Q.erase q), x + 2 * ((q - p) / 2 * ∏ x ∈ Q.erase q, x) := by
  have hpE : p ∉ Q.erase q := fun h => hpQ (Finset.mem_of_mem_erase h)
  have hQpos : 0 < Q.card := Finset.card_pos.mpr ⟨q, hq⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨hp, hp2⟩
    · exact hQ x (Finset.mem_of_mem_erase hx)
  · rw [Finset.card_insert_of_notMem hpE, Finset.card_erase_of_mem hq]; omega
  · rw [Finset.sum_insert hpE, ← Finset.add_sum_erase Q (fun x => x) hq]; omega
  · rw [Finset.prod_insert hpE, ← Finset.mul_prod_erase Q (fun x => x) hq]
    have hqo : Odd q := (hQ q hq).1.odd_of_ne_two (hQ q hq).2
    have hpo : Odd p := hp.odd_of_ne_two hp2
    obtain ⟨t, ht⟩ := Nat.Odd.sub_odd hqo hpo
    have h1 : (q - p) / 2 = t := by omega
    have h2 : q = p + 2 * t := by omega
    rw [h1, h2]
    ring

variable {P : Finset ℕ}

theorem nmul_mem {G : AddSubmonoid ℕ} {x : ℕ} (hx : x ∈ G) (n : ℕ) : n * x ∈ G := by
  simpa [smul_eq_mul] using G.nsmul_mem hx n

theorem exists_swap_of_ne {Q : Finset ℕ} (hcard : Q.card = P.card)
    (hne : Q ≠ P) : ∃ c ∈ Q, c ∉ P ∧ ∃ a ∈ P, a ∉ Q := by
  have h1 : ∃ c ∈ Q, c ∉ P := by
    by_contra h
    push Not at h
    exact hne (Finset.eq_of_subset_of_card_le h hcard.ge)
  have h2 : ∃ a ∈ P, a ∉ Q := by
    by_contra h
    push Not at h
    exact hne (Finset.eq_of_subset_of_card_le h hcard.le).symm
  obtain ⟨c, hc, hcP⟩ := h1
  exact ⟨c, hc, hcP, h2⟩

/-- Every product of `|P|` distinct odd primes is at least `∏ P`; in particular every odd
`k`-item is `≥ O₁(k)`. -/
theorem prod_le_of_firstOddPrimes (hP : FirstOddPrimes P) :
    ∀ n, ∀ Q : Finset ℕ, ∑ x ∈ Q, x = n → OddPrimeSet Q → Q.card = P.card →
      ∏ p ∈ P, p ≤ ∏ x ∈ Q, x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q hn hQ hcard
  by_cases hQP : Q = P
  · rw [hQP]
  obtain ⟨c, hc, hcP, a, ha, haQ⟩ := exists_swap_of_ne hcard hQP
  have hac := hP.min c (hQ c hc).1 (hQ c hc).2 hcP a ha
  obtain ⟨hQ', hcard', hsum', hprod⟩ := swap_step hQ hc (hP.odd a ha).1 (hP.odd a ha).2 haQ hac
  have := ih _ (hn ▸ hsum') _ rfl hQ' (hcard'.trans hcard)
  omega

/-- The core of the telescoping lemma: for every set `Q` of `|P| = j+1` odd primes,
`∏ Q = ∏ P + 2e` with `e` in the additive monoid generated by odd `j`-items. -/
theorem telescope_aux (hP : FirstOddPrimes P) {j : ℕ} (hk : P.card = j + 1) :
    ∀ n, ∀ Q : Finset ℕ, ∑ x ∈ Q, x = n → OddPrimeSet Q → Q.card = P.card →
      ∃ e ∈ AddSubmonoid.closure (oddItems j), ∏ x ∈ Q, x = ∏ p ∈ P, p + 2 * e := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q hn hQ hcard
  by_cases hQP : Q = P
  · exact ⟨0, zero_mem _, by rw [hQP]; ring⟩
  obtain ⟨c, hc, hcP, a, ha, haQ⟩ := exists_swap_of_ne hcard hQP
  have hac := hP.min c (hQ c hc).1 (hQ c hc).2 hcP a ha
  obtain ⟨hQ', hcard', hsum', hprod⟩ := swap_step hQ hc (hP.odd a ha).1 (hP.odd a ha).2 haQ hac
  obtain ⟨e, he, heq⟩ := ih _ (hn ▸ hsum') _ rfl hQ' (hcard'.trans hcard)
  refine ⟨e + (c - a) / 2 * ∏ x ∈ Q.erase c, x, add_mem he ?_, by rw [hprod, heq]; ring⟩
  exact nmul_mem (AddSubmonoid.subset_closure (erase_mem_oddItems hQ (hcard.trans hk) hc)) _

/-- `S_j`: the additive monoid generated by the odd `j`-items. -/
abbrev S (j : ℕ) : AddSubmonoid ℕ := AddSubmonoid.closure (oddItems j)

/-- `U_k`: the additive monoid generated by all `k`-items. -/
abbrev U (k : ℕ) : AddSubmonoid ℕ := AddSubmonoid.closure (items k)

/-- **Telescoping lemma, single item.** For every odd `(j+1)`-item `y`, `(y − O₁)/2 ∈ S_j`,
i.e. `y = O₁ + 2e` with `e ∈ S_j`. -/
theorem telescoping (hP : FirstOddPrimes P) {j : ℕ} (hk : P.card = j + 1) {y : ℕ}
    (hy : y ∈ oddItems (j + 1)) : ∃ e ∈ S j, y = ∏ p ∈ P, p + 2 * e := by
  obtain ⟨Q, hQ, hcard, rfl⟩ := mem_oddItems_iff.mp hy
  exact telescope_aux hP hk _ Q rfl hQ (hcard.trans hk.symm)

/-- Every odd `k`-item is `≥ ∏ P` (`|P| = k`). -/
theorem prod_le_of_mem_oddItems (hP : FirstOddPrimes P) {y : ℕ} (hy : y ∈ oddItems P.card) :
    ∏ p ∈ P, p ≤ y := by
  obtain ⟨Q, hQ, hcard, rfl⟩ := mem_oddItems_iff.mp hy
  exact prod_le_of_firstOddPrimes hP _ Q rfl hQ hcard

theorem prod_mem_oddItems (hP : FirstOddPrimes P) : ∏ p ∈ P, p ∈ oddItems P.card :=
  mem_oddItems_iff.mpr ⟨P, hP.odd, rfl, rfl⟩

theorem prod_odd (hP : FirstOddPrimes P) : Odd (∏ p ∈ P, p) := odd_prod_oddPrimes hP.odd

/-- `O₁ = p_{k+1} · B₁ ∈ S_{k−1}` (indeed for any `u ∈ P`, `O₁ = u · (O₁/u)`). -/
theorem prod_mem_closure_of_mem
    {G : AddSubmonoid ℕ} {u : ℕ} (hu : u ∈ P) (hG : ∏ x ∈ P.erase u, x ∈ G) :
    ∏ p ∈ P, p ∈ G := by
  rw [← Finset.mul_prod_erase P (fun x => x) hu]
  exact nmul_mem hG u

theorem prod_mem_S (hP : FirstOddPrimes P) {j : ℕ} (hk : P.card = j + 1) :
    ∏ p ∈ P, p ∈ S j := by
  obtain ⟨u, hu⟩ : P.Nonempty := Finset.card_pos.mp (by omega)
  exact prod_mem_closure_of_mem hu
    (AddSubmonoid.subset_closure (erase_mem_oddItems hP.odd hk hu))

/-- Summing the single-item statement over a multiset of odd items:
`Σ s = |s| · O₁ + 2e` with `e ∈ G`, for any monoid `G` containing all the `e_y`. -/
theorem multiset_sum_aux {O : ℕ} {k : ℕ} (G : AddSubmonoid ℕ)
    (hitem : ∀ y ∈ oddItems k, ∃ e ∈ G, y = O + 2 * e) (s : Multiset ℕ)
    (hs : ∀ y ∈ s, y ∈ oddItems k) : ∃ e ∈ G, s.sum = Multiset.card s * O + 2 * e := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | cons a s ih =>
    obtain ⟨e, he, heq⟩ := ih fun y hy => hs y (Multiset.mem_cons_of_mem hy)
    obtain ⟨ea, hea, haeq⟩ := hitem a (hs a (Multiset.mem_cons_self a s))
    refine ⟨ea + e, add_mem hea he, ?_⟩
    rw [Multiset.sum_cons, Multiset.card_cons, heq, haeq]
    ring

theorem odd_count_aux {O : ℕ} {k : ℕ} (G : AddSubmonoid ℕ) (hO : O ∈ G)
    (hitem : ∀ y ∈ oddItems k, ∃ e ∈ G, y = O + 2 * e) (s : Multiset ℕ)
    (hs : ∀ y ∈ s, y ∈ oddItems k) (hodd : Odd (Multiset.card s)) :
    ∃ e ∈ G, s.sum = O + 2 * e := by
  obtain ⟨e, he, heq⟩ := multiset_sum_aux G hitem s hs
  obtain ⟨m, hm⟩ := hodd
  refine ⟨m * O + e, add_mem (nmul_mem hO m) he, ?_⟩
  rw [heq, hm]
  ring

/-- **Telescoping lemma, odd sums.** For every sum `y` of an odd number of odd `(j+1)`-items
(repetition allowed), `y = O₁ + 2e` with `e ∈ S_j`. -/
theorem telescoping_odd_sum (hP : FirstOddPrimes P) {j : ℕ} (hk : P.card = j + 1)
    (s : Multiset ℕ) (hs : ∀ y ∈ s, y ∈ oddItems (j + 1)) (hodd : Odd (Multiset.card s)) :
    ∃ e ∈ S j, s.sum = ∏ p ∈ P, p + 2 * e :=
  odd_count_aux (S j) (prod_mem_S hP hk) (fun _ hy => telescoping hP hk hy) s hs hodd

/-! ### The Frobenius number of `U_k` -/

theorem two_mul_mem_U {j t : ℕ} (ht : t ∈ S j) : 2 * t ∈ U (j + 1) := by
  induction ht using AddSubmonoid.closure_induction with
  | mem x hx => exact AddSubmonoid.subset_closure (two_mul_mem_items hx)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy

/-- Every element of `U_{j+1}` is a sum of odd `(j+1)`-items plus `2t` with `t ∈ S_j`. -/
theorem U_decomp {j N : ℕ} (hN : N ∈ U (j + 1)) :
    ∃ s : Multiset ℕ, (∀ y ∈ s, y ∈ oddItems (j + 1)) ∧ ∃ t ∈ S j, N = s.sum + 2 * t := by
  induction hN using AddSubmonoid.closure_induction with
  | mem x hx =>
    rcases items_cases hx with hodd | ⟨m, hm, rfl⟩
    · exact ⟨{x}, by simpa using hodd, 0, zero_mem _, by simp⟩
    · exact ⟨0, by simp, m, AddSubmonoid.subset_closure hm, by simp⟩
  | zero => exact ⟨0, by simp, 0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s₁, hs₁, t₁, ht₁, rfl⟩ := hx
    obtain ⟨s₂, hs₂, t₂, ht₂, rfl⟩ := hy
    refine ⟨s₁ + s₂, fun z hz => ?_, t₁ + t₂, add_mem ht₁ ht₂, by rw [Multiset.sum_add]; ring⟩
    rcases Multiset.mem_add.mp hz with h | h
    · exact hs₁ z h
    · exact hs₂ z h

/-- **Lower-bound half of the Frobenius theorem**, in general form: if `h ∉ S_j` then
`O₁ + 2h ∉ U_{j+1}`. -/
theorem not_mem_U_of_not_mem_S (hP : FirstOddPrimes P) {j : ℕ} (hk : P.card = j + 1) {h : ℕ}
    (hh : h ∉ S j) : ∏ p ∈ P, p + 2 * h ∉ U (j + 1) := by
  intro hmem
  obtain ⟨s, hs, t, ht, hN⟩ := U_decomp hmem
  obtain ⟨e, he, hsum⟩ := multiset_sum_aux (S j) (fun _ hy => telescoping hP hk hy) s hs
  obtain ⟨c, hc⟩ := prod_odd hP
  set O := ∏ p ∈ P, p
  rcases Nat.even_or_odd (Multiset.card s) with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [hm, add_mul] at hsum
    generalize m * O = X at hsum
    omega
  · apply hh
    have h2 : h = m * O + e + t := by
      rw [hm, show (2 * m + 1) * O = 2 * (m * O) + O by ring] at hsum
      generalize m * O = X at hsum ⊢
      omega
    rw [h2]
    exact add_mem (add_mem (nmul_mem (prod_mem_S hP hk) m) he) ht

/-- **Upper-bound half of the Frobenius theorem**: if every integer `> g` lies in `S_j`, then
every integer `> O₁ + 2g` lies in `U_{j+1}`. -/
theorem mem_U_of_gt (hP : FirstOddPrimes P) {j : ℕ} (hk : P.card = j + 1) {g : ℕ}
    (hg : ∀ n, g < n → n ∈ S j) {N : ℕ} (hN : ∏ p ∈ P, p + 2 * g < N) : N ∈ U (j + 1) := by
  have hOU : ∏ p ∈ P, p ∈ U (j + 1) :=
    AddSubmonoid.subset_closure (oddItems_subset_items _ (hk ▸ prod_mem_oddItems hP))
  obtain ⟨c, hc⟩ := prod_odd hP
  rcases Nat.even_or_odd N with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [← two_mul]
    exact two_mul_mem_U (hg t (by omega))
  · have : 2 * t + 1 = ∏ p ∈ P, p + 2 * (t - c) := by omega
    rw [this]
    exact add_mem hOU (two_mul_mem_U (hg _ (by omega)))

/-- **Theorem: `F(U_k) = O₁(k) + 2·g(k−1)`.** If `g` is the Frobenius number of `S_j`
(`g ∉ S_j` and every larger integer lies in `S_j`), then `O₁ + 2g` is the largest integer not in
`U_{j+1}`. -/
theorem frobenius_U (hP : FirstOddPrimes P) {j : ℕ} (hk : P.card = j + 1) {g : ℕ}
    (hg0 : g ∉ S j) (hg : ∀ n, g < n → n ∈ S j) :
    IsGreatest {n | n ∉ U (j + 1)} (∏ p ∈ P, p + 2 * g) := by
  refine ⟨not_mem_U_of_not_mem_S hP hk hg0, fun N hN => ?_⟩
  by_contra hlt
  exact hN (mem_U_of_gt hP hk hg (not_le.mp hlt))

/-- The same theorem stated with the concrete `O₁(k) = 3·5⋯p_{k+1}`, `k = j + 1`. -/
theorem frobenius_U_O₁ {j g : ℕ} (hg0 : g ∉ S j) (hg : ∀ n, g < n → n ∈ S j) :
    IsGreatest {n | n ∉ U (j + 1)} (O₁ (j + 1) + 2 * g) :=
  frobenius_U (firstOddPrimes_spec (j + 1)) (card_firstOddPrimes (j + 1)) hg0 hg

/-! ### Sums of distinct items: `a(k) ≤ O₁(k) + 2b(k−1)`, the exact criterion, the sandwich -/

/-- Sums of distinct elements of `A` (the empty sum `0` included). -/
def distinctSums (A : Set ℕ) : Set ℕ := {n | ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ A ∧ ∑ x ∈ F, x = n}

theorem distinctSums_subset_closure (A : Set ℕ) : distinctSums A ⊆ AddSubmonoid.closure A := by
  rintro n ⟨F, hF, rfl⟩
  exact AddSubmonoid.sum_mem _ fun x hx => AddSubmonoid.subset_closure (hF hx)

/-- If `r` is a sum of distinct odd `j`-items, then `2r` is a sum of distinct even
`(j+1)`-items. -/
theorem two_mul_distinct {j r : ℕ} (hr : r ∈ distinctSums (oddItems j)) :
    ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ items (j + 1) ∧ (∀ x ∈ F, Even x) ∧ ∑ x ∈ F, x = 2 * r := by
  obtain ⟨G, hG, rfl⟩ := hr
  refine ⟨G.image (2 * ·), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    exact two_mul_mem_items (hG hm)
  · intro x hx
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hx
    exact even_two_mul m
  · rw [Finset.sum_image (fun a _ b _ h => by simpa using h), Finset.mul_sum]

/-- **Upper bound `a(k) ≤ O₁(k) + 2b(k−1)`.** If every integer `> b` is a sum of distinct odd
`j`-items, then every integer `> O₁ + 2b` is a sum of distinct `(j+1)`-items. -/
theorem mem_distinctSums_of_gt (hP : FirstOddPrimes P) {j : ℕ} (hk : P.card = j + 1) {b : ℕ}
    (hb : ∀ n, b < n → n ∈ distinctSums (oddItems j)) {N : ℕ} (hN : ∏ p ∈ P, p + 2 * b < N) :
    N ∈ distinctSums (items (j + 1)) := by
  obtain ⟨c, hc⟩ := prod_odd hP
  rcases Nat.even_or_odd N with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · obtain ⟨F, hF, -, hsum⟩ := two_mul_distinct (hb t (by omega))
    exact ⟨F, hF, by rw [hsum]; ring⟩
  · obtain ⟨F, hF, hev, hsum⟩ := two_mul_distinct (hb (t - c) (by omega))
    have hO : ∏ p ∈ P, p ∉ F := fun h =>
      (Nat.not_even_iff_odd.mpr (prod_odd hP)) (hev _ h)
    refine ⟨insert (∏ p ∈ P, p) F, ?_, ?_⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset (oddItems_subset_items _ (hk ▸ prod_mem_oddItems hP)) hF
    · rw [Finset.sum_insert hO, hsum]
      omega

/-- Decomposition of a sum of distinct `(j+1)`-items into its odd part and its even part. -/
theorem distinct_decomp {j N : ℕ} (hN : N ∈ distinctSums (items (j + 1))) :
    ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ oddItems (j + 1) ∧
      ∃ r ∈ distinctSums (oddItems j), N = ∑ x ∈ F, x + 2 * r := by
  classical
  obtain ⟨F', hF', rfl⟩ := hN
  refine ⟨F'.filter Odd, ?_, ∑ x ∈ F'.filter (fun x => ¬ Odd x), x / 2, ?_, ?_⟩
  · intro x hx
    rw [Finset.coe_filter] at hx
    rcases items_cases (hF' hx.1) with h | ⟨m, -, rfl⟩
    · exact h
    · exact absurd hx.2 (Nat.not_odd_iff_even.mpr (even_two_mul m))
  · refine ⟨(F'.filter (fun x => ¬ Odd x)).image (· / 2), ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_filter] at hx
      rcases items_cases (hF' hx.1) with h | ⟨m, hm, rfl⟩
      · exact absurd h.2.2 hx.2
      · simpa using hm
    · refine Finset.sum_image fun a ha b hb hab => ?_
      have ha' := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp ha).2
      have hb' := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hb).2
      obtain ⟨a', rfl⟩ := ha'
      obtain ⟨b', rfl⟩ := hb'
      omega
  · rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not F' Odd]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨y, rfl⟩ := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hx).2
    omega

theorem finset_sum_eq_multiset (F : Finset ℕ) : ∑ x ∈ F, x = F.val.sum := by
  rw [Finset.sum_eq_multiset_sum, Multiset.map_id']

/-- **Exact criterion (§1).** `O₁ + 2b` is a sum of distinct `(j+1)`-items iff there is a set of
an odd number of distinct odd `(j+1)`-items, with sum `y`, such that `b − (y − O₁)/2` is a sum of
distinct odd `j`-items (written without subtraction: `O₁ + 2b = y + 2r`, `r ∈ R_j`).  Hence
`a(k) = O₁ + 2b(k−1)` iff no such set exists. -/
theorem criterion (hP : FirstOddPrimes P) {j : ℕ} (hk : P.card = j + 1) (b : ℕ) :
    ∏ p ∈ P, p + 2 * b ∈ distinctSums (items (j + 1)) ↔
      ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ oddItems (j + 1) ∧ Odd F.card ∧
        ∃ r ∈ distinctSums (oddItems j), ∏ p ∈ P, p + 2 * b = ∑ x ∈ F, x + 2 * r := by
  classical
  constructor
  · intro h
    obtain ⟨F, hF, r, hr, hN⟩ := distinct_decomp h
    refine ⟨F, hF, ?_, r, hr, hN⟩
    obtain ⟨e, -, hsum⟩ := multiset_sum_aux (S j) (fun _ hy => telescoping hP hk hy) F.val
      (fun y hy => hF hy)
    rw [← finset_sum_eq_multiset] at hsum
    obtain ⟨c, hc⟩ := prod_odd hP
    rcases Nat.even_or_odd F.card with ⟨m, hm⟩ | hodd
    · exfalso
      rw [Finset.card_val, hm, add_mul] at hsum
      generalize m * ∏ p ∈ P, p = X at hsum
      omega
    · exact hodd
  · rintro ⟨F, hF, -, r, hr, hN⟩
    obtain ⟨F₂, hF₂, hev, hsum⟩ := two_mul_distinct hr
    have hdisj : Disjoint F F₂ := Finset.disjoint_left.mpr fun x hx hx₂ =>
      (Nat.not_even_iff_odd.mpr (hF hx).2.2) (hev x hx₂)
    refine ⟨F ∪ F₂, ?_, ?_⟩
    · rw [Finset.coe_union]
      exact Set.union_subset ((hF).trans (oddItems_subset_items _)) hF₂
    · rw [Finset.sum_union hdisj, hsum, hN]

/-- **`F(U_k) ≤ a(k)`**: `O₁ + 2h` is not a sum of distinct `(j+1)`-items whenever `h ∉ S_j`
(in particular for `h = g(j)`). -/
theorem not_mem_distinctSums_of_not_mem_S (hP : FirstOddPrimes P) {j : ℕ} (hk : P.card = j + 1)
    {h : ℕ} (hh : h ∉ S j) : ∏ p ∈ P, p + 2 * h ∉ distinctSums (items (j + 1)) :=
  fun hm => not_mem_U_of_not_mem_S hP hk hh (distinctSums_subset_closure _ hm)

/-- **Sandwich corollary.** If `b` is the largest integer that is not a sum of distinct odd
`j`-items and `b ∉ S_j` (i.e. `b(j) = g(j)`), then `a(j+1) = O₁ + 2b`: `O₁ + 2b` is the largest
integer that is not a sum of distinct `(j+1)`-items. -/
theorem sandwich_exact (hP : FirstOddPrimes P) {j : ℕ} (hk : P.card = j + 1) {b : ℕ}
    (hbS : b ∉ S j) (hb : ∀ n, b < n → n ∈ distinctSums (oddItems j)) :
    IsGreatest {n | n ∉ distinctSums (items (j + 1))} (∏ p ∈ P, p + 2 * b) := by
  refine ⟨not_mem_distinctSums_of_not_mem_S hP hk hbS, fun N hN => ?_⟩
  by_contra hlt
  exact hN (mem_distinctSums_of_gt hP hk hb (not_le.mp hlt))

/-! ### The avoidance lemma and the improved sandwich -/

/-- `B₁ = O₁ / p_{k+1}`, the product of `P` without its largest element. -/
def B₁ (P : Finset ℕ) : ℕ := ∏ x ∈ P.erase (P.sup id), x

theorem sup_mem (hne : P.Nonempty) : P.sup id ∈ P := by
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup P hne id
  rw [h]; exact hi

/-- `P ∖ {p_max}` is again a set of first odd primes. -/
theorem firstOddPrimes_erase_sup (hP : FirstOddPrimes P) :
    FirstOddPrimes (P.erase (P.sup id)) := by
  refine ⟨fun q hq => hP.odd q (Finset.mem_of_mem_erase hq), ?_⟩
  intro q hq hq2 hqP p hp
  by_cases hqP' : q ∈ P
  · have hqu : q = P.sup id := by
      by_contra hne; exact hqP (Finset.mem_erase.mpr ⟨hne, hqP'⟩)
    have hle : p ≤ P.sup id := Finset.le_sup (f := id) (Finset.mem_of_mem_erase hp)
    have hne : p ≠ P.sup id := Finset.ne_of_mem_erase hp
    omega
  · exact hP.min q hq hq2 hqP' p (Finset.mem_of_mem_erase hp)

/-- `B₁` is the smallest odd `j`-item (`|P| = j + 1`). -/
theorem B₁_le (hP : FirstOddPrimes P) {j : ℕ} (hk : P.card = j + 1) {y : ℕ}
    (hy : y ∈ oddItems j) : B₁ P ≤ y := by
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hP' := firstOddPrimes_erase_sup hP
  have hc : (P.erase (P.sup id)).card = j := by
    rw [Finset.card_erase_of_mem (sup_mem hne), hk]; rfl
  exact prod_le_of_mem_oddItems hP' (hc ▸ hy)

theorem B₁_mem (hP : FirstOddPrimes P) {j : ℕ} (hk : P.card = j + 1) : B₁ P ∈ oddItems j :=
  erase_mem_oddItems hP.odd hk (sup_mem (Finset.card_pos.mp (by omega)))

/-- `G_x`: the additive monoid generated by the odd `j`-items other than `x`. -/
abbrev G (j x : ℕ) : AddSubmonoid ℕ := AddSubmonoid.closure (oddItems j \ {x})

/-- Core of the avoidance lemma: for every set `Q` of `j+1` odd primes, `∏ Q = O₁ + 2e` with
`e ∈ G_x`, provided `x ≠ B₁`. -/
theorem avoid_aux (hP : FirstOddPrimes P) {j : ℕ} (hk : P.card = j + 1) {x : ℕ}
    (hxB : x ≠ B₁ P) :
    ∀ n, ∀ Q : Finset ℕ, ∑ y ∈ Q, y = n → OddPrimeSet Q → Q.card = P.card →
      ∃ e ∈ G j x, ∏ y ∈ Q, y = ∏ p ∈ P, p + 2 * e := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q hn hQ hcard
  by_cases hQP : Q = P
  · exact ⟨0, zero_mem _, by rw [hQP]; ring⟩
  -- a swap `q → p` whose coefficient item is not `x` lets us recurse
  have key : ∀ q ∈ Q, ∀ p ∈ P, p ∉ Q → p < q → ∏ y ∈ Q.erase q, y ≠ x →
      ∃ e ∈ G j x, ∏ y ∈ Q, y = ∏ p ∈ P, p + 2 * e := by
    intro q hq p hp hpQ hpq hne
    obtain ⟨hQ', hcard', hsum', hprod⟩ := swap_step hQ hq (hP.odd p hp).1 (hP.odd p hp).2 hpQ hpq
    obtain ⟨e, he, heq⟩ := ih _ (hn ▸ hsum') _ rfl hQ' (hcard'.trans hcard)
    refine ⟨e + (q - p) / 2 * ∏ y ∈ Q.erase q, y, add_mem he ?_, by rw [hprod, heq]; ring⟩
    exact nmul_mem (AddSubmonoid.subset_closure (show ∏ y ∈ Q.erase q, y ∈ oddItems j \ {x} from
      ⟨erase_mem_oddItems hQ (hcard.trans hk) hq, hne⟩)) _
  have hprime : ∀ y ∈ Q, y.Prime := fun y hy => (hQ y hy).1
  -- two different erasures give different items
  have hdiff : ∀ c c', c ∈ Q → c' ∈ Q → c ≠ c' →
      ∏ y ∈ Q.erase c', y ≠ ∏ y ∈ Q.erase c, y := by
    intro c c' hc hc' hcc' heq
    have := prod_primes_inj (fun y hy => hprime y (Finset.mem_of_mem_erase hy))
      (fun y hy => hprime y (Finset.mem_of_mem_erase hy)) heq
    have hmem : c ∈ Q.erase c' := Finset.mem_erase.mpr ⟨hcc', hc⟩
    rw [this] at hmem
    exact Finset.notMem_erase c Q hmem
  obtain ⟨c, hc, hcP, a, ha, haQ⟩ := exists_swap_of_ne hcard hQP
  have hac := hP.min c (hQ c hc).1 (hQ c hc).2 hcP a ha
  by_cases h1 : ∏ y ∈ Q.erase c, y = x
  swap
  · exact key c hc a ha haQ hac h1
  by_cases h2 : ∃ c' ∈ Q, c' ∉ P ∧ c' ≠ c
  · obtain ⟨c', hc', hc'P, hc'c⟩ := h2
    refine key c' hc' a ha haQ (hP.min c' (hQ c' hc').1 (hQ c' hc').2 hc'P a ha) ?_
    rw [← h1]
    exact hdiff c c' hc hc' (Ne.symm hc'c)
  push Not at h2
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hu := sup_mem hne
  set u := P.sup id with hu_def
  by_cases huQ : u ∈ Q
  · have hau : a ≠ u := fun h => haQ (h ▸ huQ)
    have hle : a ≤ u := Finset.le_sup (f := id) ha
    have huc : u ≠ c := fun h => hcP (h ▸ hu)
    refine key u huQ a ha haQ (lt_of_le_of_ne hle hau) ?_
    rw [← h1]
    exact hdiff c u hc huQ (Ne.symm huc)
  · -- the only remaining configuration forces `x = B₁`
    exfalso
    apply hxB
    have hsub : Q.erase c ⊆ P.erase u := by
      intro y hy
      have hyc := Finset.ne_of_mem_erase hy
      have hyQ := Finset.mem_of_mem_erase hy
      have hyP : y ∈ P := by
        by_contra hyP; exact hyc (h2 y hyQ hyP)
      exact Finset.mem_erase.mpr ⟨fun h => huQ (h ▸ hyQ), hyP⟩
    have hcardeq : (P.erase u).card ≤ (Q.erase c).card := by
      rw [Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hc, hcard]
    rw [← h1, Finset.eq_of_subset_of_card_le hsub hcardeq]
    rfl

/-- **Avoidance lemma.** Let `x` be an odd `j`-item with `x ≠ B₁`. For every sum `y` of an odd
number of odd `(j+1)`-items (repetition allowed), `(y − O₁)/2 ∈ G_x = ⟨T_j ∖ {x}⟩`. -/
theorem avoidance (hP : FirstOddPrimes P) {j : ℕ} (hk : P.card = j + 1) {x : ℕ}
    (hxB : x ≠ B₁ P)
    (s : Multiset ℕ) (hs : ∀ y ∈ s, y ∈ oddItems (j + 1)) (hodd : Odd (Multiset.card s)) :
    ∃ e ∈ G j x, s.sum = ∏ p ∈ P, p + 2 * e := by
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hO : ∏ p ∈ P, p ∈ G j x :=
    prod_mem_closure_of_mem (sup_mem hne)
      (AddSubmonoid.subset_closure ⟨B₁_mem hP hk, fun h => hxB (Set.mem_singleton_iff.mp h).symm⟩)
  refine odd_count_aux (G j x) hO (fun y hy => ?_) s hs hodd
  obtain ⟨Q, hQ, hcard, rfl⟩ := mem_oddItems_iff.mp hy
  exact avoid_aux hP hk hxB _ Q rfl hQ (hcard.trans hk.symm)

/-- `S_{≤1}(x) = R_j + G_x`: elements with a representation using `x` at most once. -/
def SOne (j x : ℕ) : Set ℕ := {n | ∃ r ∈ distinctSums (oddItems j), ∃ s ∈ G j x, n = r + s}

theorem distinctSums_subset_SOne (j x : ℕ) : distinctSums (oddItems j) ⊆ SOne j x :=
  fun r hr => ⟨r, hr, 0, zero_mem _, rfl⟩

theorem G_subset_SOne (j x : ℕ) : (G j x : Set ℕ) ⊆ SOne j x :=
  fun s hs => ⟨0, ⟨∅, by simp, rfl⟩, s, hs, by simp⟩

theorem SOne_subset_S (j x : ℕ) : SOne j x ⊆ S j := by
  rintro n ⟨r, hr, s, hs, rfl⟩
  exact add_mem (distinctSums_subset_closure _ hr)
    (AddSubmonoid.closure_mono Set.sdiff_subset hs)

/-- **Improved sandwich, lower bound.** If `x ≠ B₁` and `h ∉ S_{≤1}(x)`, then `O₁ + 2h` is not
a sum of distinct `(j+1)`-items; hence `O₁(k) + 2H(k−1) ≤ a(k)`. -/
theorem not_mem_distinctSums_of_not_mem_SOne (hP : FirstOddPrimes P) {j : ℕ}
    (hk : P.card = j + 1) {x : ℕ} (hxB : x ≠ B₁ P) {h : ℕ}
    (hh : h ∉ SOne j x) : ∏ p ∈ P, p + 2 * h ∉ distinctSums (items (j + 1)) := by
  intro hmem
  have hodd := ((criterion hP hk h).mp hmem)
  obtain ⟨F, hF, hFodd, r, hr, hN⟩ := hodd
  obtain ⟨e, he, hsum⟩ := avoidance hP hk hxB F.val (fun y hy => hF hy)
    (by rwa [Finset.card_val])
  rw [← finset_sum_eq_multiset] at hsum
  exact hh ⟨r, hr, e, he, by omega⟩

/-- **Corollary `(H_j) ⇒ a(j+1) = O₁ + 2b(j)`.** If `b = b(j)` (every larger integer is a sum of
distinct odd `j`-items) and there is an odd `j`-item `x ≠ B₁` such that every representation of
`b` uses `x` at least twice (`b ∉ S_{≤1}(x)`), then `O₁ + 2b` is the largest integer that is not
a sum of distinct `(j+1)`-items. -/
theorem exact_of_H (hP : FirstOddPrimes P) {j : ℕ} (hk : P.card = j + 1) {b x : ℕ}
    (hxB : x ≠ B₁ P) (hbx : b ∉ SOne j x)
    (hb : ∀ n, b < n → n ∈ distinctSums (oddItems j)) :
    IsGreatest {n | n ∉ distinctSums (items (j + 1))} (∏ p ∈ P, p + 2 * b) := by
  refine ⟨not_mem_distinctSums_of_not_mem_SOne hP hk hxB hbx, fun N hN => ?_⟩
  by_contra hlt
  exact hN (mem_distinctSums_of_gt hP hk hb (not_le.mp hlt))

/-- The upper bound `a(k) ≤ O₁(k) + 2b(k−1)` with the concrete `O₁`, `k = j + 1`. -/
theorem upper_bound_O₁ {j b : ℕ} (hb : ∀ n, b < n → n ∈ distinctSums (oddItems j)) {N : ℕ}
    (hN : O₁ (j + 1) + 2 * b < N) : N ∈ distinctSums (items (j + 1)) :=
  mem_distinctSums_of_gt (firstOddPrimes_spec (j + 1)) (card_firstOddPrimes (j + 1)) hb hN

/-- The sandwich corollary with the concrete `O₁`. -/
theorem sandwich_exact_O₁ {j b : ℕ} (hbS : b ∉ S j)
    (hb : ∀ n, b < n → n ∈ distinctSums (oddItems j)) :
    IsGreatest {n | n ∉ distinctSums (items (j + 1))} (O₁ (j + 1) + 2 * b) :=
  sandwich_exact (firstOddPrimes_spec (j + 1)) (card_firstOddPrimes (j + 1)) hbS hb

/-- `(H_j) ⇒ a(j+1) = O₁(j+1) + 2b(j)` with the concrete `O₁` and `B₁`. -/
theorem exact_of_H_O₁ {j b x : ℕ} (hxB : x ≠ B₁ (firstOddPrimes (j + 1)))
    (hbx : b ∉ SOne j x) (hb : ∀ n, b < n → n ∈ distinctSums (oddItems j)) :
    IsGreatest {n | n ∉ distinctSums (items (j + 1))} (O₁ (j + 1) + 2 * b) :=
  exact_of_H (firstOddPrimes_spec (j + 1)) (card_firstOddPrimes (j + 1)) hxB hbx hb

end Egyptian.ItemsTelescoping
