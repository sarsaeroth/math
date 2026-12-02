import ClassEq

/-!
# The Tambara–Yamagami fraction is a class equation only for `m = 4^r`

Paper statement (preprint, Part I, Tambara–Yamagami categories, converse part): the TY fusion ring with `|A| = m` has formal codegrees `(2m, 2m, m^{m-1})`, i.e. the
Egyptian fraction `1 = 2/(2m) + (m-1)/m`. If this is the class equation of a group `G`, then
`|G| = 2m`, `|Z(G)| = 2` and all non-central classes have size `2`.

**Theorem (TY converse).** If `|G| = 2m`, `|Z(G)| = 2` and every non-central conjugacy class
of `G` has size `2`, then `m = 4^r` for some `r`.

Lean: `Egyptian.TYConverse.ty_converse`.

The proof formalised here differs from the argument via the symplectic commutator form (which uses the
symplectic commutator form on `G/Z`); it uses a Gauss-sum argument instead:
* every square and every commutator is central (`sq_mem_center`, `commutator_mem_center`);
* every element of odd order is central, so `m` is a power of `2` (`exists_pow_two`);
* with `χ : Z(G) → {±1}` the nontrivial character and `s(x) = χ(x²)`, the sum
  `T = ∑_{x ∈ G} s(x)` satisfies `T² = |Z(G)|·|G| = 4m` (`gauss_sum_sq`), so `m` is a perfect
  square (this is the quadratic-form refinement of the commutator form on `G/Z`).
-/

set_option linter.unusedSectionVars false

namespace Egyptian.TYConverse

open Subgroup Egyptian.ClassEq

variable {G : Type*} [Group G] [Finite G]

section Hyp

variable (hZ : Nat.card (center G) = 2)
  (hcl : ∀ x : G, x ∉ center G → classSize x = 2)

include hcl in
lemma index_centralizer (x : G) (hx : x ∉ center G) : (centralizer {x}).index = 2 := by
  rw [← classSize_eq_index]; exact hcl x hx

include hcl in
/-- Every square is central. -/
lemma sq_mem_center (x : G) : x * x ∈ center G := by
  rw [mem_center_iff]
  intro y
  by_cases hy : y ∈ center G
  · exact (mem_center_iff.mp hy (x * x)).symm
  · have := mul_self_mem_of_index_two (index_centralizer hcl y hy) x
    exact (mem_centralizer_singleton_iff.mp this).symm

include hcl in
/-- Every commutator is central. -/
lemma commutator_mem_center (x y : G) : x * y * x⁻¹ * y⁻¹ ∈ center G := by
  have hx := sq_mem_center hcl x
  have hy := sq_mem_center hcl y
  have hxy := sq_mem_center hcl (x * y)
  have hc : y⁻¹ * (x * x)⁻¹ = (x * x)⁻¹ * y⁻¹ := mem_center_iff.mp (inv_mem hx) y⁻¹
  have : x * y * x⁻¹ * y⁻¹ = (x * y) * (x * y) * (y * y)⁻¹ * (x * x)⁻¹ := by
    calc x * y * x⁻¹ * y⁻¹ = x * y * x * ((x * x)⁻¹ * y⁻¹) := by group
      _ = x * y * x * (y⁻¹ * (x * x)⁻¹) := by rw [hc]
      _ = _ := by group
  rw [this]
  exact mul_mem (mul_mem hxy (inv_mem hy)) (inv_mem hx)

include hZ hcl in
/-- Every element of odd order is trivial; hence `|G|` has no odd prime factor. -/
lemma eq_one_of_odd_orderOf (y : G) (hodd : Odd (orderOf y)) : y = 1 := by
  obtain ⟨k, hk⟩ := hodd
  have hy : y ∈ center G := by
    have : y = (y * y) ^ (k + 1) := by
      rw [← pow_two, ← pow_mul]
      calc y = y ^ (orderOf y + 1) := by rw [pow_succ, pow_orderOf_eq_one, one_mul]
        _ = _ := by rw [hk]; ring_nf
    rw [this]; exact pow_mem (sq_mem_center hcl y) _
  have h1 : orderOf y ∣ 2 := hZ ▸ (center G).orderOf_dvd_natCard hy
  have h2 : orderOf y ≠ 2 := by rw [hk]; omega
  have : orderOf y = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp h1 with h | h
    · exact h
    · exact absurd h h2
  exact orderOf_eq_one_iff.mp this

/-- The nontrivial character of `Z(G) ≅ C₂`, extended by `-1` off the identity. -/
noncomputable def chi (a : G) : ℤ := by
  classical
  exact if a = 1 then 1 else -1

include hZ in
lemma chi_mul {a b : G} (ha : a ∈ center G) (hb : b ∈ center G) :
    chi (a * b) = chi a * chi b := by
  classical
  by_cases ha1 : a = 1
  · subst ha1; simp [chi]
  by_cases hb1 : b = 1
  · subst hb1; simp [chi]
  -- `a = b` since `Z(G)` has a unique nontrivial element, and `a² = 1`
  obtain ⟨z, hz, huniq⟩ := (Nat.card_eq_two_iff' (1 : center G)).mp hZ
  have hab : a = b := by
    have e1 := huniq ⟨a, ha⟩ (fun h => ha1 (congrArg Subtype.val h))
    have e2 := huniq ⟨b, hb⟩ (fun h => hb1 (congrArg Subtype.val h))
    exact congrArg Subtype.val (e1.trans e2.symm)
  subst hab
  have hsq : a * a = 1 := by
    have := pow_card_eq_one' (G := center G) (x := ⟨a, ha⟩)
    rw [hZ, pow_two] at this
    exact congrArg Subtype.val this
  simp [chi, hsq, ha1]

lemma chi_sq (a : G) : chi a * chi a = 1 := by
  unfold chi; split_ifs <;> norm_num

include hZ hcl in
/-- The Gauss sum `T = ∑ₓ χ(x²)` satisfies `T² = 2|G|`. -/
lemma gauss_sum_sq [Fintype G] :
    (∑ x : G, chi (x * x)) ^ 2 = 2 * Nat.card G := by
  classical
  set s : G → ℤ := fun x => chi (x * x)
  -- `s (x u) = s x * s u * χ(x⁻¹ u x u⁻¹)`
  have hs : ∀ x u : G, s x * s (x * u) = s u * chi (x⁻¹ * u * x⁻¹⁻¹ * u⁻¹) := by
    intro x u
    have hd := commutator_mem_center hcl x⁻¹ u
    have hx := sq_mem_center hcl x
    have hu := sq_mem_center hcl u
    have e : x * u * (x * u) = (x * x * (x⁻¹ * u * x⁻¹⁻¹ * u⁻¹)) * (u * u) := by group
    simp only [s]
    rw [e, chi_mul hZ (mul_mem hx hd) hu, chi_mul hZ hx hd]
    calc chi (x * x) * (chi (x * x) * chi (x⁻¹ * u * x⁻¹⁻¹ * u⁻¹) * chi (u * u))
        = (chi (x * x) * chi (x * x)) * chi (u * u) * chi (x⁻¹ * u * x⁻¹⁻¹ * u⁻¹) := by ring
      _ = _ := by rw [chi_sq, one_mul]
  -- the inner character sums
  have hinner : ∀ u : G, ∑ x : G, chi (x⁻¹ * u * x⁻¹⁻¹ * u⁻¹) =
      if u ∈ center G then (Nat.card G : ℤ) else 0 := by
    intro u
    have hiff : ∀ x : G, x⁻¹ * u * x⁻¹⁻¹ * u⁻¹ = 1 ↔ x ∈ centralizer {u} := by
      intro x
      rw [mem_centralizer_singleton_iff, inv_inv]
      constructor
      · intro h
        have : u * x * u⁻¹ = x := by
          calc u * x * u⁻¹ = x * (x⁻¹ * u * x * u⁻¹) := by group
            _ = x := by rw [h, mul_one]
        calc x * u = u * x * u⁻¹ * u := by rw [this]
          _ = u * x := by group
      · intro h
        calc x⁻¹ * u * x * u⁻¹ = x⁻¹ * (u * x) * u⁻¹ := by group
          _ = x⁻¹ * (x * u) * u⁻¹ := by rw [h]
          _ = 1 := by group
    have hsum : ∑ x : G, chi (x⁻¹ * u * x⁻¹⁻¹ * u⁻¹) =
        2 * ((Finset.univ.filter (· ∈ centralizer {u})).card : ℤ) - Nat.card G := by
      have : ∀ x : G, chi (x⁻¹ * u * x⁻¹⁻¹ * u⁻¹) =
          2 * (if x ∈ centralizer {u} then 1 else 0) - 1 := by
        intro x; unfold chi; rw [hiff x]; split_ifs <;> norm_num
      rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_boole, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
      simp
    have hcard : ((Finset.univ.filter (· ∈ centralizer {u})).card : ℤ) =
        Nat.card (centralizer {u}) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hsum, hcard]
    split_ifs with hu
    · have : centralizer ({u} : Set G) = ⊤ := eq_top_iff.mpr fun g _ =>
        mem_centralizer_singleton_iff.mpr (mem_center_iff.mp hu g)
      rw [this, card_top]; ring
    · have h := classSize_mul_card_centralizer u
      rw [hcl u hu] at h
      rw [← h]; push_cast; ring
  -- assemble
  calc (∑ x : G, s x) ^ 2 = ∑ x : G, ∑ y : G, s x * s y := by
        rw [pow_two, Finset.sum_mul_sum]
    _ = ∑ x : G, ∑ u : G, s x * s (x * u) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        exact (Fintype.sum_equiv (Equiv.mulLeft x) _ _ (fun u => rfl)).symm
    _ = ∑ x : G, ∑ u : G, s u * chi (x⁻¹ * u * x⁻¹⁻¹ * u⁻¹) := by simp_rw [hs]
    _ = ∑ u : G, s u * ∑ x : G, chi (x⁻¹ * u * x⁻¹⁻¹ * u⁻¹) := by
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ = ∑ u : G, if u ∈ center G then (Nat.card G : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hinner u]
        split_ifs with hu
        · have hsq : u * u = 1 := by
            have := pow_card_eq_one' (G := center G) (x := ⟨u, hu⟩)
            rw [hZ, pow_two] at this
            exact congrArg Subtype.val this
          simp [s, hsq, chi]
        · simp
    _ = 2 * Nat.card G := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have : ((Finset.univ.filter (· ∈ center G)).card : ℤ) = Nat.card (center G) := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        rw [this, hZ]; norm_num

end Hyp

/-- **TY converse.** If `|G| = 2m`, `|Z(G)| = 2` and every non-central class has size `2`,
then `m = 4^r` for some `r`. -/
theorem ty_converse (m : ℕ) (hG : Nat.card G = 2 * m) (hZ : Nat.card (center G) = 2)
    (hcl : ∀ x : G, x ∉ center G → classSize x = 2) : ∃ r : ℕ, m = 4 ^ r := by
  classical
  have : Fintype G := Fintype.ofFinite G
  -- `m` is a perfect square
  have hT := gauss_sum_sq hZ hcl
  set T := ∑ x : G, chi (x * x)
  rw [hG] at hT
  have h2T : (2 : ℤ) ∣ T := by
    have : (2 : ℤ) ∣ T ^ 2 := ⟨2 * m, by rw [hT]; push_cast; ring⟩
    exact Int.Prime.dvd_pow' Nat.prime_two this
  obtain ⟨s, hs⟩ := h2T
  have hm : (m : ℤ) = s ^ 2 := by
    rw [hs] at hT; push_cast at hT; nlinarith
  have hm' : m = s.natAbs ^ 2 := by
    have : ((s.natAbs ^ 2 : ℕ) : ℤ) = s ^ 2 := by push_cast; exact sq_abs s
    exact_mod_cast hm.trans this.symm
  -- `m` is a power of 2
  have hm0 : m ≠ 0 := by
    rintro rfl; rw [mul_zero] at hG; exact Nat.card_pos.ne' hG
  have hpow : m = 2 ^ m.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hm0
    intro q hq hqm
    by_contra hq2
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) q
      (hG ▸ dvd_mul_of_dvd_right hqm 2)
    have hodd : Odd (orderOf y) := hy ▸ hq.odd_of_ne_two hq2
    have := eq_one_of_odd_orderOf hZ hcl y hodd
    rw [this, orderOf_one] at hy
    exact hq.one_lt.ne hy
  -- a square that is a power of 2 is a power of 4
  have hdvd : s.natAbs ∣ 2 ^ m.primeFactorsList.length := by
    rw [← hpow, hm']; exact dvd_pow_self _ two_ne_zero
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨i, by rw [hm', hi, ← pow_mul, mul_comm, pow_mul]; norm_num⟩

end Egyptian.TYConverse
