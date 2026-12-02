import Mathlib

/-!
# The Invariance Lemma (ba:lem:inv)

* `subgroup_eq_of_card_eq` (iii): in a finite cyclic group, subgroups of the same order are equal;
  so `⟨a, b⟩ ≤ 𝔽_ℓ^×` is the unique subgroup of its order `d = [ℤ² : Λ]`.
* `inv_lemma` (i): if `(a, b)` and `(a', b')` in a finite cyclic group `G` (e.g. `𝔽_ℓ^×`) have the
  same relation lattice `{e : a^{e₁} b^{e₂} = 1}`, then some automorphism `σ` of `G` has
  `σ a = a'`, `σ b = b'`. Part (ii) is the formal consequence that automorphism-invariant data
  depend only on `(ℓ, Λ)`.
* `realisation` (iv): for every prime `ℓ`, every `m ∣ ℓ - 1` and every `α, β ∈ ℤ/m` there are
  `a, b ∈ 𝔽_ℓ^×` with relation lattice `{e : e₁α + e₂β = 0 in ℤ/m}` (every lattice with cyclic
  quotient of order `m` is such a kernel).
-/

namespace Inv

section General

variable {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]

omit [IsCyclic G] in
lemma zpow_congr {x : G} {n : ℕ} (hx : x ^ n = 1) {i j : ℤ} (h : i ≡ j [ZMOD n]) :
    x ^ i = x ^ j := by
  rw [zpow_eq_zpow_iff_modEq]
  exact Int.ModEq.of_dvd (by exact_mod_cast orderOf_dvd_of_pow_eq_one hx) h

/-- **ba:lem:inv(iii).** In a finite cyclic group, two subgroups of the same order coincide. -/
theorem subgroup_eq_of_card_eq (H K : Subgroup G) (h : Nat.card H = Nat.card K) : H = K := by
  have key : ∀ L : Subgroup G, L = (powMonoidHom (Nat.card L) : G →* G).ker := by
    intro L
    apply Subgroup.eq_of_le_of_card_ge
    · intro x hx
      rw [MonoidHom.mem_ker, powMonoidHom_apply]
      have := pow_card_eq_one' (x := (⟨x, hx⟩ : L))
      exact congrArg Subtype.val this
    · rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right (Subgroup.card_subgroup_dvd_card L)]
  rw [key H, key K, h]

omit [Finite G] [IsCyclic G] in
/-- The homomorphism `e ↦ a^{e₁} b^{e₂}` from `ℤ²` (written multiplicatively). -/
def relHom (a b : G) : Multiplicative (ℤ × ℤ) →* G where
  toFun e := a ^ (Multiplicative.toAdd e).1 * b ^ (Multiplicative.toAdd e).2
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
    rw [mul_mul_mul_comm]

/-- **ba:lem:inv(i).** Two pairs with the same relation lattice in a finite cyclic group are related
by a group automorphism. -/
theorem inv_lemma (a b a' b' : G) (h : ∀ e1 e2 : ℤ, a ^ e1 * b ^ e2 = 1 ↔ a' ^ e1 * b' ^ e2 = 1) :
    ∃ σ : G ≃* G, σ a = a' ∧ σ b = b' := by
  classical
  set φ := relHom a b
  set φ' := relHom a' b'
  have hker : φ.ker = φ'.ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    exact h _ _
  have hcard : Nat.card φ.range = Nat.card φ'.range := by
    rw [← Subgroup.index_ker, ← Subgroup.index_ker, hker]
  have hrange : φ.range = φ'.range := subgroup_eq_of_card_eq _ _ hcard
  set K := φ.range
  have memK : ∀ x, φ x ∈ K := fun x => ⟨x, rfl⟩
  have memK' : ∀ x, φ' x ∈ K := fun x => hrange ▸ ⟨x, rfl⟩
  -- the isomorphism `ψ : K → K`, `φ x ↦ φ' x`
  set ψ : K ≃* K := ((QuotientGroup.quotientKerEquivRange φ).symm.trans
      (QuotientGroup.quotientMulEquivOfEq hker)).trans
      ((QuotientGroup.quotientKerEquivRange φ').trans (MulEquiv.subgroupCongr hrange.symm))
  have hψ : ∀ x, ψ ⟨φ x, memK x⟩ = ⟨φ' x, memK' x⟩ := by
    intro x
    have e1 : (QuotientGroup.quotientKerEquivRange φ).symm ⟨φ x, memK x⟩ = (x : _ ⧸ φ.ker) := by
      rw [MulEquiv.symm_apply_eq]; rfl
    simp only [ψ, MulEquiv.trans_apply, e1]
    rfl
  obtain ⟨m, hm⟩ := MonoidHom.map_cyclic ψ.toMonoidHom
  set n := Nat.card K
  have hn : n ∣ Nat.card G := Subgroup.card_subgroup_dvd_card K
  have hN : 0 < Nat.card G := Nat.card_pos
  have hn0 : 0 < n := Nat.card_pos
  have hK1 : ∀ y : K, y ^ n = 1 := fun y => pow_card_eq_one'
  set r := m.natMod n
  have hr : (r : ℤ) ≡ m [ZMOD n] := by
    simp only [r, Int.natMod]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn0.ne'))]
    exact Int.mod_modEq m n
  -- `r` is prime to `n`, since `x ↦ x^r` is injective on `K`
  have hcop : Nat.Coprime r n := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := K)
    have hog : orderOf g = n := orderOf_eq_card_of_forall_mem_zpowers hg
    set d := Nat.gcd r n
    by_contra hnc
    have hd1 : 1 < d := by
      have hd0 : d ≠ 0 := by intro h0; rw [Nat.gcd_eq_zero_iff] at h0; omega
      by_contra hle; exact hnc (show d = 1 by omega)
    have hdn : d ∣ n := Nat.gcd_dvd_right _ _
    set y := g ^ (n / d)
    have hy1 : y ≠ 1 := by
      intro hy
      have := orderOf_dvd_of_pow_eq_one hy
      rw [hog] at this
      have := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hn0 hdn) (by omega)) this
      have : n / d < n := Nat.div_lt_self hn0 hd1
      omega
    apply hy1
    apply ψ.injective
    rw [map_one]
    have := hm y
    simp only [MulEquiv.coe_toMonoidHom] at this
    rw [this, ← zpow_congr (hK1 y) hr, zpow_natCast]
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_left r n
    rw [hc, show y = g ^ (n / d) from rfl, ← pow_mul, show n / d * (d * c) = n * c by
      rw [← mul_assoc, Nat.div_mul_cancel hdn], pow_mul, ← hog, pow_orderOf_eq_one, one_pow]
  -- lift `r mod n` to a unit `u mod |G|`
  have : NeZero (Nat.card G) := ⟨hN.ne'⟩
  have : NeZero n := ⟨hn0.ne'⟩
  obtain ⟨U, hU⟩ := ZMod.unitsMap_surjective (m := Nat.card G) hn (ZMod.unitOfCoprime r hcop)
  set u := (U : ZMod (Nat.card G)).val
  have hu : Nat.Coprime (Nat.card G) u := (ZMod.val_coe_unit_coprime U).symm
  have hur : (u : ℤ) ≡ r [ZMOD n] := by
    have := congrArg (fun z : (ZMod n)ˣ => (z : ZMod n)) hU
    simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply,
      ZMod.coe_unitOfCoprime, ZMod.cast_eq_val] at this
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    exact this
  -- the automorphism `x ↦ x^u`
  let σ : G ≃* G := { powCoprime hu with map_mul' := fun x y => mul_pow x y u }
  have hσ : ∀ x, σ x = x ^ u := fun x => rfl
  have key : ∀ x, σ (φ x) = φ' x := by
    intro x
    have h1 := hm ⟨φ x, memK x⟩
    simp only [MulEquiv.coe_toMonoidHom, hψ] at h1
    have h2 := congrArg Subtype.val h1
    simp only [Subgroup.coe_zpow] at h2
    rw [hσ, h2, ← zpow_natCast]
    have hx : (φ x) ^ n = 1 := congrArg Subtype.val (hK1 ⟨φ x, memK x⟩)
    exact zpow_congr hx (hur.trans hr)
  refine ⟨σ, ?_, ?_⟩
  · have := key (Multiplicative.ofAdd (1, 0)); simpa [φ, φ', relHom] using this
  · have := key (Multiplicative.ofAdd (0, 1)); simpa [φ, φ', relHom] using this

/-- **ba:lem:inv(ii).** Every automorphism-invariant datum `F(a, b)` depends only on the relation
lattice. -/
theorem inv_invariant {α : Type*} (F : G → G → α)
    (hF : ∀ σ : G ≃* G, ∀ a b, F (σ a) (σ b) = F a b) (a b a' b' : G)
    (h : ∀ e1 e2 : ℤ, a ^ e1 * b ^ e2 = 1 ↔ a' ^ e1 * b' ^ e2 = 1) : F a b = F a' b' := by
  obtain ⟨σ, h1, h2⟩ := inv_lemma a b a' b' h
  rw [← h1, ← h2, hF]

/-- **ba:lem:inv(ii), instances.** The orders of all `a^{e₁}b^{e₂}`, whether they are `k`-th powers,
and the order of `⟨a, b⟩` depend only on the relation lattice. -/
theorem inv_orderOf_kthPower (a b a' b' : G)
    (h : ∀ e1 e2 : ℤ, a ^ e1 * b ^ e2 = 1 ↔ a' ^ e1 * b' ^ e2 = 1) (e1 e2 : ℤ) (k : ℕ) :
    orderOf (a ^ e1 * b ^ e2) = orderOf (a' ^ e1 * b' ^ e2) ∧
      ((∃ z : G, z ^ k = a ^ e1 * b ^ e2) ↔ ∃ z : G, z ^ k = a' ^ e1 * b' ^ e2) ∧
      Nat.card (Subgroup.closure ({a, b} : Set G)) =
        Nat.card (Subgroup.closure ({a', b'} : Set G)) := by
  obtain ⟨σ, h1, h2⟩ := inv_lemma a b a' b' h
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1, ← h2, ← map_zpow, ← map_zpow, ← map_mul, MulEquiv.orderOf_eq]
  · rw [← h1, ← h2, ← map_zpow, ← map_zpow, ← map_mul]
    constructor
    · rintro ⟨z, hz⟩; exact ⟨σ z, by rw [← map_pow, hz]⟩
    · rintro ⟨z, hz⟩
      refine ⟨σ.symm z, ?_⟩
      apply σ.injective; rw [map_pow, MulEquiv.apply_symm_apply, hz]
  · rw [← h1, ← h2]
    have : Subgroup.closure ({σ a, σ b} : Set G) =
        (Subgroup.closure ({a, b} : Set G)).map σ.toMonoidHom := by
      rw [MonoidHom.map_closure]; congr 1; ext; simp [Set.image_insert_eq]
    rw [this, Subgroup.card_map_of_injective σ.injective]

end General

/-- **ba:lem:inv(iv), realisation.** For a prime `ℓ`, `m ∣ ℓ - 1` and `α, β ∈ ℤ/m`, there are
`a, b ∈ 𝔽_ℓ^×` with `a^{e₁} b^{e₂} = 1 ↔ e₁α + e₂β = 0` in `ℤ/m`. -/
theorem realisation (ℓ : ℕ) [Fact ℓ.Prime] {m : ℕ} (hm : m ∣ ℓ - 1) (α β : ZMod m) :
    ∃ a b : (ZMod ℓ)ˣ, ∀ e1 e2 : ℤ, a ^ e1 * b ^ e2 = 1 ↔ (e1 : ZMod m) * α + e2 * β = 0 := by
  have hcard : Nat.card (ZMod ℓ)ˣ = ℓ - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod ℓ)ˣ)
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by have := (Fact.out : ℓ.Prime).two_le; omega)
  set h := g ^ ((ℓ - 1) / m)
  have hoh : orderOf h = m := by
    rw [orderOf_pow' _ (Nat.div_pos (Nat.le_of_dvd (by have := (Fact.out : ℓ.Prime).two_le; omega)
      hm) hm0).ne', hg, hcard, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hm), Nat.div_div_self hm
      (by have := (Fact.out : ℓ.Prime).two_le; omega)]
  have : NeZero m := ⟨hm0.ne'⟩
  refine ⟨h ^ α.val, h ^ β.val, fun e1 e2 => ?_⟩
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add,
    ← orderOf_dvd_iff_zpow_eq_one, hoh, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp only [ZMod.natCast_val, ZMod.cast_id', id]
  ring_nf

end Inv
