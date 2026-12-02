/-
Copyright: see repository README.

# The singular ideal, nil ideals and annihilator chains (Goldie theory, part 1)

Conventions as in `PrimeIdeals.lean`: left ideals are `Ideal R`; right ideals are ideals of
`Rᵐᵒᵖ`. Everything here is proved for **left** ideals under `[IsNoetherianRing R]` (left
noetherian); the right-handed statements are obtained by applying the results to `Rᵐᵒᵖ`
(see the `op` section at the end and `Goldie.lean`).

* `exists_leftAnn_pow_eq`: in a left noetherian ring the chain `l(a) ⊆ l(a²) ⊆ ⋯` stabilizes;
  `disjoint_leftAnn_span_pow`: past the stabilization point `l(aʲ) ∩ R aᵏ = 0`.
* `isEssential_range_of_injective`: an injective endomorphism of a noetherian module has
  essential image; `isEssential_span_singleton`: if `l(c) = 0` then `R c` is an essential left
  ideal (left noetherian ring).
* `singularIdeal R`: the left singular ideal `Z(R) = {x | l(x) is essential}`, a two-sided ideal;
  `isNilpotent_of_mem_singularIdeal`: in a left noetherian ring it is nil.
* `IsSemiprimeRing.eq_bot_of_isNil`: a semiprime ring with ACC on left annihilators (here: left
  noetherian) has no nonzero nil left ideals.
* `IsSemiprimeRing.singularIdeal_eq_bot`: a semiprime left noetherian ring is left nonsingular.
* Right-handed forms: `exists_rAnnSet_stable` (ACC on right annihilators in a right noetherian
  ring), `rightAnn_singleton_eq`, `IsSemiprimeRing.eq_zero_of_isEssential_rightAnn` (right
  nonsingularity of a semiprime right noetherian ring), `isSemiprimeRing_op_iff`,
  `isPrimeRing_op_iff`.
-/
import Essential
import PrimeIdeals
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Tactic.NoncommRing

namespace JacobsonConjecture

open Ideal Submodule

variable {R : Type*} [Ring R]

section Chains

theorem mem_leftAnn_singleton {a x : R} : x ∈ leftAnn ({a} : Set R) ↔ x * a = 0 := by
  simp [mem_leftAnn]

/-- In a left noetherian ring the left annihilators `l(aⁿ)` stabilize. -/
theorem exists_leftAnn_pow_eq [IsNoetherianRing R] (a : R) :
    ∃ n, ∀ m, n ≤ m → leftAnn ({a ^ m} : Set R) = leftAnn ({a ^ n} : Set R) := by
  have hmono : Monotone fun k : ℕ => leftAnn ({a ^ k} : Set R) := by
    intro i j hij x hx
    rw [mem_leftAnn_singleton] at hx ⊢
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [pow_add, ← mul_assoc, hx, zero_mul]
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R)
    ⟨_, hmono⟩
  exact ⟨n, fun m hm => (hn m hm).symm⟩

/-- Past the stabilization point of `l(aⁿ)`, `l(aʲ) ∩ R aᵏ = 0` for every `j` and `k ≥ n`. -/
theorem disjoint_leftAnn_span_pow {a : R} {n : ℕ}
    (hn : ∀ m, n ≤ m → leftAnn ({a ^ m} : Set R) = leftAnn ({a ^ n} : Set R))
    (j : ℕ) {k : ℕ} (hk : n ≤ k) :
    Disjoint (leftAnn ({a ^ j} : Set R)) (span R ({a ^ k} : Set R)) := by
  rw [Submodule.disjoint_def]
  intro z hz hz'
  obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp hz'
  rw [mem_leftAnn_singleton, smul_eq_mul, mul_assoc, ← pow_add] at hz
  have h1 : y ∈ leftAnn ({a ^ (k + j)} : Set R) := mem_leftAnn_singleton.mpr hz
  rw [hn _ (le_trans hk (Nat.le_add_right k j)), mem_leftAnn_singleton] at h1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [smul_eq_mul, pow_add, ← mul_assoc, h1, zero_mul]

end Chains

section Injective

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Auxiliary chain `T 0 = L`, `T (n+1) = L + f(T n)`. -/
private def iterSup (L : Submodule R M) (f : M →ₗ[R] M) : ℕ → Submodule R M
  | 0 => L
  | n + 1 => L ⊔ (iterSup L f n).map f

/-- Auxiliary chain `L, f L, f² L, …`. -/
private def iterMap (L : Submodule R M) (f : M →ₗ[R] M) : ℕ → Submodule R M
  | 0 => L
  | n + 1 => (iterMap L f n).map f

/-- Auxiliary chain `f M, f² M, …`. -/
private def iterRange (f : M →ₗ[R] M) : ℕ → Submodule R M
  | 0 => LinearMap.range f
  | n + 1 => (iterRange f n).map f

/-- An **injective endomorphism of a noetherian module has essential image**. -/
theorem isEssential_range_of_injective [IsNoetherian R M] (f : M →ₗ[R] M)
    (hf : Function.Injective f) : IsEssential (LinearMap.range f) := by
  intro L hL
  by_contra hL0
  let T := iterSup L f
  let Ln := iterMap L f
  let Rg := iterRange f
  have hT0 : T 0 = L := rfl
  have hTs : ∀ n, T (n + 1) = L ⊔ (T n).map f := fun _ => rfl
  have hLs : ∀ n, Ln (n + 1) = (Ln n).map f := fun _ => rfl
  have hRs : ∀ n, Rg (n + 1) = (Rg n).map f := fun _ => rfl
  have hmono : ∀ n, T n ≤ T (n + 1) := by
    intro n
    induction n with
    | zero => exact le_sup_left
    | succ n ih => rw [hTs (n + 1), hTs n]; exact sup_le_sup_left (Submodule.map_mono ih) _
  have hLT : ∀ n, Ln n ≤ T n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [hLs, hTs]; exact (Submodule.map_mono ih).trans le_sup_right
  have hLR : ∀ n, Ln (n + 1) ≤ Rg n := by
    intro n
    induction n with
    | zero => exact LinearMap.map_le_range
    | succ n ih => rw [hLs, hRs]; exact Submodule.map_mono ih
  have hLne : ∀ n, Ln n ≠ ⊥ := by
    intro n
    induction n with
    | zero => exact hL0
    | succ n ih =>
      rw [hLs]
      intro h
      apply ih
      rw [← Submodule.map_bot f] at h
      exact Submodule.map_injective_of_injective hf h
  have hdis : ∀ n, Disjoint (T n) (Rg n) := by
    intro n
    induction n with
    | zero => exact hL.symm
    | succ n ih =>
      rw [hTs, hRs, Submodule.disjoint_def]
      intro z hz hz'
      obtain ⟨l, hl, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨t, ht, rfl⟩ := Submodule.mem_map.mp hy
      obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.mp hz'
      have hl0 : l = 0 := by
        have hlr : l ∈ LinearMap.range f := ⟨w - t, by rw [map_sub, hwz]; abel⟩
        exact Submodule.disjoint_def.mp hL _ hlr hl
      subst hl0
      rw [zero_add] at hwz ⊢
      have htw : w = t := hf hwz
      subst htw
      rw [Submodule.disjoint_def.mp ih w ht hw, map_zero]
  have hstrict : ∀ n, T n < T (n + 1) := by
    intro n
    refine lt_of_le_of_ne (hmono n) fun heq => hLne (n + 1) ?_
    have h1 : Ln (n + 1) ≤ T n := (hLT (n + 1)).trans heq.symm.le
    exact (Submodule.eq_bot_iff _).mpr fun z hz =>
      Submodule.disjoint_def.mp (hdis n) z (h1 hz) (hLR n hz)
  have hT : Monotone T := monotone_nat_of_le_succ hmono
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R M)
    ⟨T, hT⟩
  exact (hstrict n).ne (hn (n + 1) (Nat.le_succ n))

end Injective

/-- In a left noetherian ring, if `l(c) = 0` (i.e. `c` is right regular) then `R c` is an
essential left ideal. -/
theorem isEssential_span_singleton [IsNoetherianRing R] {c : R}
    (hc : ∀ y : R, y * c = 0 → y = 0) : IsEssential (span R ({c} : Set R)) := by
  rw [← LinearMap.range_toSpanSingleton]
  refine isEssential_range_of_injective _ fun x y hxy => ?_
  have : (x - y) * c = 0 := by
    simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hxy
    rw [sub_mul, hxy, sub_self]
  exact sub_eq_zero.mp (hc _ this)

section SingularIdeal

/-- The left annihilator of `c * x` is the preimage of `l(x)` under right multiplication by
`c`. -/
theorem leftAnn_singleton_mul (c x : R) :
    leftAnn ({c * x} : Set R) =
      Submodule.comap (LinearMap.toSpanSingleton R R c) (leftAnn ({x} : Set R)) := by
  ext y
  simp only [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul,
    mem_leftAnn_singleton, mul_assoc]

variable (R) in
/-- The **left singular ideal** `Z(R) = {x | l(x) is an essential left ideal}`. -/
def singularIdeal : Ideal R where
  carrier := {x | IsEssential (leftAnn ({x} : Set R))}
  add_mem' := by
    intro x y hx hy
    refine (IsEssential.inf hx hy).mono fun z hz => ?_
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hz
    rw [mem_leftAnn_singleton] at h1 h2 ⊢
    rw [mul_add, h1, h2, add_zero]
  zero_mem' := by
    refine isEssential_top.mono fun z _ => ?_
    rw [mem_leftAnn_singleton, mul_zero]
  smul_mem' := by
    intro c x hx
    show IsEssential (leftAnn ({c • x} : Set R))
    rw [smul_eq_mul, leftAnn_singleton_mul]
    exact hx.comap _

theorem mem_singularIdeal {x : R} :
    x ∈ singularIdeal R ↔ IsEssential (leftAnn ({x} : Set R)) := Iff.rfl

instance : (singularIdeal R).IsTwoSided :=
  ⟨fun b hx => by
    rw [mem_singularIdeal] at hx ⊢
    refine hx.mono fun z hz => ?_
    rw [mem_leftAnn_singleton] at hz ⊢
    rw [← mul_assoc, hz, zero_mul]⟩

/-- In a left noetherian ring the left singular ideal is nil. -/
theorem isNilpotent_of_mem_singularIdeal [IsNoetherianRing R] {x : R}
    (hx : x ∈ singularIdeal R) : IsNilpotent x := by
  obtain ⟨n, hn⟩ := exists_leftAnn_pow_eq x
  have hdis := disjoint_leftAnn_span_pow hn 1 le_rfl
  rw [pow_one] at hdis
  have h := (mem_singularIdeal.mp hx).eq_bot_of_disjoint hdis
  exact ⟨n, by simpa using h⟩

end SingularIdeal

section Nil

/-- `a (x a)ʲ = (a x)ʲ a`. -/
theorem mul_pow_mul_comm (a x : R) (j : ℕ) : a * (x * a) ^ j = (a * x) ^ j * a := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ← mul_assoc, ih, pow_succ]; noncomm_ring

/-- **No nonzero nil left ideals.** In a semiprime left noetherian ring (ACC on left
annihilators is what is used), every nil left ideal is zero. -/
theorem IsSemiprimeRing.eq_bot_of_isNil (hR : IsSemiprimeRing R) [IsNoetherianRing R]
    {N : Ideal R} (hN : ∀ x ∈ N, IsNilpotent x) : N = ⊥ := by
  by_contra hne
  obtain ⟨a₀, ha₀N, ha₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let S : Set (Ideal R) := {K | ∃ a ∈ N, a ≠ 0 ∧ leftAnn ({a} : Set R) = K}
  obtain ⟨K, ⟨a, haN, ha0, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) S
      ⟨_, a₀, ha₀N, ha₀, rfl⟩
  -- key: `(x a)² = 0` for every `x`
  have key : ∀ x : R, x * a * (x * a) = 0 := by
    intro x
    set u := x * a with hu
    have step : ∀ j, u ^ (j + 2) = 0 → u * u = 0 ∨ u ^ (j + 1) = 0 := by
      intro j hj
      by_cases hb : a * u ^ j = 0
      · right
        rw [pow_succ', hu, mul_assoc, hb, mul_zero]
      · left
        have hbN : a * u ^ j ∈ N := by
          rw [hu, mul_pow_mul_comm]
          exact N.mul_mem_left _ haN
        have hle : leftAnn ({a} : Set R) ≤ leftAnn ({a * u ^ j} : Set R) := by
          intro y hy
          rw [mem_leftAnn_singleton] at hy ⊢
          rw [← mul_assoc, hy, zero_mul]
        have heq : leftAnn ({a} : Set R) = leftAnn ({a * u ^ j} : Set R) :=
          eq_of_le_of_not_lt hle (hmax _ ⟨_, hbN, hb, rfl⟩)
        have h1 : x * a * x ∈ leftAnn ({a * u ^ j} : Set R) := by
          rw [mem_leftAnn_singleton]
          calc x * a * x * (a * u ^ j) = u * u * u ^ j := by rw [hu]; noncomm_ring
            _ = u ^ (j + 2) := by rw [← pow_two, ← pow_add, add_comm]
            _ = 0 := hj
        rw [← heq, mem_leftAnn_singleton] at h1
        rw [hu, ← mul_assoc, h1]
    have desc : ∀ m, u ^ (m + 2) = 0 → u * u = 0 := by
      intro m
      induction m with
      | zero => intro h; rwa [← pow_two]
      | succ m ih =>
        intro h
        rcases step (m + 1) h with h' | h'
        · exact h'
        · exact ih h'
    obtain ⟨k, hk⟩ := hN _ (N.mul_mem_left x haN)
    exact desc k (by rw [pow_add, hk, zero_mul])
  apply ha0
  have hxa : ∀ x : R, x * a = 0 := by
    intro x
    refine (isSemiprimeRing_iff.mp hR) (x * a) fun r => ?_
    calc x * a * r * (x * a)
        = (x + r * x) * a * ((x + r * x) * a) - x * a * (x * a)
            - r * x * a * (r * x * a) - r * (x * a * (x * a)) := by noncomm_ring
      _ = 0 := by rw [key, key, key (r * x), mul_zero]; simp
  simpa using hxa 1

/-- A **semiprime left noetherian ring is left nonsingular**. -/
theorem IsSemiprimeRing.singularIdeal_eq_bot (hR : IsSemiprimeRing R) [IsNoetherianRing R] :
    singularIdeal R = ⊥ :=
  hR.eq_bot_of_isNil fun _ hx => isNilpotent_of_mem_singularIdeal hx

/-- Elementwise left nonsingularity: if `l(x)` is essential then `x = 0`. -/
theorem IsSemiprimeRing.eq_zero_of_isEssential_leftAnn (hR : IsSemiprimeRing R)
    [IsNoetherianRing R] {x : R} (hx : IsEssential (leftAnn ({x} : Set R))) : x = 0 := by
  have : x ∈ singularIdeal R := hx
  rwa [hR.singularIdeal_eq_bot, Submodule.mem_bot] at this

end Nil

section Op

open MulOpposite

theorem isSemiprimeRing_op_iff : IsSemiprimeRing Rᵐᵒᵖ ↔ IsSemiprimeRing R := by
  rw [isSemiprimeRing_iff, isSemiprimeRing_iff]
  constructor
  · intro h a ha
    refine op_injective (h (op a) fun r => unop_injective ?_)
    simpa [mul_assoc] using ha (unop r)
  · intro h a ha
    refine unop_injective (h (unop a) fun r => op_injective ?_)
    simpa [mul_assoc] using ha (op r)

theorem isPrimeRing_op_iff : IsPrimeRing Rᵐᵒᵖ ↔ IsPrimeRing R := by
  rw [isPrimeRing_iff, isPrimeRing_iff]
  constructor
  · rintro ⟨hnt, h⟩
    refine ⟨MulOpposite.unop_injective.nontrivial, fun a b hab => ?_⟩
    have := h (op b) (op a) fun r => unop_injective (by simpa [mul_assoc] using hab (unop r))
    rcases this with h1 | h1
    · exact Or.inr (op_injective h1)
    · exact Or.inl (op_injective h1)
  · rintro ⟨hnt, h⟩
    refine ⟨inferInstance, fun a b hab => ?_⟩
    have := h (unop b) (unop a) fun r => op_injective (by simpa [mul_assoc] using hab (op r))
    rcases this with h1 | h1
    · exact Or.inr (unop_injective h1)
    · exact Or.inl (unop_injective h1)

/-- The right annihilator `r(x)` (a right ideal) is the left annihilator of `op x` in `Rᵐᵒᵖ`. -/
theorem rightAnn_singleton_eq (x : R) :
    rightAnn ({x} : Set R) = leftAnn ({op x} : Set Rᵐᵒᵖ) := by
  ext y
  rw [mem_leftAnn_singleton]
  constructor
  · intro h
    exact unop_injective (by simpa using h x rfl)
  · intro h s hs
    rw [Set.mem_singleton_iff.mp hs]
    simpa using congrArg unop h

/-- **ACC on right annihilators** in a right noetherian ring: every increasing chain of right
annihilators `r(S₀) ⊆ r(S₁) ⊆ ⋯` stabilizes. -/
theorem exists_rAnnSet_stable [IsNoetherianRing Rᵐᵒᵖ] (S : ℕ → Set R)
    (hS : Monotone fun n => rAnnSet (S n)) : ∃ n, ∀ m, n ≤ m → rAnnSet (S m) = rAnnSet (S n) := by
  have hmono : Monotone fun n => rightAnn (S n) := fun i j hij x hx =>
    (op_mem_rightAnn (x := unop x)).mpr (hS hij ((op_mem_rightAnn (x := unop x)).mp hx))
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian Rᵐᵒᵖ Rᵐᵒᵖ) ⟨_, hmono⟩
  refine ⟨n, fun m hm => Set.ext fun x => ?_⟩
  rw [← op_mem_rightAnn, ← op_mem_rightAnn]
  exact (SetLike.ext_iff.mp (hn m hm) (op x)).symm

/-- The right singular ideal of a semiprime right noetherian ring is zero: if `r(x)` is an
essential right ideal then `x = 0`. -/
theorem IsSemiprimeRing.eq_zero_of_isEssential_rightAnn (hR : IsSemiprimeRing R)
    [IsNoetherianRing Rᵐᵒᵖ] {x : R} (hx : IsEssential (rightAnn ({x} : Set R))) : x = 0 := by
  rw [rightAnn_singleton_eq] at hx
  exact op_injective ((isSemiprimeRing_op_iff.mpr hR).eq_zero_of_isEssential_leftAnn hx)

end Op

end JacobsonConjecture
