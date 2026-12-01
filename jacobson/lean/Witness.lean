/-
Jacobson's conjecture: elementary witness lemmas (notes 18, 20, 23 of ~/math/jacobson/directions;
paper `jacobson_reductions.tex`, Lemma `lem:Hcr`, Corollary `cor:principal`,
Proposition `prop:stableann`, Theorem `thm:finanncrit` in its (JT_k) form).

Throughout `J` and `H` are two-sided ideals of a ring `R`. "Right ideal `cR`" is expressed
elementwise (`∃ r, x = c * r`), and "the image of `c` in `R ⧸ H` has zero right annihilator"
is expressed as `∀ r, c * r ∈ H → r ∈ H`.

* `eq_zero_of_mem_inter_mul` (Lemma 20.1): if `J * H = 0`, `c ∈ J` and `c` is right regular
  modulo `H`, then `H ∩ cR = 0`.
* `not_principal_cofinal` (Cor 20.4): if `0 ≠ H ≤ Jⁿ` for all `n`, `J * H = H * J = 0`,
  then no `c ∈ J`, right regular modulo `H`, has `Jᵐ ⊆ cR + H`.
* `annChain`, `exists_stable_annChain` (Prop 23.3): the chain `Aₙ = {x | Jⁿ x ⊆ H}` of
  two-sided ideals is increasing, contains `H`, and stabilises at some `A` (left noetherian)
  with `J^{m+1} A = 0` (if `J H = 0`) and `J x ⊆ A → x ∈ A`.
* `jOmega_eq_bot_of_JT` (Thm 18.3, (JT_k) form, left-module mirror): if, for some `k`, every
  left ideal `K ≤ Jᵏ` that is maximal among those avoiding some element contains `Jⁿ * Jᵏ`
  for some `n`, then `J_ω = 0` (left noetherian).
-/
import Reductions

namespace JacobsonConjecture

open Ideal

section Witness

variable {R : Type*} [Ring R] (J H : Ideal R)

/-- **Lemma 20.1.** If `J * H = 0` elementwise, `c ∈ J`, and `c` is right regular modulo `H`,
then `H ∩ cR = 0`. -/
theorem eq_zero_of_mem_inter_mul (hJH : ∀ j ∈ J, ∀ h ∈ H, j * h = 0) {c : R} (hc : c ∈ J)
    (hreg : ∀ r, c * r ∈ H → r ∈ H) {x : R} (hxH : x ∈ H) (hxc : ∃ r, x = c * r) : x = 0 := by
  obtain ⟨r, rfl⟩ := hxc
  exact hJH c hc r (hreg r hxH)

/-- **Corollary 20.4.** Suppose `0 ≠ H ≤ Jⁿ` for every `n` and `J * H = H * J = 0`. Then no
`c ∈ J` that is right regular modulo `H` satisfies `Jᵐ ⊆ cR + H` for some `m`. -/
theorem not_principal_cofinal (hH : H ≠ ⊥) (hHpow : ∀ n : ℕ, H ≤ J ^ n)
    (hJH : ∀ j ∈ J, ∀ h ∈ H, j * h = 0) (hHJ : ∀ h ∈ H, ∀ j ∈ J, h * j = 0)
    {c : R} (hc : c ∈ J) (hreg : ∀ r, c * r ∈ H → r ∈ H) (m : ℕ)
    (hcof : ∀ x ∈ J ^ m, ∃ r, x - c * r ∈ H) : False := by
  -- every element of `J^(m+1) = J^m * J` lies in `cR`
  have key : ∀ x ∈ J ^ (m + 1), ∃ r, x = c * r := by
    intro x hx
    rw [Submodule.pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      obtain ⟨r, hr⟩ := hcof a ha
      refine ⟨r * b, ?_⟩
      have h0 : (a - c * r) * b = 0 := hHJ _ hr b hb
      calc a * b = (a - c * r) * b + c * (r * b) := by noncomm_ring
        _ = c * (r * b) := by rw [h0, zero_add]
    · rintro x y ⟨r₁, rfl⟩ ⟨r₂, rfl⟩
      exact ⟨r₁ + r₂, by rw [mul_add]⟩
  obtain ⟨h, hh, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH
  exact hne (eq_zero_of_mem_inter_mul J H hJH hc hreg hh (key h (hHpow (m + 1) hh)))

variable [J.IsTwoSided] [H.IsTwoSided]

/-- The ideal `Aₙ = {x | Jⁿ x ⊆ H}`. -/
def annChain (n : ℕ) : Ideal R where
  carrier := {x | ∀ y ∈ J ^ n, y * x ∈ H}
  add_mem' := by
    intro a b ha hb y hy
    rw [mul_add]
    exact H.add_mem (ha y hy) (hb y hy)
  zero_mem' := by
    intro y _
    rw [mul_zero]
    exact H.zero_mem
  smul_mem' := by
    intro c x hx y hy
    rw [smul_eq_mul, ← mul_assoc]
    exact hx _ ((J ^ n).mul_mem_right c hy)

omit [H.IsTwoSided] in
lemma mem_annChain {n : ℕ} {x : R} : x ∈ annChain J H n ↔ ∀ y ∈ J ^ n, y * x ∈ H :=
  Iff.rfl

instance (n : ℕ) : (annChain J H n).IsTwoSided :=
  ⟨fun b hx y hy => by
    rw [← mul_assoc]
    exact H.mul_mem_right b (hx y hy)⟩

omit [H.IsTwoSided] in
lemma le_annChain (n : ℕ) : H ≤ annChain J H n := fun _ hx y _ => H.mul_mem_left y hx

omit [H.IsTwoSided] in
lemma annChain_le_succ (n : ℕ) : annChain J H n ≤ annChain J H (n + 1) := by
  intro x hx y hy
  rw [Ideal.IsTwoSided.pow_succ] at hy
  refine Submodule.mul_induction_on hy ?_ ?_
  · intro b _ a ha
    rw [mul_assoc]
    exact H.mul_mem_left b (hx a ha)
  · intro u v hu hv
    rw [add_mul]
    exact H.add_mem hu hv

lemma annChain_mono : Monotone (annChain J H) :=
  monotone_nat_of_le_succ (annChain_le_succ J H)

/-- **Proposition 23.3 (stable annihilator ideal).** In a left noetherian ring the chain
`Aₙ = {x | Jⁿ x ⊆ H}` stabilises at some `A = Aₘ`; it contains `H`, it is closed under
`J x ⊆ A → x ∈ A`, and if `J * H = 0` then `J^{m+1} * A = 0`. -/
theorem exists_stable_annChain [IsNoetherianRing R] :
    ∃ m : ℕ, (∀ k, m ≤ k → annChain J H k = annChain J H m) ∧
      H ≤ annChain J H m ∧
      (∀ x : R, (∀ j ∈ J, j * x ∈ annChain J H m) → x ∈ annChain J H m) ∧
      ((∀ j ∈ J, ∀ h ∈ H, j * h = 0) → ∀ y ∈ J ^ (m + 1), ∀ x ∈ annChain J H m, y * x = 0) := by
  obtain ⟨m, hm⟩ := (monotone_stabilizes_iff_noetherian (R := R) (M := R)).2 inferInstance
    ⟨annChain J H, annChain_mono J H⟩
  have hstab : ∀ k, m ≤ k → annChain J H k = annChain J H m := fun k hk => (hm k hk).symm
  refine ⟨m, hstab, le_annChain J H m, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ annChain J H (m + 1) := by
      intro y hy
      rw [Submodule.pow_succ] at hy
      refine Submodule.mul_induction_on hy ?_ ?_
      · intro a ha b hb
        rw [mul_assoc]
        exact hx b hb a ha
      · intro u v hu hv
        rw [add_mul]
        exact H.add_mem hu hv
    rwa [hstab (m + 1) (Nat.le_succ m)] at hx'
  · intro hJH y hy x hx
    rw [Ideal.IsTwoSided.pow_succ] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro b hb a ha
      rw [mul_assoc]
      exact hJH b hb _ (hx a ha)
    · intro u v hu hv
      rw [add_mul, hu, hv, add_zero]

end Witness

section JT

variable {R : Type*} [Ring R]

/-- **Theorem 18.3, (JT_k) form (left-module mirror).** Let `R` be left noetherian and `k : ℕ`.
Suppose every left ideal `K ≤ Jᵏ` that is maximal among left ideals `≤ Jᵏ` avoiding some
element `x` contains `Jⁿ * Jᵏ` for some `n` (i.e. the "subdirectly irreducible" quotient
`Jᵏ / K` is killed by a power of `J`). Then `J_ω = 0`. -/
theorem jOmega_eq_bot_of_JT [IsNoetherianRing R] (k : ℕ)
    (hJT : ∀ (K : Ideal R) (x : R), K ≤ (Ring.jacobson R) ^ k → x ∉ K →
      (∀ K' : Ideal R, K' ≤ (Ring.jacobson R) ^ k → x ∉ K' → ¬ K < K') →
      ∃ n : ℕ, (Ring.jacobson R) ^ n * (Ring.jacobson R) ^ k ≤ K) :
    jOmega R = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  by_contra hx0
  set Jk := (Ring.jacobson R) ^ k
  let S : Set (Ideal R) := {K | K ≤ Jk ∧ x ∉ K}
  have hS : S.Nonempty := ⟨⊥, bot_le, by simpa [Submodule.mem_bot] using hx0⟩
  obtain ⟨K, ⟨hKle, hxK⟩, hmax⟩ :=
    (set_has_maximal_iff_noetherian (R := R) (M := R)).2 inferInstance S hS
  obtain ⟨n, hn⟩ := hJT K x hKle hxK (fun K' h1 h2 => hmax K' ⟨h1, h2⟩)
  apply hxK
  apply hn
  have hxnk : x ∈ (Ring.jacobson R) ^ (n + k) := by
    rw [Submodule.mem_iInf] at hx
    exact hx (n + k)
  rwa [Ideal.IsTwoSided.pow_add] at hxnk

end JT

end JacobsonConjecture
