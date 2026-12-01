/-
# Theorem 10 (the quadratic fibre): arithmetic core

`𝒪 = ℤ[β]` with `β² = sβ + t`; elements `p + qβ ↔ (p, q)`; norm `N(p,q) = p² + spq − tq²`.
A character `ℓ ∈ Hom(𝒪, ℝ/ℤ)` is `y = (ℓ(1), ℓ(β)) ∈ ℝ²`, `ℓ(p + qβ) = p y₁ + q y₂`.
`E_𝒪(c) = {y : c ≤ |N(η)|·‖ℓ(η)‖ for all η ≠ 0}`.

* `EO_invariant`: multiplication by a unit `ε = e + fβ` maps `E_𝒪(c)` into itself (same `c`).
* `EO_return`: return-time bound `c ≤ |N(ε − 1)|·‖(M_ε y)₁ − y₁‖`.
* `character_bound`: if `(α, β) ∈ E_c` (β the real root), then `ℓ_α = (0, α)` satisfies
  `c·|β − β'|/2 ≤ |N(p + qβ)|·‖qα‖` for all `q ≠ 0`.
-/
import Classical

open Littlewood.Classical

namespace Littlewood.Quadratic

variable (s t : ℤ)

/-- The norm form of `ℤ[β]`, `β² = sβ + t`. -/
def Nf (p q : ℤ) : ℤ := p ^ 2 + s * p * q - t * q ^ 2

/-- Multiplication `(e + fβ)(p + qβ)` in coordinates. -/
def mulO (e f p q : ℤ) : ℤ × ℤ := (e * p + t * f * q, e * q + f * p + s * f * q)

lemma Nf_mul (e f p q : ℤ) :
    Nf s t (mulO s t e f p q).1 (mulO s t e f p q).2 = Nf s t e f * Nf s t p q := by
  simp only [Nf, mulO]; ring

/-- Multiplying by the conjugate `(e + sf) − fβ` returns `N(ε)·η`. -/
lemma mulO_conj (e f p q : ℤ) :
    mulO s t (e + s * f) (-f) (mulO s t e f p q).1 (mulO s t e f p q).2 =
      (Nf s t e f * p, Nf s t e f * q) := by
  simp only [mulO, Nf, Prod.mk.injEq]; constructor <;> ring

/-- The set `E_𝒪(c)` of characters. -/
def EO (c : ℝ) : Set (ℝ × ℝ) :=
  {y | ∀ p q : ℤ, (p, q) ≠ (0, 0) → c ≤ |(Nf s t p q : ℝ)| * dZ (p * y.1 + q * y.2)}

/-- The toral automorphism `(M_ε ℓ)(η) = ℓ(εη)` for `ε = e + fβ`. -/
def Mmap (e f : ℤ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (e * y.1 + f * y.2, t * f * y.1 + (e + s * f) * y.2)

/-- **Theorem 10(1).**  A unit `ε` maps `E_𝒪(c)` into itself, with the same constant. -/
theorem EO_invariant (e f : ℤ) (hunit : Nf s t e f = 1 ∨ Nf s t e f = -1) (c : ℝ) (y : ℝ × ℝ)
    (hy : y ∈ EO s t c) : Mmap s t e f y ∈ EO s t c := by
  intro p q hpq
  have hne : (e * p + t * f * q, e * q + f * p + s * f * q) ≠ ((0 : ℤ), (0 : ℤ)) := by
    intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hc := mulO_conj s t e f p q
    simp only [mulO, Prod.mk.injEq] at hc
    rw [h1, h2] at hc
    obtain ⟨c1, c2⟩ := hc
    apply hpq
    rcases hunit with hu | hu
    · rw [hu] at c1 c2; simp only [Prod.mk.injEq]; constructor <;> linarith
    · rw [hu] at c1 c2; simp only [Prod.mk.injEq]; constructor <;> linarith
  have h := hy _ _ hne
  have hmul : Nf s t (e * p + t * f * q) (e * q + f * p + s * f * q) = Nf s t e f * Nf s t p q := by
    simp only [Nf]; ring
  rw [hmul] at h
  have habs : |((Nf s t e f * Nf s t p q : ℤ) : ℝ)| = |(Nf s t p q : ℝ)| := by
    push_cast; rw [abs_mul]; rcases hunit with hu | hu <;> simp [hu]
  rw [habs] at h
  have e1 : ((e * p + t * f * q : ℤ) : ℝ) * y.1 + ((e * q + f * p + s * f * q : ℤ) : ℝ) * y.2 =
      (p : ℝ) * (Mmap s t e f y).1 + (q : ℝ) * (Mmap s t e f y).2 := by
    simp only [Mmap]; push_cast; ring
  rwa [e1] at h

/-- **Theorem 10(2), core.**  For `y ∈ E_𝒪(c)` and a unit `ε = e + fβ ≠ 1`,
`c ≤ |N(ε − 1)| · ‖(M_ε y)₁ − y₁‖`. -/
theorem EO_return (c : ℝ) (y : ℝ × ℝ) (hy : y ∈ EO s t c) (e f : ℤ) (hne : (e - 1, f) ≠ (0, 0)) :
    c ≤ |(Nf s t (e - 1) f : ℝ)| * dZ ((Mmap s t e f y).1 - y.1) := by
  have h := hy (e - 1) f hne
  have e1 : ((e - 1 : ℤ) : ℝ) * y.1 + (f : ℝ) * y.2 = (Mmap s t e f y).1 - y.1 := by
    simp only [Mmap]; push_cast; ring
  rwa [e1] at h

lemma dZ_neg (x : ℝ) : dZ (-x) = dZ x := by
  apply le_antisymm
  · calc dZ (-x) ≤ |-x - ((-round x : ℤ) : ℝ)| := dZ_le _ _
      _ = dZ x := by rw [dZ]; push_cast; rw [← abs_neg]; ring_nf
  · calc dZ x ≤ |x - ((-round (-x) : ℤ) : ℝ)| := dZ_le _ _
      _ = dZ (-x) := by rw [dZ]; push_cast; rw [← abs_neg]; ring_nf

/-- `q ≠ 0`: `|q|·‖qα‖·‖qβ‖ ≥ c` for `(α,β) ∈ E_c` (negative `q` by symmetry). -/
lemma Edelta_int {c α β : ℝ} (hx : (α, β) ∈ Edelta c) (q : ℤ) (hq : q ≠ 0) :
    c ≤ |(q : ℝ)| * dZ (q * α) * dZ (q * β) := by
  have hn : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hq
  have h := hx q.natAbs hn
  simp only at h
  have hcast : ((q.natAbs : ℕ) : ℝ) = |(q : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hcast] at h
  have key : ∀ x : ℝ, dZ (|(q : ℝ)| * x) = dZ (q * x) := by
    intro x
    rcases abs_choice (q : ℝ) with h' | h' <;> rw [h']
    rw [neg_mul, dZ_neg]
  rwa [key, key] at h

/-- **Theorem 10(4), core.**  Let `β` be a real root of `X² = sX + t` and `(α, β) ∈ E_c`.  Then the
character `ℓ_α = (0, α)` (i.e. `ℓ_α(p + qβ) = qα`) satisfies
`c·|β − β'|/2 ≤ |N(p + qβ)|·‖qα‖` for every `q ≠ 0`, where `β' = s − β`. -/
theorem character_bound (β : ℝ) (hβ : β ^ 2 = s * β + t) {α c : ℝ} (hx : (α, β) ∈ Edelta c)
    (p q : ℤ) (hq : q ≠ 0) :
    c * |2 * β - s| / 2 ≤ |(Nf s t p q : ℝ)| * dZ ((p : ℝ) * 0 + q * α) := by
  set A : ℝ := p + q * β
  set A' : ℝ := p + q * (s - β)
  have hN : (Nf s t p q : ℝ) = A * A' := by
    simp only [Nf, A, A']; push_cast
    linear_combination (q : ℝ) ^ 2 * hβ
  have hA : dZ (q * β) ≤ |A| := by
    have := dZ_le (q * β) (-p)
    simp only [A]; push_cast at this; rwa [show (q : ℝ) * β - -p = p + q * β by ring] at this
  have hA' : dZ (q * β) ≤ |A'| := by
    have := dZ_le (q * β) (p + q * s)
    simp only [A']; push_cast at this
    rwa [show (q : ℝ) * β - (p + q * s) = -(p + q * (s - β)) by ring, abs_neg] at this
  have hdiff : |A - A'| = |(q : ℝ)| * |2 * β - s| := by
    simp only [A, A']; rw [← abs_mul]; congr 1; ring
  have hmax : |(q : ℝ)| * |2 * β - s| / 2 ≤ max |A| |A'| := by
    have := abs_sub A A'
    rw [hdiff] at this
    have := le_max_left |A| |A'|
    have := le_max_right |A| |A'|
    linarith
  have hprod : dZ (q * β) * (|(q : ℝ)| * |2 * β - s| / 2) ≤ |A| * |A'| := by
    rcases le_total |A| |A'| with h | h
    · rw [max_eq_right h] at hmax
      exact mul_le_mul hA hmax (by positivity) (abs_nonneg _)
    · rw [max_eq_left h] at hmax
      calc dZ (q * β) * (|(q : ℝ)| * |2 * β - s| / 2) ≤ |A'| * |A| :=
            mul_le_mul hA' hmax (by positivity) (abs_nonneg _)
        _ = |A| * |A'| := mul_comm _ _
  have key := Edelta_int hx q hq
  rw [hN, abs_mul, show (p : ℝ) * 0 + q * α = q * α by ring]
  have hdα := dZ_nonneg ((q : ℝ) * α)
  calc c * |2 * β - s| / 2 ≤ (|(q : ℝ)| * dZ (q * α) * dZ (q * β)) * |2 * β - s| / 2 := by
        have := abs_nonneg (2 * β - s); nlinarith
    _ = dZ (q * α) * (dZ (q * β) * (|(q : ℝ)| * |2 * β - s| / 2)) := by ring
    _ ≤ dZ (q * α) * (|A| * |A'|) := mul_le_mul_of_nonneg_left hprod hdα
    _ = |A| * |A'| * dZ (q * α) := by ring

end Littlewood.Quadratic
