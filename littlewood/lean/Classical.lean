/-
# Theorem C (classical coupled-scale bound), the Littlewood slice, and characteristic 2

* `dZ x = ‖x‖` (distance to the nearest integer); `Edelta δ = {(α,β) : ∀ q ≥ 1, δ ≤ q‖qα‖‖qβ‖}`.
* `mul_mem`: `x ∈ E_c ⇒ nx ∈ E_{c/n}`.
* `spacing_card`: points `nx` (`n ∈ s ⊆ [1,N]`) pairwise within torus distance `r` number at most
  `1 + (N-1) r²/c`.
* `level_sets_fill`: if `x ∈ E_c` and `0 < δ ≤ c`, then `E_δ` meets `⌊c/δ⌋` distinct grid cells of
  side `√δ` (one point of `{nx}` per cell).
* `littlewood_of_sparse`: if for every `c > 0` some `δ ∈ (0,c]` has fewer than `⌊c/δ⌋` cells meeting
  `E_δ`, then every `E_c` (`c > 0`) is empty, i.e. Littlewood's conjecture holds.
* `slice_iff`: `PH = {g : g₂₃ = g₃₂ = 0, g₂₂ g₃₃ ≠ 0}`.
* `no_setup_char_two`: the Lai–Sprang hypotheses cannot hold over a finite field of characteristic 2.
-/
import LaiSprang
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation

open Finset

namespace Littlewood.Classical

/-- Distance to the nearest integer. -/
noncomputable def dZ (x : ℝ) : ℝ := |x - round x|

lemma dZ_nonneg (x : ℝ) : 0 ≤ dZ x := abs_nonneg _

lemma dZ_le (x : ℝ) (z : ℤ) : dZ x ≤ |x - z| := round_le x z

/-- The level set `E_δ` of the Littlewood exceptional set (in `ℝ²`, 1-periodic in each variable). -/
def Edelta (δ : ℝ) : Set (ℝ × ℝ) :=
  {x | ∀ q : ℕ, 1 ≤ q → δ ≤ q * dZ (q * x.1) * dZ (q * x.2)}

lemma Edelta_mono {δ δ' : ℝ} (h : δ ≤ δ') : Edelta δ' ⊆ Edelta δ :=
  fun _ hx q hq => h.trans (hx q hq)

/-- `x ∈ E_c ⇒ n x ∈ E_{c/n}`. -/
theorem mul_mem {c : ℝ} {x : ℝ × ℝ} (hx : x ∈ Edelta c) (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) * x.1, (n : ℝ) * x.2) ∈ Edelta (c / n) := by
  intro q hq
  have h := hx (q * n) (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have e1 : ((q * n : ℕ) : ℝ) * x.1 = (q : ℝ) * ((n : ℝ) * x.1) := by push_cast; ring
  have e2 : ((q * n : ℕ) : ℝ) * x.2 = (q : ℝ) * ((n : ℝ) * x.2) := by push_cast; ring
  rw [e1, e2] at h
  simp only
  rw [div_le_iff₀ (by exact_mod_cast (show 0 < n by omega))]
  calc c ≤ ((q * n : ℕ) : ℝ) * dZ (q * (n * x.1)) * dZ (q * (n * x.2)) := h
    _ = q * dZ (q * (n * x.1)) * dZ (q * (n * x.2)) * n := by push_cast; ring

/-- A difference `k ≥ 1` with both `‖kα‖, ‖kβ‖ ≤ r` forces `c ≤ k r²`. -/
theorem gap {c : ℝ} {x : ℝ × ℝ} (hx : x ∈ Edelta c) (k : ℕ) (hk : 1 ≤ k) {r : ℝ}
    (h1 : dZ (k * x.1) ≤ r) (h2 : dZ (k * x.2) ≤ r) : c ≤ k * r ^ 2 := by
  have := hx k hk
  have hr : 0 ≤ r := (dZ_nonneg _).trans h1
  calc c ≤ k * dZ (k * x.1) * dZ (k * x.2) := this
    _ ≤ k * r * r := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (dZ_nonneg _)
        positivity
    _ = k * r ^ 2 := by ring

/-- Points of `ℕ` with pairwise gaps `≥ g` in `[lo, hi]`: `(#s - 1) g ≤ hi - lo`. -/
lemma spacing_aux (g : ℝ) (hg : 0 ≤ g) (s : Finset ℕ) :
    (∀ a ∈ s, ∀ b ∈ s, a < b → g ≤ (b : ℝ) - a) → ∀ lo hi : ℝ, (∀ a ∈ s, lo ≤ a ∧ (a : ℝ) ≤ hi) →
      s.Nonempty → ((s.card : ℝ) - 1) * g ≤ hi - lo := by
  induction s using Finset.induction_on_max with
  | empty => intro _ _ _ _ h; exact absurd h (by simp)
  | insert a t hlt ih =>
    intro hsp lo hi hb _
    have ha : a ∉ t := fun h => lt_irrefl a (hlt a h)
    rw [card_insert_of_notMem ha]
    rcases t.eq_empty_or_nonempty with rfl | htne
    · have := hb a (mem_insert_self a ∅)
      norm_num
      linarith [this.1, this.2]
    · have hsp' : ∀ x ∈ t, ∀ y ∈ t, x < y → g ≤ (y : ℝ) - x :=
        fun x hx y hy hxy => hsp x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy
      have hb' : ∀ x ∈ t, lo ≤ x ∧ (x : ℝ) ≤ a - g := by
        intro x hx
        refine ⟨(hb x (mem_insert_of_mem hx)).1, ?_⟩
        have := hsp x (mem_insert_of_mem hx) a (mem_insert_self a t) (hlt x hx)
        linarith
      have := ih hsp' lo (a - g) hb' htne
      have := (hb a (mem_insert_self a t)).2
      push_cast
      linarith

/-- **Theorem 4(3).**  If the points `nx`, `n ∈ s ⊆ [1, N]`, are pairwise within torus distance
`r > 0`, then `(#s - 1) · c / r² ≤ N - 1`, i.e. `#s ≤ 1 + (N-1) r²/c`. -/
theorem spacing_card {c : ℝ} (hc : 0 < c) {x : ℝ × ℝ} (hx : x ∈ Edelta c) {N : ℕ} {r : ℝ}
    (hr : 0 < r) (s : Finset ℕ) (hs : s ⊆ Icc 1 N) (hne : s.Nonempty)
    (hclose : ∀ a ∈ s, ∀ b ∈ s, a < b →
      dZ (((b - a : ℕ) : ℝ) * x.1) ≤ r ∧ dZ (((b - a : ℕ) : ℝ) * x.2) ≤ r) :
    ((s.card : ℝ) - 1) * (c / r ^ 2) ≤ N - 1 := by
  apply spacing_aux (c / r ^ 2) (by positivity) s _ 1 N _ hne
  · intro a ha b hb hab
    obtain ⟨h1, h2⟩ := hclose a ha b hb hab
    have := gap hx (b - a) (by omega) h1 h2
    rw [div_le_iff₀ (by positivity)]
    have e : ((b - a : ℕ) : ℝ) = (b : ℝ) - a := by push_cast [hab.le]; ring
    rw [e] at this
    linarith
  · intro a ha
    have := mem_Icc.mp (hs ha)
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

/-- Grid cell of side `s` containing (the torus image of) `y`. -/
noncomputable def cell (s : ℝ) (y : ℝ × ℝ) : ℤ × ℤ :=
  (⌊Int.fract y.1 / s⌋, ⌊Int.fract y.2 / s⌋)

lemma close_of_floor_eq {s : ℝ} (hs : 0 < s) {u v : ℝ}
    (h : ⌊Int.fract u / s⌋ = ⌊Int.fract v / s⌋) : dZ (u - v) < s := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at h1
  calc dZ (u - v) ≤ |u - v - ((⌊u⌋ - ⌊v⌋ : ℤ) : ℝ)| := dZ_le _ _
    _ = |Int.fract u - Int.fract v| := by
        rw [Int.fract, Int.fract]; push_cast; ring_nf
    _ < s := h1

/-- **Corollary 4.**  If `x ∈ E_c` and `0 < δ ≤ c`, then `E_δ` meets at least `⌊c/δ⌋` distinct
grid cells of side `√δ`. -/
theorem level_sets_fill {c δ : ℝ} (hδ : 0 < δ) (hδc : δ ≤ c) {x : ℝ × ℝ} (hx : x ∈ Edelta c) :
    ∃ cells : Finset (ℤ × ℤ), cells.card = ⌊c / δ⌋₊ ∧
      ∀ C ∈ cells, ∃ y ∈ Edelta δ, cell (Real.sqrt δ) y = C := by
  have hc : 0 < c := hδ.trans_le hδc
  set N := ⌊c / δ⌋₊ with hN
  have hNle : (N : ℝ) * δ ≤ c := by
    have := Nat.floor_le (div_nonneg hc.le hδ.le)
    rw [← hN] at this
    calc (N : ℝ) * δ ≤ c / δ * δ := by gcongr
      _ = c := by field_simp
  have hs : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  let f : ℕ → ℤ × ℤ := fun n => cell (Real.sqrt δ) ((n : ℝ) * x.1, (n : ℝ) * x.2)
  refine ⟨(Icc 1 N).image f, ?_, ?_⟩
  · rw [card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro m hm n hn hmn
    simp only [coe_Icc, Set.mem_Icc] at hm hn
    by_contra hne
    -- WLOG m < n
    have key : ∀ m n : ℕ, 1 ≤ m → m < n → n ≤ N → f m = f n → False := by
      intro m n hm1 hmn' hnN hf
      simp only [f, cell, Prod.mk.injEq] at hf
      have d1 := close_of_floor_eq hs hf.1.symm
      have d2 := close_of_floor_eq hs hf.2.symm
      have e1 : (n : ℝ) * x.1 - m * x.1 = ((n - m : ℕ) : ℝ) * x.1 := by
        push_cast [hmn'.le]; ring
      have e2 : (n : ℝ) * x.2 - m * x.2 = ((n - m : ℕ) : ℝ) * x.2 := by
        push_cast [hmn'.le]; ring
      rw [e1] at d1
      rw [e2] at d2
      have hq := hx (n - m) (by omega)
      have hprod : dZ (((n - m : ℕ) : ℝ) * x.1) * dZ (((n - m : ℕ) : ℝ) * x.2) < δ := by
        calc _ < Real.sqrt δ * Real.sqrt δ :=
              mul_lt_mul'' d1 d2 (dZ_nonneg _) (dZ_nonneg _)
          _ = δ := Real.mul_self_sqrt hδ.le
      have hk : ((n - m : ℕ) : ℝ) ≤ (N : ℝ) - 1 := by
        have h' : n - m + 1 ≤ N := by omega
        have : ((n - m + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast h'
        push_cast at this
        linarith
      have hkpos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - m by omega)
      have : c < c := by
        calc c ≤ ((n - m : ℕ) : ℝ) * dZ (((n - m : ℕ) : ℝ) * x.1) *
              dZ (((n - m : ℕ) : ℝ) * x.2) := hq
          _ = ((n - m : ℕ) : ℝ) * (dZ (((n - m : ℕ) : ℝ) * x.1) *
              dZ (((n - m : ℕ) : ℝ) * x.2)) := by ring
          _ < ((n - m : ℕ) : ℝ) * δ := mul_lt_mul_of_pos_left hprod hkpos
          _ ≤ ((N : ℝ) - 1) * δ := mul_le_mul_of_nonneg_right hk hδ.le
          _ < c := by linarith
      exact lt_irrefl c this
    rcases lt_or_gt_of_ne hne with h | h
    · exact key m n hm.1 h hn.2 hmn
    · exact key n m hn.1 h hm.2 hmn.symm
  · intro C hC
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hC
    obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
    refine ⟨_, Edelta_mono ?_ (mul_mem hx n hn1), rfl⟩
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [le_div_iff₀ hnpos]
    calc δ * n ≤ δ * N := by gcongr
      _ = N * δ := by ring
      _ ≤ c := hNle

/-- **Corollary 5 (finite-scale form of Littlewood's conjecture).**  If for every `c > 0` there is
`δ ∈ (0, c]` such that fewer than `⌊c/δ⌋` grid cells of side `√δ` meet `E_δ`, then every `E_c`
with `c > 0` is empty, i.e. Littlewood's conjecture holds. -/
theorem littlewood_of_sparse
    (h : ∀ c > 0, ∃ δ, 0 < δ ∧ δ ≤ c ∧ ∀ cells : Finset (ℤ × ℤ),
      (∀ C ∈ cells, ∃ y ∈ Edelta δ, cell (Real.sqrt δ) y = C) → cells.card < ⌊c / δ⌋₊) :
    ∀ c > 0, Edelta c = ∅ := by
  intro c hc
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨δ, hδ, hδc, hsparse⟩ := h c hc
  obtain ⟨cells, hcard, hcells⟩ := level_sets_fill hδ hδc hx
  have := hsparse cells hcells
  omega

/-! ### Rational inverse branches (strengthening of Theorem C) -/

/-- `x ∈ E_c ⇒ ((α+a)/d₂, (β+b)/d₃) ∈ E_{c/(d₂d₃)}`. -/
theorem branch_mem {c : ℝ} {x : ℝ × ℝ} (hx : x ∈ Edelta c) (d₂ d₃ : ℕ) (hd₂ : 1 ≤ d₂)
    (hd₃ : 1 ≤ d₃) (a b : ℤ) :
    ((x.1 + a) / d₂, (x.2 + b) / d₃) ∈ Edelta (c / (d₂ * d₃)) := by
  intro q hq
  have hd₂' : (0 : ℝ) < d₂ := by exact_mod_cast (show 0 < d₂ by omega)
  have hd₃' : (0 : ℝ) < d₃ := by exact_mod_cast (show 0 < d₃ by omega)
  set y₁ := (q : ℝ) * ((x.1 + a) / d₂)
  set y₂ := (q : ℝ) * ((x.2 + b) / d₃)
  have k1 : dZ (q * x.1) ≤ d₂ * dZ y₁ := by
    have := dZ_le (q * x.1) (d₂ * round y₁ - q * a)
    calc dZ (q * x.1) ≤ |q * x.1 - ((d₂ * round y₁ - q * a : ℤ) : ℝ)| := this
      _ = d₂ * dZ y₁ := by
        rw [dZ, ← abs_of_pos hd₂', ← abs_mul]
        congr 1
        simp only [y₁]; push_cast; field_simp; ring
  have k2 : dZ (q * x.2) ≤ d₃ * dZ y₂ := by
    have := dZ_le (q * x.2) (d₃ * round y₂ - q * b)
    calc dZ (q * x.2) ≤ |q * x.2 - ((d₃ * round y₂ - q * b : ℤ) : ℝ)| := this
      _ = d₃ * dZ y₂ := by
        rw [dZ, ← abs_of_pos hd₃', ← abs_mul]
        congr 1
        simp only [y₂]; push_cast; field_simp; ring
  have h := hx q hq
  show c / (d₂ * d₃) ≤ q * dZ y₁ * dZ y₂
  rw [div_le_iff₀ (by positivity)]
  have hq0 : (0 : ℝ) ≤ q := by positivity
  calc c ≤ q * dZ (q * x.1) * dZ (q * x.2) := h
    _ ≤ q * (d₂ * dZ y₁) * (d₃ * dZ y₂) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left k1 hq0) k2 (dZ_nonneg _)
        exact mul_nonneg hq0 (mul_nonneg hd₂'.le (dZ_nonneg _))
    _ = q * dZ y₁ * dZ y₂ * (d₂ * d₃) := by ring

/-- `x ∈ E_c ⇒ (α, mβ) ∈ E_{c/m²}`. -/
theorem scale_mem {c : ℝ} {x : ℝ × ℝ} (hx : x ∈ Edelta c) (m : ℕ) (hm : 1 ≤ m) :
    (x.1, (m : ℝ) * x.2) ∈ Edelta (c / (m : ℝ) ^ 2) := by
  intro q hq
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h := hx (q * m) (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have k : dZ ((m : ℝ) * (q * x.1)) ≤ m * dZ (q * x.1) := by
    have := dZ_le ((m : ℝ) * (q * x.1)) (m * round ((q : ℝ) * x.1))
    calc _ ≤ |(m : ℝ) * (q * x.1) - ((m * round ((q : ℝ) * x.1) : ℤ) : ℝ)| := this
      _ = m * dZ (q * x.1) := by
        rw [dZ, show (m : ℝ) * (q * x.1) - ((m * round ((q : ℝ) * x.1) : ℤ) : ℝ) =
          m * (q * x.1 - round ((q : ℝ) * x.1)) by push_cast; ring, abs_mul, abs_of_pos hm']
  have e1 : ((q * m : ℕ) : ℝ) * x.1 = (m : ℝ) * (q * x.1) := by push_cast; ring
  have e2 : ((q * m : ℕ) : ℝ) * x.2 = (q : ℝ) * ((m : ℝ) * x.2) := by push_cast; ring
  rw [e1, e2] at h
  show c / (m : ℝ) ^ 2 ≤ q * dZ (q * x.1) * dZ (q * ((m : ℝ) * x.2))
  rw [div_le_iff₀ (by positivity)]
  have hq0 : (0 : ℝ) ≤ q := by positivity
  calc c ≤ ((q * m : ℕ) : ℝ) * dZ ((m : ℝ) * (q * x.1)) * dZ (q * ((m : ℝ) * x.2)) := h
    _ ≤ ((q * m : ℕ) : ℝ) * (m * dZ (q * x.1)) * dZ (q * ((m : ℝ) * x.2)) := by
        apply mul_le_mul_of_nonneg_right _ (dZ_nonneg _)
        exact mul_le_mul_of_nonneg_left k (by positivity)
    _ = q * dZ (q * x.1) * dZ (q * ((m : ℝ) * x.2)) * (m : ℝ) ^ 2 := by push_cast; ring

/-- **Theorem 4(b).**  If `x ∈ E_c`, `0 < δ ≤ c` (so `δ < ∞`), then every closed rectangle with
sides `a, b ∈ (0,1]` and `4δ/c ≤ ab` contains a point of `E_δ`. -/
theorem rect_meets {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) {x : ℝ × ℝ} (hx : x ∈ Edelta c)
    (u v a b : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hab : 4 * δ / c ≤ a * b) :
    ∃ y ∈ Edelta δ, u ≤ y.1 ∧ y.1 ≤ u + a ∧ v ≤ y.2 ∧ y.2 ≤ v + b := by
  set d₂ := ⌈1 / a⌉₊
  set d₃ := ⌈1 / b⌉₊
  have hd₂ : 1 ≤ d₂ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hd₃ : 1 ≤ d₃ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hd₂r : (0 : ℝ) < d₂ := by exact_mod_cast (show 0 < d₂ by omega)
  have hd₃r : (0 : ℝ) < d₃ := by exact_mod_cast (show 0 < d₃ by omega)
  have ld₂ : 1 / a ≤ d₂ := Nat.le_ceil _
  have ld₃ : 1 / b ≤ d₃ := Nat.le_ceil _
  have ud₂ : (d₂ : ℝ) ≤ 2 / a := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 1 / a by positivity)
    have h2 : 1 / a + 1 ≤ 2 / a := by
      rw [div_add_one ha.ne', div_le_div_iff_of_pos_right ha]; linarith
    linarith
  have ud₃ : (d₃ : ℝ) ≤ 2 / b := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 1 / b by positivity)
    have h2 : 1 / b + 1 ≤ 2 / b := by
      rw [div_add_one hb.ne', div_le_div_iff_of_pos_right hb]; linarith
    linarith
  -- choose integer shifts placing the branch point in the rectangle
  set A : ℤ := ⌈u * d₂ - x.1⌉
  set B : ℤ := ⌈v * d₃ - x.2⌉
  refine ⟨((x.1 + A) / d₂, (x.2 + B) / d₃), Edelta_mono ?_ (branch_mem hx d₂ d₃ hd₂ hd₃ A B), ?_⟩
  · -- δ ≤ c / (d₂ d₃)
    rw [le_div_iff₀ (by positivity)]
    have hprod : (d₂ : ℝ) * d₃ ≤ 4 / (a * b) := by
      calc (d₂ : ℝ) * d₃ ≤ (2 / a) * (2 / b) :=
            mul_le_mul ud₂ ud₃ hd₃r.le (by positivity)
        _ = 4 / (a * b) := by field_simp; ring
    have : δ * (4 / (a * b)) ≤ c := by
      rw [div_le_iff₀ hc] at hab
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    calc δ * (d₂ * d₃) ≤ δ * (4 / (a * b)) := mul_le_mul_of_nonneg_left hprod hδ.le
      _ ≤ c := this
  · have hA1 := Int.le_ceil (u * d₂ - x.1)
    have hA2 := Int.ceil_lt_add_one (u * d₂ - x.1)
    have hB1 := Int.le_ceil (v * d₃ - x.2)
    have hB2 := Int.ceil_lt_add_one (v * d₃ - x.2)
    have ia : 1 / (d₂ : ℝ) ≤ a := by
      rw [div_le_iff₀ hd₂r]; rw [div_le_iff₀ ha] at ld₂; linarith
    have ib : 1 / (d₃ : ℝ) ≤ b := by
      rw [div_le_iff₀ hd₃r]; rw [div_le_iff₀ hb] at ld₃; linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hd₂r]; linarith
    · rw [div_le_iff₀ hd₂r]
      have : u * d₂ + 1 ≤ (u + a) * d₂ := by
        have := mul_le_mul_of_nonneg_right ia hd₂r.le
        rw [div_mul_cancel₀ _ hd₂r.ne'] at this; nlinarith
      linarith
    · rw [le_div_iff₀ hd₃r]; linarith
    · rw [div_le_iff₀ hd₃r]
      have : v * d₃ + 1 ≤ (v + b) * d₃ := by
        have := mul_le_mul_of_nonneg_right ib hd₃r.le
        rw [div_mul_cancel₀ _ hd₃r.ne'] at this; nlinarith
      linarith

/-- The open rectangle `(-a/2,a/2) × (-b/2,b/2)` misses `E_δ` when `ab ≤ 4δ`. -/
theorem rect_misses {δ a b : ℝ} (hab : a * b ≤ 4 * δ) (y : ℝ × ℝ)
    (h1 : |y.1| < a / 2) (h2 : |y.2| < b / 2) : y ∉ Edelta δ := by
  intro hy
  have := hy 1 le_rfl
  simp only [Nat.cast_one, one_mul] at this
  have e1 : dZ y.1 ≤ |y.1| := by simpa using dZ_le y.1 0
  have e2 : dZ y.2 ≤ |y.2| := by simpa using dZ_le y.2 0
  have : δ < δ := by
    calc δ ≤ dZ y.1 * dZ y.2 := this
      _ ≤ |y.1| * |y.2| := mul_le_mul e1 e2 (dZ_nonneg _) (abs_nonneg _)
      _ < (a / 2) * (b / 2) :=
          mul_lt_mul'' h1 h2 (abs_nonneg _) (abs_nonneg _)
      _ ≤ δ := by nlinarith
  exact lt_irrefl _ this

/-- **Theorem 4(d).**  Littlewood's conjecture fails iff there are `K, δ₀ > 0` such that for every
`δ ∈ (0, δ₀)` the set `E_δ` meets every closed rectangle with sides in `(0,1]` and area `≥ Kδ`. -/
theorem littlewood_fails_iff :
    (∃ c > 0, (Edelta c).Nonempty) ↔
      ∃ K > 0, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ u v a b : ℝ, 0 < a → a ≤ 1 → 0 < b → b ≤ 1 →
        K * δ ≤ a * b → ∃ y ∈ Edelta δ, u ≤ y.1 ∧ y.1 ≤ u + a ∧ v ≤ y.2 ∧ y.2 ≤ v + b := by
  constructor
  · rintro ⟨c, hc, x, hx⟩
    refine ⟨4 / c, by positivity, c, hc, fun δ hδ _ u v a b ha ha1 hb hb1 hab => ?_⟩
    exact rect_meets hc hδ hx u v a b ha ha1 hb hb1 (by rw [div_mul_eq_mul_div] at hab; linarith)
  · rintro ⟨K, hK, δ₀, hδ₀, h⟩
    obtain ⟨y, hy, -⟩ := h (min (δ₀ / 2) (1 / K)) (by positivity)
      (lt_of_le_of_lt (min_le_left _ _) (by linarith)) 0 0 1 1 one_pos le_rfl one_pos le_rfl
      (by
        have : K * min (δ₀ / 2) (1 / K) ≤ K * (1 / K) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
        rw [mul_one_div_cancel hK.ne'] at this; linarith)
    exact ⟨_, by positivity, y, hy⟩

/-! ### The Littlewood slice `PH` -/

/-- **Lemma 3.**  `g = p·h` with `p` upper triangular, `p₂₃ = 0`, `p₂₂ p₃₃ ≠ 0`, and
`h = h(x,y)` lower unipotent in the first column, iff `g₂₃ = g₃₂ = 0` and `g₂₂ g₃₃ ≠ 0`. -/
theorem slice_iff {K : Type*} [Field K] (g : Matrix (Fin 3) (Fin 3) K) :
    (∃ a b c d e x y : K, d ≠ 0 ∧ e ≠ 0 ∧
      g = !![a, b, c; 0, d, 0; 0, 0, e] * !![1, 0, 0; x, 1, 0; y, 0, 1]) ↔
    (g 1 2 = 0 ∧ g 2 1 = 0 ∧ g 1 1 ≠ 0 ∧ g 2 2 ≠ 0) := by
  constructor
  · rintro ⟨a, b, c, d, e, x, y, hd, he, rfl⟩
    simp [Matrix.mul_apply, Fin.sum_univ_three, hd, he]
  · rintro ⟨h12, h21, h11, h22⟩
    refine ⟨g 0 0 - g 0 1 * (g 1 0 / g 1 1) - g 0 2 * (g 2 0 / g 2 2), g 0 1, g 0 2, g 1 1, g 2 2,
      g 1 0 / g 1 1, g 2 0 / g 2 2, h11, h22, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, h12, h21] <;> field_simp <;> ring

end Littlewood.Classical

/-! ### Characteristic 2 -/

namespace LaiSprang

/-- Over a finite field of characteristic 2 every element is a square, so no `Setup` (the
hypotheses of Lai–Sprang Prop. 2.3: nonempty `S` of non-squares) exists — independently of the
hypothesis `2 ≠ 0`. -/
theorem no_setup_char_two {F : Type*} [Field F] [Fintype F] [CharP F 2] (U : Setup F) : False := by
  obtain ⟨ζ, hζ⟩ : U.S.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hS
    have h := U.hprod
    rw [hS, Finset.prod_empty] at h
    have := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_X_pow_add_C, Polynomial.natDegree_one] at this
    exact absurd this (Nat.pos_iff_ne_zero.mp U.hpos)
  obtain ⟨x, hx⟩ := FiniteField.isSquare_of_char_two (ringChar.eq F 2) ζ
  exact U.hnsq ζ hζ x (by rw [hx, sq])

end LaiSprang
