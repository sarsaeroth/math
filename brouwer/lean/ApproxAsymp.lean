import ConjB

/-!
# The asymptotic form of Theorem `thm:approxB`

`S_t - (k-1) f ≤ (k^{k/(k-1)} + o(1)) g_k(t)`.

* `approxB_explicit` (non-asymptotic): with `x = top (k-1) t` (the leading cascade coefficient,
  `C(x, k-1) ≤ t < C(x+1, k-1)`) and `λ = k^{1/(k-1)}`, if `x ≥ k` then
  `S_t - (k-1) f ≤ ((λ (x+1) + 2 - k)/(x + 1 - k))^k · g_k(t)`.
  Proof: `S_t - (k-1) f ≤ KK_k(k t)` (`approxB_g`); with `y = ⌈λ(x+1)⌉`,
  `C(y, k-1) ≥ k C(x+1, k-1) > k t`, so `KK_k(k t) < C(y, k)` (Lovász form of Kruskal–Katona);
  `g_k(t) ≥ C(x, k)`; and `C(y,k)/C(x,k) ≤ ((y-k+1)/(x-k+1))^k`.
* `approxB_asymptotic`: for every `ε > 0` there is `t₀` such that
  `S_t - (k-1) f ≤ (k^{k/(k-1)} + ε) g_k(t)` for all complexes and all `t ≥ t₀`.
-/

open Finset Matrix Filter Topology
open scoped FinsetFamily

namespace Simplicial

open Cascade

/-! ### Binomial ratio bounds -/

lemma choose_mul_factorial_real (n k : ℕ) (h : k ≤ n + 1) :
    (n.choose k : ℝ) * k.factorial = ∏ i ∈ range k, ((n : ℝ) - i) := by
  have e := Nat.descFactorial_eq_factorial_mul_choose n k
  rw [Nat.descFactorial_eq_prod_range] at e
  have hc : ((∏ i ∈ range k, (n - i) : ℕ) : ℝ) = ∏ i ∈ range k, ((n : ℝ) - i) := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun i hi => by
      rw [mem_range] at hi; rw [Nat.cast_sub (by omega)]
  rw [← hc, e]; push_cast; ring

lemma pow_eq_prod_range (a : ℝ) (k : ℕ) : a ^ k = ∏ _i ∈ range k, a := by
  rw [prod_const, card_range]

/-- `C(y,k) (x-k+1)^k ≤ C(x,k) (y-k+1)^k` for `k ≤ x + 1`, `x ≤ y`. -/
lemma choose_ratio_upper {x y k : ℕ} (hxy : x ≤ y) (hk : k ≤ x + 1) :
    (y.choose k : ℝ) * ((x : ℝ) - k + 1) ^ k ≤ (x.choose k : ℝ) * ((y : ℝ) - k + 1) ^ k := by
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have h1 := choose_mul_factorial_real y k (by omega)
  have h2 := choose_mul_factorial_real x k hk
  have hxy' : (x : ℝ) ≤ y := by exact_mod_cast hxy
  have hk' : (k : ℝ) ≤ x + 1 := by exact_mod_cast hk
  have key : (∏ i ∈ range k, ((y : ℝ) - i)) * ((x : ℝ) - k + 1) ^ k ≤
      (∏ i ∈ range k, ((x : ℝ) - i)) * ((y : ℝ) - k + 1) ^ k := by
    rw [pow_eq_prod_range ((x : ℝ) - k + 1), pow_eq_prod_range ((y : ℝ) - k + 1),
      ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i hi => ?_) (fun i hi => ?_)
    · rw [mem_range] at hi
      have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
      apply mul_nonneg <;> linarith
    · rw [mem_range] at hi
      have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
      nlinarith
  rw [← h1, ← h2] at key
  have : (y.choose k * ((x : ℝ) - k + 1) ^ k) * k.factorial ≤
      (x.choose k * ((y : ℝ) - k + 1) ^ k) * k.factorial := by linarith
  exact le_of_mul_le_mul_right this hf

/-- `y^m C(a,m) ≤ a^m C(y,m)` for `a ≤ y`, `m ≤ a + 1`. -/
lemma choose_ratio_lower {a y m : ℕ} (hay : a ≤ y) (hm : m ≤ a + 1) :
    (y : ℝ) ^ m * (a.choose m : ℝ) ≤ (a : ℝ) ^ m * (y.choose m : ℝ) := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have h1 := choose_mul_factorial_real y m (by omega)
  have h2 := choose_mul_factorial_real a m hm
  have hay' : (a : ℝ) ≤ y := by exact_mod_cast hay
  have hm' : (m : ℝ) ≤ a + 1 := by exact_mod_cast hm
  have key : (y : ℝ) ^ m * (∏ i ∈ range m, ((a : ℝ) - i)) ≤
      (a : ℝ) ^ m * ∏ i ∈ range m, ((y : ℝ) - i) := by
    rw [pow_eq_prod_range (y : ℝ), pow_eq_prod_range (a : ℝ), ← prod_mul_distrib,
      ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i hi => ?_) (fun i hi => ?_)
    · rw [mem_range] at hi
      have : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
      apply mul_nonneg <;> linarith
    · have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      nlinarith
  rw [← h1, ← h2] at key
  have : ((y : ℝ) ^ m * a.choose m) * m.factorial ≤ ((a : ℝ) ^ m * y.choose m) * m.factorial := by
    linarith
  exact le_of_mul_le_mul_right this hf

/-- **Lovász form for `KK`**: if `s < C(y, i)` and `i + 1 ≤ y`, then `KK_{i+1}(s) < C(y, i+1)`. -/
lemma kkv_lt_choose {i s y : ℕ} (hi : 1 ≤ i) (hiy : i + 1 ≤ y) (hs : s < y.choose i) :
    kkv i s < y.choose (i + 1) := by
  by_contra h
  push_neg at h
  set N := s + i + 1 + y with hN
  have hb : s < N.choose i :=
    (lt_choose_add hi s).trans_le (Nat.choose_le_choose _ (by omega))
  obtain ⟨D, hDc, -, hDcard, hDsh⟩ := exists_family i s N N le_rfl hb
  rw [csum_eq i s hi] at hDsh
  have hsized : (D : Set (Finset (Fin N))).Sized (i + 1) := fun S hS => hDc S (mem_coe.1 hS)
  have := Finset.kruskal_katona_lovasz_form (i := 1) (by omega) hiy (by omega) hsized
    (by rw [hDcard]; exact h)
  rw [Function.iterate_one, show i + 1 - 1 = i by omega] at this
  omega

lemma choose_top_le_kkv (j t : ℕ) : (top (j + 1) t).choose (j + 2) ≤ kkv (j + 1) t := by
  rw [kkv_succ]; omega

/-- `λ_k = k^{1/(k-1)}`. -/
noncomputable def lam (k : ℕ) : ℝ := (k : ℝ) ^ ((1 : ℝ) / ((k : ℝ) - 1))

lemma lam_pow {k : ℕ} (hk : 2 ≤ k) : lam k ^ (k - 1) = k := by
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hne : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [lam, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), hk1, one_div,
    inv_mul_cancel₀ hne, Real.rpow_one]

lemma lam_pow_k {k : ℕ} (hk : 2 ≤ k) : lam k ^ k = (k : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) := by
  rw [lam, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  ring

lemma one_le_lam {k : ℕ} (hk : 2 ≤ k) : 1 ≤ lam k := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact Real.one_le_rpow (by linarith) (div_nonneg zero_le_one (by linarith))

/-! ### The explicit bound -/

variable {V : Type} [Fintype V] [LinearOrder V] {𝓕 : Finset (Finset V)} {k : ℕ}

/-- **Theorem `thm:approxB`, explicit form.** With `x = top (k-1) t` and `λ = k^{1/(k-1)}`,
if `x ≥ k` then `S_t - (k-1) f ≤ ((λ(x+1) + 2 - k)/(x + 1 - k))^k · g_k(t)`. -/
theorem approxB_explicit (h𝓕 : ∀ F ∈ 𝓕, #F = k) (hk : 2 ≤ k) (t : ℕ)
    (ht : t ≤ Fintype.card (Finset V)) (hx : k ≤ top (k - 1) t) :
    St 𝓕 t ht - ((k : ℝ) - 1) * #𝓕 ≤
      ((lam k * ((top (k - 1) t : ℝ) + 1) + 2 - k) / ((top (k - 1) t : ℝ) + 1 - k)) ^ k *
        Cascade.g k t := by
  set x := top (k - 1) t with hxdef
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hj : j + 2 - 1 = j + 1 := by omega
  rw [hj] at hxdef
  set l := lam (j + 2) with hl
  have hl1 : 1 ≤ l := one_le_lam hk
  have hlp : l ^ (j + 1) = ((j + 2 : ℕ) : ℝ) := by rw [← hj]; exact lam_pow hk
  -- `y = ⌈λ(x+1)⌉`
  have hx0 : (0 : ℝ) ≤ (x : ℝ) + 1 := by positivity
  set y := ⌈l * ((x : ℝ) + 1)⌉₊ with hy
  have hy1 : l * ((x : ℝ) + 1) ≤ y := Nat.le_ceil _
  have hy2 : (y : ℝ) < l * ((x : ℝ) + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hxy1 : x + 1 ≤ y := by
    have : ((x + 1 : ℕ) : ℝ) ≤ y := by push_cast; nlinarith
    exact_mod_cast this
  -- (A) `C(y, j+1) ≥ k C(x+1, j+1)`
  have hA : ((j + 2) * (x + 1).choose (j + 1) : ℕ) ≤ y.choose (j + 1) := by
    have hlow := choose_ratio_lower (a := x + 1) (y := y) (m := j + 1) hxy1 (by omega)
    have hpos : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) ^ (j + 1) := by positivity
    have hym : ((j + 2 : ℕ) : ℝ) * ((x + 1 : ℕ) : ℝ) ^ (j + 1) ≤ (y : ℝ) ^ (j + 1) := by
      rw [← hlp, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
    have hc0 : (0 : ℝ) ≤ ((x + 1).choose (j + 1) : ℝ) := Nat.cast_nonneg _
    have : ((x + 1 : ℕ) : ℝ) ^ (j + 1) * (((j + 2 : ℕ) : ℝ) * (x + 1).choose (j + 1)) ≤
        ((x + 1 : ℕ) : ℝ) ^ (j + 1) * (y.choose (j + 1) : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_right hym hc0]
    have := le_of_mul_le_mul_left this hpos
    exact_mod_cast this
  -- (B) `k t < C(y, j+1)`, hence `KK(k t) < C(y, k)`
  have htop := lt_choose_top_succ (i := j + 1) (by omega) t
  rw [← hxdef] at htop
  have hkt : (j + 2) * t < y.choose (j + 1) :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left htop (by omega)) hA
  have hKK := kkv_lt_choose (i := j + 1) (by omega) (by omega) hkt
  -- (C) the excess is at most `KK(k t)`
  have hC := approxB_g h𝓕 hk t ht
  rw [g_eq_add hk, Nat.add_sub_cancel_left, hj] at hC
  -- (D) `g(t) ≥ C(x, k)`
  have hD : (x.choose (j + 2) : ℝ) ≤ Cascade.g (j + 2) t := by
    rw [g_eq_add hk, hj]
    have := choose_top_le_kkv j t
    rw [← hxdef] at this
    push_cast
    have : (x.choose (j + 2) : ℝ) ≤ (kkv (j + 1) t : ℝ) := by exact_mod_cast this
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    linarith
  -- (E) the binomial ratio
  have hxy : x ≤ y := by omega
  have hE := choose_ratio_upper (k := j + 2) hxy (by omega)
  have hq : (1 : ℝ) ≤ (x : ℝ) - ((j + 2 : ℕ) : ℝ) + 1 := by
    have : ((j + 2 : ℕ) : ℝ) ≤ x := by exact_mod_cast hx
    linarith
  have hyq : (0 : ℝ) ≤ (y : ℝ) - ((j + 2 : ℕ) : ℝ) + 1 := by
    have : ((j + 2 : ℕ) : ℝ) + 1 ≤ y := by exact_mod_cast (show j + 2 + 1 ≤ y by omega)
    linarith
  have hF : ((y : ℝ) - ((j + 2 : ℕ) : ℝ) + 1) ^ (j + 2) ≤
      (l * ((x : ℝ) + 1) + 2 - ((j + 2 : ℕ) : ℝ)) ^ (j + 2) :=
    pow_le_pow_left₀ hyq (by linarith) _
  set q := (x : ℝ) - ((j + 2 : ℕ) : ℝ) + 1 with hqdef
  have hqpos : 0 < q ^ (j + 2) := by positivity
  set ρ := ((l * ((x : ℝ) + 1) + 2 - ((j + 2 : ℕ) : ℝ)) / ((x : ℝ) + 1 - ((j + 2 : ℕ) : ℝ))) ^
    (j + 2) with hρ
  have hρ' : ρ = (l * ((x : ℝ) + 1) + 2 - ((j + 2 : ℕ) : ℝ)) ^ (j + 2) / q ^ (j + 2) := by
    rw [hρ, div_pow, hqdef]; congr 2; ring
  have hρ0 : 0 ≤ ρ := by
    rw [hρ']; exact div_nonneg (pow_nonneg (by linarith) _) hqpos.le
  -- combine
  have hyk : (y.choose (j + 2) : ℝ) ≤ (x.choose (j + 2) : ℝ) * ρ := by
    rw [hρ', mul_div_assoc', le_div_iff₀ hqpos]
    calc (y.choose (j + 2) : ℝ) * q ^ (j + 2) ≤ (x.choose (j + 2) : ℝ) *
          ((y : ℝ) - ((j + 2 : ℕ) : ℝ) + 1) ^ (j + 2) := hE
      _ ≤ (x.choose (j + 2) : ℝ) * (l * ((x : ℝ) + 1) + 2 - ((j + 2 : ℕ) : ℝ)) ^ (j + 2) :=
          mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg _)
  have hKK' : ((kkv (j + 1) ((j + 2) * t) : ℕ) : ℝ) ≤ (y.choose (j + 2) : ℝ) := by
    exact_mod_cast hKK.le
  calc St 𝓕 t ht - (((j + 2 : ℕ) : ℝ) - 1) * #𝓕 ≤ ((kkv (j + 1) ((j + 2) * t) : ℕ) : ℝ) := hC
    _ ≤ (x.choose (j + 2) : ℝ) * ρ := hKK'.trans hyk
    _ ≤ Cascade.g (j + 2) t * ρ := mul_le_mul_of_nonneg_right hD hρ0
    _ = ρ * Cascade.g (j + 2) t := mul_comm _ _

/-! ### The asymptotic statement -/

lemma le_top_of_choose_le {i a t : ℕ} (hi : 1 ≤ i) (h : a.choose i ≤ t) : a ≤ top i t := by
  by_contra hlt
  push_neg at hlt
  have := Nat.choose_le_choose i (show top i t + 1 ≤ a by omega)
  have := lt_choose_top_succ hi t
  omega

lemma tendsto_ratio {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun x : ℕ => ((lam k * ((x : ℝ) + 1) + 2 - k) / ((x : ℝ) + 1 - k)) ^ k) atTop
      (𝓝 (lam k ^ k)) := by
  set c := lam k * k + 2 - k
  have h1 : Tendsto (fun x : ℕ => (x : ℝ) + (1 - k)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun x : ℕ => c / ((x : ℝ) + (1 - k))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  have h3 : Tendsto (fun x : ℕ => (lam k + c / ((x : ℝ) + (1 - k))) ^ k) atTop
      (𝓝 ((lam k + 0) ^ k)) := (tendsto_const_nhds.add h2).pow k
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop k] with x hx
  have hx' : (k : ℝ) ≤ x := by exact_mod_cast hx
  have hne : (x : ℝ) + (1 - k) ≠ 0 := by linarith
  congr 1
  rw [eq_div_iff (by linarith : (x : ℝ) + 1 - k ≠ 0)]
  field_simp
  ring

/-- **Theorem `thm:approxB`, asymptotic form**: for every `ε > 0` there is `t₀` such that every
pure complex of `k`-sets satisfies `S_t - (k-1) f ≤ (k^{k/(k-1)} + ε) g_k(t)` for all `t ≥ t₀`
(`t ≤ 2^N`). -/
theorem approxB_asymptotic (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ t₀ : ℕ, ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
      (∀ F ∈ 𝓕, #F = k) → ∀ (t : ℕ) (ht : t ≤ Fintype.card (Finset V)), t₀ ≤ t →
        St 𝓕 t ht - ((k : ℝ) - 1) * #𝓕 ≤
          ((k : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) + ε) * Cascade.g k t := by
  have hlim := tendsto_ratio hk
  have hev := (tendsto_order.1 hlim).2 (lam k ^ k + ε) (by linarith)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 hev
  set X₁ := max X₀ k
  refine ⟨X₁.choose (k - 1), fun V _ _ 𝓕 h𝓕 t ht ht₀ => ?_⟩
  have hxX : X₁ ≤ top (k - 1) t := le_top_of_choose_le (by omega) ht₀
  have h1 := approxB_explicit h𝓕 hk t ht (le_trans (le_max_right _ _) hxX)
  have h2 := (hX₀ _ (le_trans (le_max_left _ _) hxX)).le
  rw [← lam_pow_k hk]
  have hg : (0 : ℝ) ≤ Cascade.g k t := Nat.cast_nonneg _
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hg)

end Simplicial
