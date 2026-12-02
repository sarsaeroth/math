import Mathlib.Tactic.LinearCombination
import GompertzIdentity

/-!
# A "not both rational" criterion from linear forms

If `L n = a n + b n · ξ + c n · η` are nonzero linear forms with integer coefficients that tend
to `0` fast enough compared to the coefficients of the *neighbouring* form, then there is no
relation `q · η = p + r · ξ` with `p q r ∈ ℤ`, `q ≠ 0`.

Proof (classical elimination; no Nesterenko criterion, no irrationality measure of `ξ` needed):
if `q η = p + r ξ`, then `q · L n = X n + Y n · ξ` with integers `X n, Y n`, and the integer
`D n = X n Y (n+1) - X (n+1) Y n = Y (n+1) · q L n - Y n · q L (n+1)` tends to `0`, hence
vanishes for large `n`. Then `X n / L n` is eventually constant, so `X n → 0`; likewise `Y n → 0`;
so `X n = Y n = 0` eventually, i.e. `L n = 0`, a contradiction.

Applied with `ξ = e⁻¹`, `η = Ein(1)`, and the bridge identity `γ + δ e⁻¹ = Ein(1)`
(`GompertzIdentity.lean`), this reduces Aptekarev's theorem "`γ` or `δ` is irrational" to the
existence of suitable linear forms in `1, e⁻¹, Ein(1)`: see `aptekarevStatement_of_linearForms`.
-/

namespace EulerMascheroni

open Real Filter Topology

/-- An integer whose absolute value is `< 1` is `0`. -/
lemma int_eq_zero_of_abs_lt_one {z : ℤ} (h : |(z : ℝ)| < 1) : z = 0 := by
  have : |z| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.mp this

/-- An integer sequence tending to `0` (as reals) is eventually `0`. -/
lemma eventually_eq_zero_of_tendsto {X : ℕ → ℤ} (h : Tendsto (fun n => (X n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, X n = 0 := by
  have := (h.abs).eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
  exact this.mono fun n hn => int_eq_zero_of_abs_lt_one hn

/-- **Elimination criterion.** Let `L n = a n + b n ξ + c n η` with `a b c : ℕ → ℤ`,
`L n ≠ 0`, `L n → 0`, and `(|b (n+1)| + |c (n+1)|) |L n| → 0`,
`(|b n| + |c n|) |L (n+1)| → 0`. Then `η ∉ ℚ + ℚ ξ`, i.e. there are no integers `p q r` with
`q ≠ 0` and `q η = p + r ξ`. -/
theorem no_relation_of_linearForms {ξ η : ℝ} (a b c : ℕ → ℤ) (L : ℕ → ℝ)
    (hL : ∀ n, L n = a n + b n * ξ + c n * η) (hne : ∀ n, L n ≠ 0)
    (hlim : Tendsto L atTop (𝓝 0))
    (h1 : Tendsto (fun n => ((|(b (n + 1) : ℝ)| + |(c (n + 1) : ℝ)|) * |L n|)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => ((|(b n : ℝ)| + |(c n : ℝ)|) * |L (n + 1)|)) atTop (𝓝 0)) :
    ¬ ∃ p q r : ℤ, q ≠ 0 ∧ (q : ℝ) * η = p + r * ξ := by
  rintro ⟨p, q, r, hq, hrel⟩
  set X : ℕ → ℤ := fun n => q * a n + p * c n with hX
  set Y : ℕ → ℤ := fun n => q * b n + r * c n with hY
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have key : ∀ n, (q : ℝ) * L n = X n + Y n * ξ := by
    intro n
    simp only [hX, hY, Int.cast_add, Int.cast_mul, hL n]
    linear_combination (c n : ℝ) * hrel
  -- `|Y n| ≤ M (|b n| + |c n|)`
  set M : ℝ := |(q : ℝ)| + |(r : ℝ)| with hM
  have hYle : ∀ n, |(Y n : ℝ)| ≤ M * (|(b n : ℝ)| + |(c n : ℝ)|) := by
    intro n
    simp only [hY, Int.cast_add, Int.cast_mul]
    calc |(q : ℝ) * b n + r * c n| ≤ |(q : ℝ) * b n| + |(r : ℝ) * c n| := abs_add_le _ _
      _ = |(q : ℝ)| * |(b n : ℝ)| + |(r : ℝ)| * |(c n : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ M * (|(b n : ℝ)| + |(c n : ℝ)|) := by
          rw [hM]; nlinarith [abs_nonneg (q : ℝ), abs_nonneg (r : ℝ), abs_nonneg (b n : ℝ),
            abs_nonneg (c n : ℝ)]
  -- the integer determinants `D n` tend to `0`
  set D : ℕ → ℤ := fun n => X n * Y (n + 1) - X (n + 1) * Y n with hD
  have hDeq : ∀ n, (D n : ℝ) = Y (n + 1) * ((q : ℝ) * L n) - Y n * ((q : ℝ) * L (n + 1)) := by
    intro n
    rw [key n, key (n + 1)]
    simp only [hD, Int.cast_sub, Int.cast_mul]
    ring
  have hDlim : Tendsto (fun n => (D n : ℝ)) atTop (𝓝 0) := by
    have hbound : ∀ n, |(D n : ℝ)| ≤ |(q : ℝ)| * M *
        ((|(b (n + 1) : ℝ)| + |(c (n + 1) : ℝ)|) * |L n| +
          (|(b n : ℝ)| + |(c n : ℝ)|) * |L (n + 1)|) := by
      intro n
      rw [hDeq n]
      calc |(Y (n + 1) : ℝ) * ((q : ℝ) * L n) - Y n * ((q : ℝ) * L (n + 1))|
          ≤ |(Y (n + 1) : ℝ)| * (|(q : ℝ)| * |L n|) + |(Y n : ℝ)| * (|(q : ℝ)| * |L (n + 1)|) := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_mul, abs_mul, abs_mul]
        _ ≤ (M * (|(b (n + 1) : ℝ)| + |(c (n + 1) : ℝ)|)) * (|(q : ℝ)| * |L n|) +
              (M * (|(b n : ℝ)| + |(c n : ℝ)|)) * (|(q : ℝ)| * |L (n + 1)|) := by
            gcongr
            · exact hYle (n + 1)
            · exact hYle n
        _ = _ := by ring
    have hlim' : Tendsto (fun n => |(q : ℝ)| * M *
        ((|(b (n + 1) : ℝ)| + |(c (n + 1) : ℝ)|) * |L n| +
          (|(b n : ℝ)| + |(c n : ℝ)|) * |L (n + 1)|)) atTop (𝓝 0) := by
      simpa using (h1.add h2).const_mul (|(q : ℝ)| * M)
    exact squeeze_zero_norm hbound hlim'
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_eq_zero_of_tendsto hDlim)
  -- consequences of `D n = 0`
  have hXstep : ∀ n ≥ N, (X (n + 1) : ℝ) * L n = X n * L (n + 1) := by
    intro n hn
    have h0 : (D n : ℝ) = 0 := by rw [hN n hn]; simp
    have e1 : (q : ℝ) * ((X (n + 1) : ℝ) * L n - X n * L (n + 1)) = -ξ * D n := by
      simp only [hD, Int.cast_sub, Int.cast_mul]
      linear_combination (X (n + 1) : ℝ) * key n - (X n : ℝ) * key (n + 1)
    rw [h0, mul_zero] at e1
    have := (mul_eq_zero.mp e1).resolve_left hqR
    linarith
  have hYstep : ∀ n ≥ N, (Y (n + 1) : ℝ) * L n = Y n * L (n + 1) := by
    intro n hn
    have h0 : (D n : ℝ) = 0 := by rw [hN n hn]; simp
    have e1 : (q : ℝ) * ((Y (n + 1) : ℝ) * L n - Y n * L (n + 1)) = D n := by
      rw [hDeq n]; ring
    rw [h0] at e1
    have := (mul_eq_zero.mp e1).resolve_left hqR
    linarith
  -- hence `Z n = (Z N / L N) * L n` for `Z = X, Y`
  have hprop : ∀ Z : ℕ → ℤ, (∀ n ≥ N, (Z (n + 1) : ℝ) * L n = Z n * L (n + 1)) →
      ∀ n ≥ N, (Z n : ℝ) = (Z N / L N) * L n := by
    intro Z hZ n hn
    induction n, hn using Nat.le_induction with
    | base => field_simp [hne N]
    | succ n hn ih =>
      have h := hZ n hn
      rw [ih] at h
      have hLn := hne n
      apply mul_left_cancel₀ hLn
      linear_combination h
  have hZlim : ∀ Z : ℕ → ℤ, (∀ n ≥ N, (Z (n + 1) : ℝ) * L n = Z n * L (n + 1)) →
      ∀ᶠ n in atTop, Z n = 0 := by
    intro Z hZ
    apply eventually_eq_zero_of_tendsto
    have : Tendsto (fun n => (Z N / L N) * L n) atTop (𝓝 0) := by
      simpa using hlim.const_mul (Z N / L N)
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hprop Z hZ n hn).symm
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((hZlim X hXstep).and (hZlim Y hYstep))
  obtain ⟨hXK, hYK⟩ := hK K le_rfl
  have := key K
  rw [hXK, hYK] at this
  simp only [Int.cast_zero, zero_mul, add_zero, mul_eq_zero] at this
  rcases this with h | h
  · exact hqR h
  · exact hne K h

/-- Hypothesis package: a sequence of nonzero integer linear forms in `1, e⁻¹, Ein(1)` with the
decay needed by `no_relation_of_linearForms`. Such forms exist (Rivoal 2012, Prop. 4 at `z = -1`;
see `directions/01_lean_blueprint.md` and `WIP/RivoalForms.lean`). -/
def GoodLinearForms : Prop :=
  ∃ (a b c : ℕ → ℤ) (L : ℕ → ℝ),
    (∀ n, L n = a n + b n * exp (-1) + c n * einOne) ∧ (∀ n, L n ≠ 0) ∧
    Tendsto L atTop (𝓝 0) ∧
    Tendsto (fun n => ((|(b (n + 1) : ℝ)| + |(c (n + 1) : ℝ)|) * |L n|)) atTop (𝓝 0) ∧
    Tendsto (fun n => ((|(b n : ℝ)| + |(c n : ℝ)|) * |L (n + 1)|)) atTop (𝓝 0)

/-- **Reduction of Aptekarev's theorem to linear forms.** If good linear forms in
`1, e⁻¹, Ein(1)` exist, then `γ` or `δ` is irrational. -/
theorem aptekarevStatement_of_linearForms (h : GoodLinearForms) : AptekarevStatement := by
  obtain ⟨a, b, c, L, hL, hne, hlim, h1, h2⟩ := h
  have hno := no_relation_of_linearForms a b c L hL hne hlim h1 h2
  by_contra hcon
  simp only [AptekarevStatement, not_or, Irrational, not_not, Set.mem_range] at hcon
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hcon
  apply hno
  refine ⟨s.num * t.den, s.den * t.den, t.num * s.den, ?_, ?_⟩
  · exact mul_ne_zero (by exact_mod_cast s.den_nz) (by exact_mod_cast t.den_nz)
  · have hbridge := eulerMascheroni_add_gompertz_div_exp
    rw [← hs, ← ht] at hbridge
    have hsd : (s.den : ℝ) ≠ 0 := by exact_mod_cast s.den_nz
    have htd : (t.den : ℝ) ≠ 0 := by exact_mod_cast t.den_nz
    have hs' : (s : ℝ) = s.num / s.den := by exact_mod_cast s.num_div_den.symm
    have ht' : (t : ℝ) = t.num / t.den := by exact_mod_cast t.num_div_den.symm
    rw [← hbridge, hs', ht', Real.exp_neg]
    push_cast
    field_simp

end EulerMascheroni
