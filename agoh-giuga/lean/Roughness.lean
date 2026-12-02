import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Gap roughness (Lemma R and Corollary R′ of `conjecture_L.md`)

Let `u < v` be consecutive divisors of `n > 0` (no divisor of `n` lies strictly between them).
* `gap_roughness`: every prime `p ∣ v` satisfies `v ≤ p u`, i.e. `p ≥ v/u` (Lemma R(2)).
* `gap_roughness_not_dvd`: every prime `p ∣ n` with `p ∤ u` satisfies `v ≤ p u` (Lemma R(1)).
* `least_divisor_rough`: if `d` is the least divisor of `n` with `d ≥ t`, then every prime
  `p ∣ d` satisfies `d < p t`, i.e. `p > d/t` (Corollary R′).

Squarefreeness of `n`, assumed in the notes, is not needed: `v / p` (resp. `u p`) is itself a
divisor of `n` and would otherwise lie strictly between `u` and `v`.
-/

namespace MathFormal.AgohGiuga

/-- **Gap roughness (Lemma R(2)).** If `u < v` are consecutive divisors of `n`, then every prime
`p ∣ v` has `p ≥ v / u`, in the form `v ≤ p * u`. -/
theorem gap_roughness {n u v p : ℕ} (hv : v ∣ n) (huv : u < v)
    (hcons : ∀ w, w ∣ n → ¬ (u < w ∧ w < v)) (hp : p.Prime) (hpv : p ∣ v) : v ≤ p * u := by
  have hw : v / p ∣ n := dvd_trans (Nat.div_dvd_of_dvd hpv) hv
  have hlt : v / p < v := Nat.div_lt_self (by omega) hp.one_lt
  have hle : v / p ≤ u := by
    by_contra h
    exact hcons _ hw ⟨by omega, hlt⟩
  calc v = p * (v / p) := (Nat.mul_div_cancel' hpv).symm
    _ ≤ p * u := Nat.mul_le_mul_left p hle

/-- **Lemma R(1).** If `u < v` are consecutive divisors of `n > 0`, every prime `p ∣ n` with
`p ∤ u` has `v ≤ p * u`. -/
theorem gap_roughness_not_dvd {n u v p : ℕ} (hn : 0 < n) (hu : u ∣ n)
    (hcons : ∀ w, w ∣ n → ¬ (u < w ∧ w < v)) (hp : p.Prime) (hpn : p ∣ n) (hpu : ¬ p ∣ u) :
    v ≤ p * u := by
  have hcop : Nat.Coprime u p := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpu))
  have hw : u * p ∣ n := hcop.mul_dvd_of_dvd_of_dvd hu hpn
  have hu0 : 0 < u := Nat.pos_of_dvd_of_pos hu hn
  have hlt : u < u * p := by
    have := hp.one_lt
    nlinarith
  by_contra h
  exact hcons _ hw ⟨hlt, by rw [Nat.mul_comm]; omega⟩

/-- **Corollary R′.** If `d` is the least divisor of `n` with `d ≥ t`, then every prime
`p ∣ d` satisfies `d < p * t` (i.e. `P⁻(d) > d / t`). Only minimality is used. -/
theorem least_divisor_rough {n d p : ℕ} {t : ℝ} (hd : d ∣ n)
    (hmin : ∀ w, w ∣ n → t ≤ w → d ≤ w) (hp : p.Prime) (hpd : p ∣ d) (hd0 : 0 < d) :
    (d : ℝ) < p * t := by
  have hw : d / p ∣ n := dvd_trans (Nat.div_dvd_of_dvd hpd) hd
  have hlt : d / p < d := Nat.div_lt_self hd0 hp.one_lt
  have hwt : ((d / p : ℕ) : ℝ) < t := by
    by_contra h
    push Not at h
    have := hmin _ hw h
    omega
  have hdp : ((d : ℕ) : ℝ) = p * ((d / p : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hpd).symm
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [hdp]
  exact mul_lt_mul_of_pos_left hwt hp0

end MathFormal.AgohGiuga
