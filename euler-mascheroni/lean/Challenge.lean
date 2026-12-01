import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Irrationality of the Euler–Mascheroni constant: canonical target statements

This file contains *no proofs of open problems* and no `sorry`. It fixes, as `Prop`-valued
definitions, the statements that the `EulerMascheroniLean` development is about, so that
any future result can be checked against an unambiguous target.

* `γ = Real.eulerMascheroniConstant` (Mathlib; notation `γ` in namespace `Real`).
* `δ = gompertzConstant = ∫₀^∞ e^{-x}/(1+x) dx ≈ 0.596347362323194…` (Euler–Gompertz constant).

Open problems (as of 2026):
* `IrrationalEulerMascheroni`   : `γ ∉ ℚ`.
* `TranscendentalEulerMascheroni`: `γ` is transcendental over `ℚ`.
* `IrrationalGompertz`           : `δ ∉ ℚ`.
* `TranscendentalGompertz`       : `δ` is transcendental over `ℚ`.

Known theorems (stated here as `Prop`s; `AptekarevStatement` is proved in `Aptekarev.lean`
 as `aptekarevStatement_holds`, `RivoalStatement` is not formalized):
* `AptekarevStatement`  — Aptekarev (2009), "On linear forms containing the Euler constant",
  arXiv:0902.1768; also Hessami Pilehrood–Hessami Pilehrood, J. Number Theory 133 (2013):
  at least one of `γ`, `δ` is irrational.
* `RivoalStatement`     — T. Rivoal, "On the arithmetic nature of the values of the gamma function,
  Euler's constant, and Gompertz's constant", Michigan Math. J. 61 (2012) 239–254:
  at least one of `γ`, `δ` is transcendental. (Rivoal's Theorem 1(ii) also gives the
  irrationality statement, with an irrationality measure.)

All known "γ or δ" results go through the identity `γ + δ / e = Ein(1)`, with
`Ein(1) = ∑_{n≥1} (-1)^{n+1} / (n · n!)`; it is proved in `GompertzIdentity.lean`, and the
reduction of `AptekarevStatement` to explicit linear forms is in `LinearFormsCriterion.lean`.
-/

namespace EulerMascheroni

open Real MeasureTheory Set

/-- The Euler–Gompertz constant `δ = ∫₀^∞ e^{-x} / (1 + x) dx ≈ 0.5963473623`. -/
noncomputable def gompertzConstant : ℝ := ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) / (1 + x)

/-- **Open.** The Euler–Mascheroni constant is irrational. -/
def IrrationalEulerMascheroni : Prop := Irrational Real.eulerMascheroniConstant

/-- **Open.** The Euler–Mascheroni constant is transcendental over `ℚ`. -/
def TranscendentalEulerMascheroni : Prop := Transcendental ℚ Real.eulerMascheroniConstant

/-- **Open.** The Euler–Gompertz constant is irrational. -/
def IrrationalGompertz : Prop := Irrational gompertzConstant

/-- **Open.** The Euler–Gompertz constant is transcendental over `ℚ`. -/
def TranscendentalGompertz : Prop := Transcendental ℚ gompertzConstant

/-- **Theorem (Aptekarev 2009, arXiv:0902.1768; Hessami Pilehrood–Hessami Pilehrood, JNT 2013;
Rivoal 2012).** At least one of `γ`, `δ` is irrational. Not formalized here. -/
def AptekarevStatement : Prop :=
  Irrational Real.eulerMascheroniConstant ∨ Irrational gompertzConstant

/-- **Theorem (Rivoal 2012, Michigan Math. J. 61, 239–254).** At least one of `γ`, `δ` is
transcendental. Not formalized here. -/
def RivoalStatement : Prop :=
  Transcendental ℚ Real.eulerMascheroniConstant ∨ Transcendental ℚ gompertzConstant

/-- Rivoal's statement implies Aptekarev's (transcendental numbers are irrational).
This is the only implication proved in this file; it is a sanity check of the statements. -/
theorem aptekarevStatement_of_rivoalStatement (h : RivoalStatement) : AptekarevStatement := by
  have key : ∀ x : ℝ, Transcendental ℚ x → Irrational x := by
    intro x hx
    rintro ⟨q, rfl⟩
    exact hx (isAlgebraic_algebraMap q)
  rcases h with h | h
  · exact Or.inl (key _ h)
  · exact Or.inr (key _ h)

/-- Sanity check: each open problem implies the corresponding "or" statement. -/
theorem aptekarevStatement_of_irrational (h : IrrationalEulerMascheroni) :
    AptekarevStatement := Or.inl h

end EulerMascheroni
