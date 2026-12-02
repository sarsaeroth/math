# Euler's constant and Gompertz's constant: a formal proof of the disjunction, and why the known methods stop there

Preprint, LaTeX source, Lean 4 formalization, and verification scripts.

| Path | Contents |
|---|---|
| `preprint.pdf` | Preprint (32 pages) |
| `preprint/` | LaTeX source (main file `preprint.tex`, section files, bibliography `refs.bib`) |
| `lean/` | Lean 4 + Mathlib formalization (Lake project, library `EulerMascheroniLean`; all `.lean` files flat in `lean/`) |
| `scripts/` | Exact and high-precision checks behind the computational statements (index in `scripts/README.md`) |

## Results

Notation: γ is Euler's constant, δ = ∫₀^∞ e^{−t}/(1+t) dt is Gompertz's constant, and δ(z) = ∫₀^∞ e^{−t}/(t+z) dt.

- **Theorem 1.1** (Aptekarev; Rivoal; formally verified). γ and δ are not both rational. The proof follows Rivoal's Hermite–Padé forms and replaces Nesterenko's criterion by a 2×2 determinant argument.
- **Transcendence side** (§3). Siegel–Shidlovskii-type methods leave exactly one unknown free.
  - Theorem 3.1, multi-point: tr.deg Q(e^{z_i}, Ein(z_i)) = m + rank.
  - Corollary 3.3: at most two of δ(1), δ(2), δ(4), …, δ(2^m) are algebraic.
  - Proposition 3.4: "at most two" is the ceiling of the method for any set of points.
  - Theorem 3.5: a corrected form of a 1968 claim of Mahler, including the exceptional rational point.
  - Proposition 3.9: if γ ∈ Q then δ has irrationality exponent 2, and conversely.
  - Proposition 3.11 (from theorems of Fresán–Jossen): every extension of Q(−1) by Q(0) in exponential motives is classical plus a rational multiple of the Euler–Mascheroni motive.
- **Approximation side** (§4).
  - Theorem 4.1: a scheme whose generating functions have moderate growth at ∞ is either eventually exact or has limsup (n!·|Q_nα − P_n|)^{1/n} = ∞. This gives the trichotomy of Table 4.
  - Proposition 4.7: the generating function of the remainders is the partner function δ(w).
  - Theorem 4.9 and Corollary 4.10: positivity certificates with integer coefficients cannot be small in degree ≥ 200.
- **One obstacle** (§5).
  - Proposition 5.1 and Corollary 5.2: an instance of Fischler–Rivoal's Conjecture 2 is equivalent to an archimedean-to-p-adic transfer, and hence to δ ≠ c.
  - Theorem 5.4: the Stieltjes forms are a basis of the lattice of forms agreeing with the p-adic sums W_p mod (n!)².
  - Computational evidence that the explicit forms that are small at ∞ have no p-adic depth.
  - Proposition 5.6: 1, W_p and Γ_p′(0) are values of one explicit p-adic functional, with no small linear relation.
  - §5.5: δ(2πik) are the Fourier coefficients of −ψ(1+a); Σ_{k≥1} Ci(2πk) = 1/4 − γ/2; the relation inverts by Möbius.
- **§6:** what a proof of γ ∉ Q would have to contain.

None of the results proves that γ is irrational.

## Formalized results

All results below depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide` and no new axiom. `lean/Axioms.lean` prints the axioms of every theorem listed. A clean `lake build` takes about 30 s against a prebuilt Mathlib (`v4.37.0-rc1`).

File paths are relative to `lean/`.

| Paper statement | Lean name | File |
|---|---|---|
| Identity γ + δ/e = Ein(1) (eq. 1.1 at z = 1) | `EulerMascheroni.eulerMascheroni_add_gompertz_div_exp` | `GompertzIdentity.lean` |
| γ = Ein(1) − E₁(1); δ = e·E₁(1); 0 < δ < 1 | `eulerMascheroni_eq_ein_sub_e1`, `gompertzConstant_eq_exp_mul_e1One`, `gompertzConstant_pos`, `gompertzConstant_lt_one` | `GompertzIdentity.lean` |
| Elimination criterion (2×2 determinant) | `EulerMascheroni.no_relation_of_linearForms`, `aptekarevStatement_of_linearForms` | `LinearFormsCriterion.lean` |
| Rivoal's forms: series and coefficient identities, limits | `EulerMascheroni.Rivoal.I_eq_series`, `I_eq_form`, `goodLinearForms` | `Aptekarev.lean` |
| **Theorem 1.1** (γ or δ irrational) | `EulerMascheroni.aptekarevStatement_holds` | `Aptekarev.lean` |
| Theorem 5.4: det(v_n, v_{n+1}) = (n!)² | `EulerMascheroni.Stieltjes.det_eq` | `Stieltjes.lean` |
| Theorem 5.4: exact finite identity for B_nS_M − A_n | `EulerMascheroni.Stieltjes.form_eq` | `Stieltjes.lean` |
| Theorem 5.4: (n!)² ∣ B_nS_M − A_n for M ≥ 2n − 1 | `EulerMascheroni.Stieltjes.form_dvd` | `Stieltjes.lean` |
| **Theorem 5.4** (lattice basis, M ≥ 2n + 1) | `EulerMascheroni.Stieltjes.lattice_iff` | `Stieltjes.lean` |
| Theorem 4.1, algebraic core (eventual exactness; α in the coefficient field) | `EulerMascheroni.NoGo.mem_range_of_smul_sub_eq_poly`, `mem_range_of_not_rational`, `isAlgebraic_of_not_rational` | `NoGoDescent.lean` |
| §4.3, value group: k!·H_k ∈ Z and Γ′(k+1) ∈ Z − k!·γ | `EulerMascheroni.ValueGroup.factorial_mul_harmonic_isInt`, `deriv_Gamma_nat_mem` | `ValueGroup.lean` |

`Challenge.lean` fixes the statements (`AptekarevStatement`, `RivoalStatement`) as `Prop`-valued definitions.

Proved in the paper only:
- the analytic step of Theorem 4.1 (entire with polynomial growth ⇒ polynomial);
- the results of §3, which rest on the Siegel–Shidlovskii theorem and on Fresán–Jossen;
- Theorem 4.9;
- Propositions 5.1 and 5.6;
- §5.5.
