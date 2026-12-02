# Scripts

Exact and high-precision checks behind the computational statements in the preprint.

Each script tests one stated claim, given in its header comment. Run it from its own directory with `python3 -I <script>`. Dependencies are `mpmath`, `sympy` and the standard library. Where present, `.out` and `.txt` files hold the recorded output.

| Directory | What it checks | Preprint |
|---|---|---|
| `lean_checks/` | Exact checks of the Rivoal linear forms, the closed forms and the coefficient bounds used in the Lean proof | §2, App. A |
| `dir2/` | Rivoal forms at several points, the size constant 16/729, and the τ-sequence data | §3 |
| `open/` | `mahler_check.py`: identities in the corrected Mahler theorem. `vaw_saving.py`: no hidden saving in the VAW forms | §3, App. C |
| `dir08a/` | Rivoal's identity and the identity ∫e^{−t}log(t+c)dt = log c + δ(c) | §1, §3 |
| `shape2/` | The Laplace dual of Rivoal's operator is the logarithm (exact, sympy) | §5, §6 |
| `dir3/`, `dir4/` | The Hankel/Laguerre experiment and the Pilehrood-family saving test | App. C |
| `dir9/` | Stieltjes forms: the size of the archimedean error, n! and (n!)² divisibility, the p-adic depth of continued-fraction convergents, the p-adic depth of the Aptekarev–Rivoal δ-part | §5 |
| `dir11/` | The "two-sided" construction collapses to the Stieltjes forms | App. C |
| `dir12/` | p-adic: Shapiro's Cor. 3.3, the Λ-representation of 1, W_p and Γ_p′(0), and the lattice-reduction test for a W_p–Γ_p′(0) relation | §5 |
| `dir13/` | The identity for δ_s at non-integer s, and δ + e²K_med = 2e·Shi(1). Supporting identities only; not used in the preprint | — |
| `dir14/` | δ(2πik) as Fourier coefficients of −ψ(1+a), and Σ Ci(2πk) = 1/4 − γ/2 | §5.5 |
| `dir15/` | Progression sums, Möbius inversion, and the Euler–Maclaurin and π-degree data | §5.5 |
| `dir16/` | Theorem 4.9 test functions, Stieltjes divisibility formula, Hankel collapse | §4, §5 |
| `dir17/` | Generating function of the Stieltjes remainders | §4 |
| `dir18/` | Growth of n!·\|ε_n\| for the Stieltjes forms (consistency with Theorem 4.1) | §4 |
| `dir19/` | Finite-M Stieltjes identity and the sharpness of M ≥ 2n − 1 (companion to `Stieltjes.lean`) | §5, App. A |
| `dir19v/` | Checks from the verification pass (the Mahler exception, Proposition 5.6 at p = 2, Theorem 4.9 constants) | throughout |

Section numbers refer to `preprint/preprint.tex`.
