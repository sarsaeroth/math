# certg.py: why it is rigorous

**Purpose.** certg.py computes an Arb enclosure of V_k. It covers points with general weights (the RBF
family, V<k>g_point.md) and the bump points (V4–V8), which are the one-term special case.

**How this differs from certk.py.**
1. The noise scales are exact numbers σ̃ (§4). The error against the true scales σ* is bounded analytically,
   not carried as ball radii.
2. Forward densities of L_r (§2) replace the O(k²) backward chains.
3. A U-weighted Stein identity (§3) replaces the derivative chains.

The ω_r are any finite sums of Gaussians, evaluated exactly in Arb with an explicit lattice tail (§5).

## 0. Setting

**Variables.** The signs ε, η¹, …, η^{k−1} are uniform. Z and U₁, …, U_{k−1} are iid N(0,1).

**The chain.**
- c₁ = d1ε + d2Z + d3η¹ω₁(εZ), and L₂ = c₁ + σ₁U₁.
- c_r = L_r + a_rη^rω_r(L_r), and L_{r+1} = c_r + σ_rU_r.
- F = 2Φ(L_k/τ) − 1, with L_k = c_{k−1} + σ_{k−1}U_{k−1}.

**Scales.**
- The true scales are σ*_r = b_r√v*_r, where v*_r = E ω_r(L_r)² is computed under σ* itself.
- The functional uses E∂F/∂w^r = E[U_rF]/√v*_r (Stein).

**Bounds on the weights.** 0 < ω ≤ sup ω. The sup is enclosed rigorously by Arb over a grid of real balls of
width h/8, plus the lattice tail of §5. All ω used here are entire.

## 1. The backward tables T^X, T^U (exact identities)

Let 𝒢_r be the σ-algebra of everything before (η^r, U_r). By the freezing lemma, E[F | 𝒢_r] = f_r(L_r), where

  f_r(L) = ½Σ_η T^X_r(L + a_rηω_r(L)),   T^X_r(c) = E f_{r+1}(c + σ_rU),
  f_{k−1}(L) = ½Σ_η [2Φ((L + a_{k−1}ηω_{k−1}(L))/S) − 1],   S = √(τ² + σ_{k−1}²).

The second line is exact because τN − σU ~ N(0, τ² + σ²).

**U-weighted Stein identity (exact).** U_r is 𝒢_{r+1}-measurable and independent of 𝒢_r. Hence

  E[U_rF] = E[U_r f_{r+1}(c_r + σ_rU_r)] = E[ T^U_r(c_r) ],   T^U_r(c) := E[U f_{r+1}(c + σ_rU)],

and E[T^U_r(c_r)] = E[f^U_r(L_r)] with f^U_r(L) := ½Σ_η T^U_r(L + a_rηω_r(L)).

This needs no derivative of f. It is just conditioning, and it holds for any bounded measurable f_{r+1}. The
link to E∂F/∂w^r is Stein's identity E[w^rF] = v_r E∂F/∂w^r. That is the definition used by the functional,
and it equals E[U_rF]/√v_r.

At the top, E_U[U(2Φ((c+σU)/τ) − 1)] = σ·2φ(c/S)/S. This is exact: Gaussian integration by parts, followed
by the identity above.

**Bounds.** |T^X| ≤ 1 and |T^U| ≤ E|U| = √(2/π) < 0.8.

**Off-axis bounds (contour shift).** For c = x + iy and t = u + iy/σ, the shifted contour gives

  T^X(c) = ∫ f(x + σt) φ(t − iy/σ) dt,   T^U(c) = ∫ f(x + σt)(t − iy/σ) φ(t − iy/σ) dt.

The shift is valid because the integrands are entire and Gaussian-decaying in t. Since |φ(t − iy/σ)| = φ(t)e^{y²/2σ²},

  |T^X(x+iy)| ≤ e^{y²/2σ²},   |T^U(x+iy)| ≤ e^{y²/2σ²}(0.8 + |y|/σ).

## 2. Forward densities (exact) and their error bounds

**Recursion.** L₂ = c₁ + σ₁U₁ with U₁ independent of c₁, so L₂ has density p₂(x) = E φ_{σ₁}(x − c₁), where
φ_σ(x) = φ(x/σ)/σ. Likewise

  p_{r+1}(x) = E φ_{σ_r}(x − c_r) = ∫ p_r(L)·½Σ_η φ_{σ_r}(x − L − a_rηω_r(L)) dL

(Fubini; all integrands are nonnegative). Every expectation in §1 is then a 1-D integral against p_r:

  E[η^rω_rF] = ∫ p_r ·½Σ_η ηω_r T^X_r(c_r),   E[U_rF] = ∫ p_r ·½Σ_η T^U_r(c_r),   v_r = ∫ p_r ω_r².

**Bounds on the densities.**
- (a) Each p_{r+1} is a mixture of N(·, σ_r²) densities, so 0 ≤ p_{r+1} ≤ 1/(σ_r√(2π)), and ∫p = 1.
- (b) Pointwise off-axis lemma: |φ_σ(x + iy − c)| = φ_σ(x − c)e^{y²/2σ²} for real c, hence
  |p_{r+1}(x+iy)| ≤ e^{y²/2σ_r²} p_{r+1}(x).
  - This bound is local, so it decays with p and gives sharp quadrature bounds far out.
  - On a real ball, p(x) is bounded by its value at the midpoint, plus the radius times the Markov bound
    Σk²|a_k| of the interpolant, plus the table error. Outside the table, the bound (a) is used.

**Truncation of the integrals.**
- Node integral for p_{r+1}(x): L is restricted to the window |L − x| ≤ σ_rR + |a_r| sup ω_r. Outside the
  window, |x − L − aηω| ≥ σ_rR, so the integrand is at most p_r(L)φ(R)/σ_r. The omitted part is therefore
  ≤ φ(R)/σ_r, since ∫p_r ≤ 1.
- Moments: they are integrated over [−Y_I, Y_I]. The omitted mass is 1 − ∫_{−Y_I}^{Y_I} p_r, which is computed
  as an enclosure (exact, because ∫p_r = 1), times the sup of the integrand.

## 2a. Outside the table range: rigorous tail bounds

A table covers [−Y, Y]. At real points outside that range, the table returns a rigorous enclosure of the true
function, not a crude [−1, 1]. With crude values, the edge radii grew by Λ at every level, and that
contamination moved inward by about 2.5 per level. That was observed and fixed.

**Structure used.**
- c_r = G + B, where G = d2·Z + Σ_{i<r} σ_iU_i ~ N(0, s_c²) exactly.
- |B| ≤ A_{r+1} := |d1| + |d3| sup ω₁ + Σ_{i=2}^{r} |a_i| sup ω_i.
- B may depend on G; the bounds below allow that.

**Density outside the range.** Since φ_σ is decreasing in |·|, for any δ > 0

  p_{r+1}(x) = E φ_{σ_r}(x − G − B) ≤ P(|x − G − B| < δ)/(σ_r√(2π)) + φ(δ/σ_r)/σ_r,

and P(|x − G − B| < δ) ≤ P(|G| > |x| − A − δ) = 2Φ(−(|x| − A − δ)/s_c). We take δ = 14σ_r.

**Backward tables outside the range.**
- L_k = c_j + G′ + B′, with G′ = Σ_{i≥j} σ_iU_i and |B′| ≤ A′_j := Σ_{i>j} |a_i| sup ω_i.
- 1 − F = 2Φ(−L_k/τ) = 2P_N(τN > L_k). With s′² = τ² + Σ_{i≥j}σ_i², this gives E[1 − F | c_j = c] ≤ 2Φ(−(c − A′)/s′) =: ε.
- So T^X ∈ [1 − ε, 1] for c > 0, and symmetrically for c < 0.
- Since E U = 0, T^U(c) = E[U(F − 1) | c], and Cauchy–Schwarz with 0 ≤ 1 − F ≤ 2 gives |T^U| ≤ √(2ε).

## 3. Tables, quadrature and interpolation

Every table is a piecewise Chebyshev interpolant: degree NDEG, at 2nd-kind points, on overlapping pieces of
half-length (33/64)/4.

**(i) Node enclosures.** Each node value is an adaptive Gauss–Legendre sum with Arb nodes and weights.
- The error bound is |I − Q_n| ≤ hl·64/(15(ρ²−1)ρ^{2(n−1)})·sup_{E_ρ}|g| (ATAP Thm 19.3).
- The sup is taken over a rectangle that covers the upper half of the ellipse. |g| is symmetric under
  conjugation because g is real-analytic.
- Inside that sup, every table function is replaced by its rigorous off-axis disk (§1 for T, §2(b) for p).
  So the bound concerns the true analytic integrand, not the interpolant.
- At real nodes, a table returns its interpolant plus its error radius. Outside its range it returns the
  crude bound: [−1, 1], [−0.8, 0.8], or [0, sup p].

**(ii) Interpolation error.** |T − I_nT| ≤ 4Mρ^{−n}/(ρ−1) (ATAP Thm 8.2). Here M is the bound of §1 or §2(a)
on the Bernstein ellipse, whose imaginary semi-axis is B = hl(ρ − 1/ρ)/2, and ρ is optimised on a grid.

**(iii) Node radii.** The midpoints of the node enclosures are interpolated exactly (exact coefficients). The
error |I_n(T) − I_n(mid)| ≤ Λ_n·max(node radius) is then added, with Λ_n ≤ (2/π)log(n+1) + 1 (ATAP Thm 15.2).

**(iv) Evaluation.** Clenshaw recurrence with the exact midpoint coefficients, plus the sum of the coefficient
radii (since |T_k| ≤ 1).

## 4. The exact scales σ̃, and the σ-Lipschitz bound

**Score identity.** w = σU has density φ(w/σ)/σ, and ∂_σ log[φ(w/σ)/σ] = (U² − 1)/σ. Take a bounded H that
depends on σ_j only through w_j = σ_jU_j (all other variables independent). Differentiating under the integral
(dominated convergence) gives

  ∂_{σ_j} E[H] = E[H·(U_j² − 1)]/σ_j,   so   |∂_{σ_j}E[H]| ≤ √(E H²)·√(E(U_j²−1)²)/σ_j = √2·√(E H²)/σ_j.

This uses E(U² − 1)² = E U⁴ − 2E U² + 1 = 2.

The constants used:
- H = εF: √2.
- H = η^rω_rF: √2·sup ω_r.
- H = ZF: by Cauchy–Schwarz, with Z independent of U_j, E[Z²F²(U_j²−1)²] ≤ E Z²·E(U_j²−1)² = 2, so √2.
- H = U_rF with j ≠ r: E U_r² = 1, so √2.
- H = U_rF with j = r. Here H depends on σ_r explicitly, because U_r = w_r/σ_r. Write
  g(σ) = E[U F(σU)] = σ^{−1}E[wF(w)]. Then
  g′(σ) = −g/σ + σ^{−1}E[U F·(U²−1)] = σ^{−1}E[U F (U² − 2)], so
  |g′| ≤ √(E U²(U²−2)²)/σ = √(15 − 12 + 4)/σ = √7/σ, using E U⁶ = 15 and E U⁴ = 3.
- H = ω_r(L_r)² (the variances): |∂_{σ_i} v_r| ≤ √2·√(E ω_r⁴)/σ_i ≤ √2·sup ω_r·√(v_r)/σ_i.

σ_{k−1} enters F only through w_{k−1}, inside Φ((c + w)/τ). So it is covered by the same score identity, and
S = √(τ² + σ_{k−1}²) needs no separate treatment. The mean-value theorem along the segment from σ̃ to σ*
gives |E_H(σ*) − E_H(σ̃)| ≤ Σ_j C_{H,j}·e_j/σ_j^{lo}, where e_j ≥ |σ*_j − σ̃_j| and σ_j^{lo} = σ̃_j − e_j.

**The triangular v-system.** v_r depends on σ₁, …, σ_{r−1} only.
1. v₁ has no σ-dependence. Its enclosure gives σ*₁ = d4√v₁ ∈ [ball], with σ̃₁ := mid and e₁ := |σ*₁ − σ̃₁|.
2. For r ≥ 2, compute an enclosure v̂_r of v_r(σ̃).
   - On the segment from σ̃ to σ*, first bound v_r by v_hi = v̂_r^{up} + Σ_i √2·sup ω²·e_i/σ_i^{lo}.
   - Then v*_r ∈ v̂_r ± Δ_r, with Δ_r = Σ_{i<r} √2·sup ω_r·√(v_hi)·e_i/σ_i^{lo}.
3. Set σ̃_r := mid(b_r√v̂_r), an exact dyadic, and e_r := sup|b_r√(v̂_r ± Δ_r) − σ̃_r|.

In relative terms δ_r = e_r/σ_r, so δ_r ≲ base_r + Σ_{i<r} δ_i/√(2v_r). Growth is geometric, at most
Π_r(1 + (2v_r)^{−1/2}), about 1e14 at k = 24. That is why the base enclosures are taken to about 1e-40.
The log records every e_r.

Everything else is computed with the exact σ̃. The final expectations are then shifted by the bounds above, and
the derivative terms are divided by √v*_r.

## 5. The RBF lattice tail

ω(x) = Σ_j C_j e^{−(x−c_j)²/2h²}, with c_j = c₀ + jΔ and C_j = e^{γ_j} (enclosed in Arb).

For a ball x with real part m ± ρ, all j with |c_j − m| ≤ D + ρ are summed exactly in Arb (complex x allowed).
Every other j has |Re x − c_j| ≥ D. Since |e^{−(t+iy)²/2h²}| = e^{−t²/2h²}e^{y²/2h²}, and (D + mΔ)² ≥ D² + 2mDΔ,

  |Σ_{omitted}| ≤ 2·max C·e^{y²/2h²}·Σ_{m≥0} e^{−(D+mΔ)²/2h²} ≤ 2·max C·e^{y²/2h²}·e^{−D²/2h²}/(1 − e^{−DΔ/h²}).

We take D = 16h, so e^{−128} ≈ 2.6e-56.

Weights with at most 4 terms (the bump points) are summed in full, with no tail.

## 6. The final value

V = E[εF]·E[ZF] + Σ_{r=1}^{k−1} E[η^rω_rF]·E[U_rF]/√v*_r.

Each factor is an Arb ball. It includes the quadrature, interpolation, truncation and table errors (§1–3) and
the σ-shift (§4). The product and sum are done in Arb.
