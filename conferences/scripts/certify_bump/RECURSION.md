# The 1-D recursion behind `certk.py`: an exact identity

This note shows that the quantities `certk.py` encloses are exactly the terms of the defining functional
V_k in `step3_seed/V{k}_point.md`. Every step is one of three things:
- conditioning on a σ-algebra, using independence (the freezing lemma);
- a closed-form Gaussian integral;
- Gaussian integration by parts.

Nothing is fitted. Agreement to 1e-13 is a consistency check only; it is not used as proof.

## 0. Model, and some notation

The signs ε, η¹, …, η^{k−1} are uniform on {±1}. Z, U₁, …, U_{k−1} are iid N(0,1). All of these are mutually
independent. Set w^r = √v_r·U_r, where v₁, …, v_{k−1} are constants defined in §5.

Define σ_r := b_r√v_r, with b₁ := d4. Rewrite the scheme as follows.

- c₁ := d1·ε + d2·Z + d3·η¹ω₁(ε,Z), and L₂ = c₁ + σ₁U₁.
- For 2 ≤ r ≤ k−1:
  - c_r := L_r + a_r·η^r·ω_r(L_r), where ω_r(L) = exp(−L²/(2h_r²));
  - L_{r+1} = c_r + σ_rU_r.
- F = 2Φ(L_k/τ) − 1.

This is the scheme of V_k_point.md verbatim: L_{r+1} = L_r + a_rη^rω_r + b_rw^r.

Filtration. Let 𝒢₂ := σ(ε, η¹, Z, U₁). For r ≥ 2, let 𝒢_{r+1} := σ(𝒢_r, η^r, U_r). Then:
- L_r is 𝒢_r-measurable;
- (η^r, U_r, …, η^{k−1}, U_{k−1}) is independent of 𝒢_r;
- F = Ψ_r(L_r; η^r, U_r, …) for a fixed bounded measurable Ψ_r.

## 1. Conditional expectations depend on L_r only

By the freezing lemma, E[F | 𝒢_r] = f_r(L_r), where f_r(L) := E Ψ_r(L; η^r, U_r, …). Conditioning first on
𝒢_{r+1} gives (tower property, then freezing)

  f_r(L) = ½ Σ_{η=±1} T_r(L + a_rηω_r(L)),   T_r(c) := E f_{r+1}(c + σ_rU)     (2 ≤ r ≤ k−2)      (R)

Top level. E_U[2Φ((c + σU)/τ) − 1] = 2Φ(c/S) − 1, with S = √(τ² + σ²). This is exact: Φ((c+σU)/τ) =
P(τN ≤ c + σU), and τN − σU ~ N(0, τ²+σ²). Here σ_{k−1}² = b_{k−1}²v_{k−1}. So

  f_{k−1}(L) = ½ Σ_η [2Φ((L + a_{k−1}ηω_{k−1}(L))/S) − 1].

This is chain **X**: T^X_r = T_r. Because U₁ is independent of (ε, η¹, Z), we also have
E[F | ε, η¹, Z] = T^X₁(c₁) with T^X₁(c) = E f₂(c + σ₁U).

## 2. The stage-0/1 terms

ε, Z and η¹ω₁(ε,Z) are measurable with respect to σ(ε, η¹, Z). Hence

  E[εF] = E[ε T^X₁(c₁)],   E[ZF] = E[Z T^X₁(c₁)],   E[η¹ω₁F] = E[η¹ω₁ T^X₁(c₁)].

These are one-dimensional integrals in Z, averaged over (ε, η¹). The functional uses E[ZF] = E∂_zF, and
`certk.py` computes E[ZF] directly.

## 3. The η^rω_r F terms (chains O{r})

ω_r(L_r) is 𝒢_r-measurable, and E[η^rF | 𝒢_r] = ½Σ_η η·T^X_r(L_r + a_rηω_r(L_r)) by the computation in (R).
Therefore

  E[η^rω_rF] = E[ f^{O_r}_r(L_r) ],   f^{O_r}_r(L) := ½Σ_η η ω_r(L) T^X_r(L + a_rηω_r(L)).

For r = k−1, replace T^X_r by 2Φ(·/S) − 1.

For any bounded g, E[g(L_r) | 𝒢_{r−1}] = ½Σ_η E_U g(c_{r−1} + σ_{r−1}U). The same identity holds with
c₁ at the bottom. So E[g(L_r)] is obtained by the same recursion (R) applied to g, all the way down to
E_Z avg_{ε,η¹} T^g₁(c₁). This "plain propagation" is used for every chain below.

## 4. The derivative terms (chains DX, P{r}, W)

By definition (Stein), E∂F/∂w^r = E[w^rF]/v_r = E[U_rF]/√v_r.

U_r is 𝒢_{r+1}-measurable, so E[U_rF] = E[U_r f_{r+1}(c_r + σ_rU_r)]. Here c_r is 𝒢_r-measurable and U_r is
independent of 𝒢_r. Gaussian integration by parts, E[U g(c + σU)] = σ E[g′(c + σU)], holds for C¹ g with g
and g′ bounded. Hence

  E[U_rF]/√v_r = b_r · E[f′_{r+1}(L_{r+1})] = b_r · E[T^{DX}_r(c_r)],   T^{DX}_r(c) := E f′_{r+1}(c + σ_rU).

Differentiability, by downward induction:
- Each T_r is a Gaussian convolution of a bounded function, so it is entire, and T_r′(c) = E f′_{r+1}(c+σ_rU)
  whenever f′_{r+1} is bounded (differentiation under the integral).
- From (R), f′_r(L) = ½Σ_η (1 + a_rηω_r′(L)) T′_r(L + a_rηω_r(L)), with |ω_r′| ≤ e^{−1/2}/h_r.
- At the top, f′_{k−1}(L) = ½Σ_η 2φ(M/S)/S · (1 + a_{k−1}ηω′_{k−1}(L)), with M = L + a_{k−1}ηω_{k−1}(L).
- So every f′_r is bounded. This is chain **DX** (T^{DX}_r = T^X_r′).

How the terms are assembled:
- **r = 1:** E∂F/∂w¹ = d4·E[T^{DX}₁(c₁)].
- **2 ≤ r ≤ k−2:** E[T^{DX}_r(c_r)] = E[f^{P_r}_r(L_r)], with f^{P_r}_r(L) := ½Σ_η T^{DX}_r(L + a_rηω_r(L)). This
  is propagated plainly (§3), as chain **P{r}**, and multiplied by b_r at the end.
- **r = k−1:** E_U[U(2Φ((c+σU)/τ) − 1)] = σ·2φ(c/S)/S, which is exact by integration by parts and then §1. So
  E∂F/∂w^{k−1} = E[½Σ_η 2b_{k−1}φ(M/S)/S]. This is chain **W**, propagated plainly.

This agrees with the "equivalent 1-D form" stated in V5_point.md: its h_r is f_r, and its G_{r+1} is T_r.

## 5. The variances (chains V{r})

v₁ = ½Σ_e E exp(−(eZ−μ₁)²/s₁²) is a one-dimensional integral.

For r ≥ 2, v_r = E ω_r(L_r)², and L_r = c_{r−1} + σ_{r−1}U_{r−1}. The closed form is

  E_U exp(−(c + σU)²/h²) = (1 + 2σ²/h²)^{−1/2} exp(−c²/(h² + 2σ²)),

an exact Gaussian integral. Then propagate plainly down to Z. v_r depends only on v₁, …, v_{r−1}, through
σ₁, …, σ_{r−1}. So the order v₁, σ₁, v₂, …, v_{k−1}, S is well-founded.

## 6. Fubini

Every integrand above is bounded. The bounds are |ω| ≤ 1, |2Φ−1| ≤ 1, and the explicit sup bounds on the
derivative chains (§4). So every exchange of the order of integration is justified.

## 7. What is numerical, and how it is made rigorous

Only the one-dimensional integrals T^Q_j(c) = E f^Q_{j+1}(c + σ_jU) and the final Z-integral are computed
numerically. The rigorous treatment is in the header of `certk.py`. The ingredients are:
- adaptive Gauss–Legendre with Arb nodes, plus the Bernstein-ellipse bound (ATAP Thm 19.3);
- explicit tails sup|f|·P(|U| > 8);
- tabulation as piecewise Chebyshev interpolants, with the error bound of ATAP Thm 8.2. The bound on the
  ellipse comes from |T(x+iy)| ≤ sup_ℝ|f|·e^{y²/(2σ²)}, which follows from the contour-shift form
  T(c) = ∫ f(σt) φ(t − c/σ) dt;
- the Lebesgue constant ≤ (2/π)log(n+1) + 1 (ATAP Thm 15.2), to propagate the radii of the node enclosures.

Independent checks:
1. V₄ certified through this recursion is [0.37926000108830, 0.37926000111029]. That interval lies inside
   the direct 2-D-cubature enclosure [0.3792599971, 0.3792600043] (`../certV4.log`). The run is in `test4/`.
2. `xcheck_direct.py` evaluates V_k in double precision straight from the scheme, on a tensor grid over
   (z, u₁, …, u_{k−2}), with no use of this recursion.
