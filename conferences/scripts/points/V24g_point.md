# V24g_point: frozen 24-seed point with general (entire, RBF) weights

**FROZEN 2026-11-25.** This is the same family and the same functional as V7_point/V7g_point, with k = 24 (stages
r = 2..23). The decimal literals in `V24g_params.txt` define it, as exact rationals; they are `repr(float)` of
`V24g.npz`. The weight layout is as in V7g_point.md:
- ω₁(u) = Σ_{j=0}^{120} exp(γ1_j)e^{−(u−u_j)²/(2·0.1²)}, with u_j = −6 + 0.1j;
- ω_r(L) = Σ_{j=0}^{150} exp(γ_{r,j})e^{−(L−c_j)²/(2·0.04²)}, with c_j = −3 + 0.04j.

Every weight is normalised to sup ≈ 1. τ = 0.01 and d2 = 0.1764811190335554.

The rule is X = 2Φ(L₂₄/τ) − 1. The functional is V₂₄ = E[εF]E[ZF] + E[η¹ω₁F]E∂_{w¹}F + Σ_{r=2}^{23} E[η^rω_rF]E∂_{w^r}F.
The hypotheses of Theorem F_k are as for V7_point (smooth bounded weights, (S1), Lemma C).

## Reference values (`freeze.py`)
- N = 801, X = 4: 0.405201583 (mass leak 7.6e−6 at X = 4; L has sd ≈ 1.2 at the end)
- N = 1601, X = 6, M = 641: 0.40520160506216
- N = 3201, X = 6, M = 641: 0.40520160506217
- **V₂₄g ≈ 0.4052016051.** That is +0.01451 over V7_point and +0.01411 over V7g.
- Parts:
  - v₁ = 0.2012940;
  - E[εF] = 0.1562185, E[ZF] = 0.1546336, E[η¹ω₁F] = 0.0810371, E∂_{w¹}F = 0.3974429;
  - stage terms r = 2..23: .035569 .032128 .029136 .026415 .023863 .022749 .021261 .019813 .018322 .016809
    .015299 .013940 .012912 .011688 .010468 .009221 .007874 .006718 .005671 .004215 .002993 .001777.
- Explicit-matrix check of the grid version (`simgen.py`, random ±1, n = 8000, 6 reps): 0.4038 ± 0.0016, against
  the Gaussian value 0.4051.

**Certifier note.** The recursion certifier (RECURSION.md) applies unchanged. Its cost is linear in k.
- Late-stage σ_r ≈ 0.13–0.16, which is no narrower than at k = 7.
- L spreads to sd ≈ 1.2, so the grid needs X ≳ 6.
- The RBF weights need the strip bound |ω(x+iy)| ≤ e^{y²/(2h²)}·ω(x), with h = 0.04.
