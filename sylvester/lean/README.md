# SylvesterLean: Lean 4 / Mathlib formalization

Lake project, library `SylvesterLean`, toolchain `leanprover/lean4:v4.37.0-rc1`, Mathlib `v4.37.0-rc1` (pinned in
`lakefile.toml` and `lake-manifest.json`). The build directory `.lake/` is not shipped; Lake creates it.

```sh
cd lean
lake exe cache get        # download prebuilt Mathlib
lake build
lake env lean Axioms.lean # print axioms of all main theorems
```

No file contains `sorry`, `axiom` or `native_decide`. `Axioms.lean` runs `#print axioms` on all 213 main theorems.
Each one depends only on `propext`, `Classical.choice` and `Quot.sound`, or on a subset of them.

Namespaces:
- `NonWieferich`: all files except the ones below.
- `Sylvester`: `Sylvester.lean`, `MovingTarget.lean`, and the files ported from earlier notes, `Opt.lean`,
  `Bookkeeping.lean`, `Arith.lean`.
- `Sylvester` also: `Residues.lean`, `SSE.lean`.
- `G1`, `Inv` and `SieveWall`: the files of the same names.

Notation:
- `G(n) = gcd(2^n-1, 3^n-1)`.
- A *witness* of `p` is a prime `ℓ ∣ G(p)`.
- `h(e) = max(a⁺log2+b⁺log3, a⁻log2+b⁻log3)`, `V = 3/(log2·log3)` and `c_M = 2/√V`.
- `d_p = ord_p(2)` (`ordTwo`) and `w_p = v_p(2^{d_p}-1)` (`wTwo`).
- `s_1 = 2`, `s_{n+1} = s_n²-s_n+1` (`sylv`).

## Formalized results (keyed by preprint label)

### Section 2: Sylvester's sequence

| label | statement | Lean name | file |
|---|---|---|---|
| ar:lem:basic(a) | `s_{n+1}-1 = s_n(s_n-1) = s_1⋯s_n`; `4s_{n+1}-3 = (2s_n-1)²` | `sylv_succ_sub_one`, `sylv_succ_sub_one_prod`, `four_mul_sub_three` | Sylvester.lean |
| ar:lem:basic(b) | `s_n ≡ 1 (mod s_m)` for `m < n`; pairwise coprime | `sylv_modEq_one`, `sylv_coprime` | Sylvester.lean |
| ar:lem:basic(c) | `3 ∣ s_n` only for `n = 2`; `p ∣ s_{n+1}` (`n ≥ 2`) ⇒ `ord_p(s_n) = 6`, `p ≡ 1 (mod 6)` | `three_dvd_sylv_iff`, `orderOf_sylv_eq_six`, `six_dvd_pred` | Sylvester.lean |
| ar:lem:basic(d) | `p ∣ s_m` ⇒ `s_1,…,s_m` are distinct mod `p`, none is `≡ 1`, and `p ≥ 2m-1` | `sylv_ne_mod`, `sylv_ne_one_mod`, `two_mul_le` | Sylvester.lean |
| ar:thm:fq | `v_p(s_{n+1}) = 1+v_p(q_p(s_n)) = 1+v_p(q_p(s_n-1))`; `t_p ≡ q_p(s_{n+1}-1) ≡ Σ_{k≤n} q_p(s_k)`; additivity of `q_p` | `fq_valuation`, `fq_tp`, `fq_sum`, `fq_mul` | Sylvester.lean |
| ar:lem:chain | `δ(f(a)) = (a+a^p-1)δ(a)+Γ(a)` exactly; `Γ(a) mod p` depends only on `a mod p` | `chain_rule`, `Gam_congr` | MovingTarget.lean |
| ar:prop:orbit | `δ(x_m) ≡ A_mδ(x_1)+B_m (mod p)`; `A_m, B_m mod p` depend only on `x_1 mod p` | `delta_orbit`, `AB_congr` | MovingTarget.lean |
| ar:thm:mt | (mt) `t_p ≡ -2A_m q_p(2)+B_m`; (a) generic: `p² ∣ s_m ↔ q_p(2) ≡ τ_p = B_m/(2A_m)`; (b) critical: `p ∣ 2s_i-1` ⇒ `p² ∣ 4s_{i+1}-3` and `s_{i+1+j} ≡ f^j(c_1) (mod p²)` | `moving_target`, `moving_target_generic`, `critical_sq`, `critical_orbit` | MovingTarget.lean |
| ar:cor:lift | `f^{m-1}(2+pt)/p ≡ A_m(t-2q_p(2))+B_m`; `p² ∣ f^{m-1}(2+pt) ↔ A_m t ≡ 2A_m q_p(2)-B_m` | `bad_lift`, `bad_lift_iff` | MovingTarget.lean |
| ar:thm:residues(i),(ii) | `s_m ≡ 3` or `7 (mod 8)` by parity (`m ≥ 2`); `s_m ≡ 7 (mod 9)` (`m ≥ 3`) | `sylv_mod_eight`, `sylv_mod_nine` | Sylvester.lean |
| ar:thm:residues(i), consequence | `s_m` (`m ≥ 2`) has a prime `p ≡ 3 (mod 4)` with `v_p(s_m)` odd; for `m ≥ 3` such `p` are `≡ 7 (mod 12)` | `exists_odd_exp_three_mod_four`, `mod12_of_three_mod_four`, `mem_of_prime_powers` | Residues.lean |
| ar:thm:residues(ii), consequence | `s_m` (`m ≥ 3`) has a prime `p ≡ 4, 7 (mod 9)` with `3 ∤ v_p(s_m)` | `exists_exp_mod_nine` | Residues.lean |
| ar:thm:residues(iii), first statement | `#{2 ≤ m ≤ M : ∃ p ∥ s_m} + #{2 ≤ m ≤ M : ∃ p, v_p(s_m)` odd `≥ 3} ≥ M - 1` | `dichotomy_count` | Residues.lean |
| ar:thm:sse(a) | `n ≥ 4`, `d > 1`, `d² ∣ s_n` ⇒ `d ≢ ±1 (mod s_{n-2})` (`s_4, s_5, s_6` squarefree; `n ≥ 7` by the size argument) | `sse_a`, `sse_core` | SSE.lean |

### Section 3: non-Wieferich primes

| label | statement | Lean name | file |
|---|---|---|---|
| nw:lem:lte | `d_p ∣ n` ⇒ `v_p(2^n-1) = w_p+v_p(n)` (odd `p`); `p ∣ 2^n-1 ↔ d_p ∣ n` | `lte`, `dvd_two_pow_sub_one_iff` | NW.lean |
| nw:lem:forced(a) | `(a^n-1)/p ≡ -n q_p(a) (mod p^v)` | `lemmaF`, `lemmaF_core` | LemmaF.lean |
| nw:thm:E | `n ∈ E ↔` every odd non-Wieferich `q` with `d_q ∣ n` divides `n`; `F` finite with product `Q` ⇒ `QZ_{>0} ⊆ E`; `F` infinite ⇔ no `aZ_{>0} ⊆ E` | `mem_E_iff`, `E_of_finite`, `not_mem_E_of_infinite`, `F_infinite_iff_no_progression` | NW.lean |
| nw:lem:cyc | `v_q(Φ_n(2)) = w_q` (`n = e`), `1` (`n = eq^a`, `a ≥ 1`), `0` otherwise; a prime `p ∣ Φ_n(2)`, `p ∤ n`, has `ord_p 2 = n` and `v_p = w_p`; a prime `p ∣ Φ_n(2)`, `p ∣ n`, has `v_p = 1`, `n = ord_p(2)p^a` and `p = P(n)` (so `r ∈ {1, P(n)}`) | `cyc_valuation`, `cyc_valuation_e`, `cyc_valuation_eqa`, `cyc_valuation_zero`, `primitive_part`, `nonprimitive_part` | Cyc.lean |
| nw:lem:powerful (divisibility part) | `gcd(N, N') ∣ D_c(N)` for all integer weights; `N/rad N ∣ gcd(N, N')`; every term of `D_c(N)` is divisible by `p^{v_p(N)-1}`; `D_c(N) ≡ c_p v_p(N) N/p (mod p^{v_p(N)})` | `gcd_dvd_leibniz`, `Q_dvd_gcd`, `pow_dvd_leibniz`, `leibniz_mod` | MSslack.lean, NW.lean, Additive.lean |
| nw:thm:MSslack(a),(b) | `G_n ∣ D(M_n)`, `G_n ∣ V_n`, `V_n = nc_2 + 2e_n`; if `V_n ≠ 0`: `M_n/rad M_n ≤ G_n ≤ \|V_n\| ≤ n\|c_2\| + 2\|e_n\|` | `MSslack_a`, `MSslack_b` | MSslack.lean |
| nw:thm:chain (first statement) | the closure step: `n ∈ E`, `m ∣ n`, `q ∈ F`, `d_q ∣ m` ⇒ `q ∣ n` (so `E ∩ aZ ⊆ m_kZ` by induction) | `chain_step` | NW.lean |
| nw:thm:omega4 | `Ω(2^n-1) ≤ 4` ⇒ some `p ∥ 2^n-1` with `w_p = 1`; `2^n-1` is not a square or a cube; a powerful `N` with `Ω ≤ 4` is a square or a cube; `NW(2^L) ≥ #{ℓ ≤ L prime : Ω(M_ℓ) ≤ 4}` | `omega4`, `not_square`, `not_cube`, `square_or_cube_of_powerful`, `omega4_count`, `count_of_exists` | Omega4.lean |
| nw:thm:omega6(a) | `Ω(2^n-1) ≤ 6` ⇒ some `p ∥ 2^n-1` with `w_p = 1`, or `2^n-1 = p³q²`; a powerful `N` with `Ω ≤ 6` is a square, cube, fifth power or `p³q²`; `2^n-1` is no odd `k`-th power (`k ≥ 3`); the count `NW(2^L) ≥ #{ℓ ≤ L : Ω(M_ℓ) ≤ 6, M_ℓ ≠ p³q²}` | `omega6`, `powerful_six`, `not_odd_pow`, `omega6_count` | Omega6.lean |
| nw:thm:omega6(b) | `M_ℓ = p³q²` ⇒ `w_p = 3`, `w_q = 2`, `p ≡ q ≡ 1 (mod 2ℓ)`, `p ≡ 7`, `q ≡ ±1 (mod 8)`, `p³(2ℓ+1)² < 2^ℓ`, `3s+2t ≡ q_ℓ(2) (mod 2ℓ)` | `omega6_b` | Omega6.lean |
| nw:thm:sdc2(b) | `ψ* = (2p, np², n) ∈ T(1, M_n)` | `psiStar_identity`, `psiStar_mem` | PastenC2.lean |
| nw:thm:sdc2(c) | `(0,p,-q) ∈ T`; determinant identity; `2pψ = α(0,p,-q)+tψ*` | `kernel_mem`, `det_identity`, `two_p_smul_mem_span` | PastenC2.lean |
| nw:thm:sdc2(d) | `α = 0` ⇒ `ψ` is a multiple of `ψ*`; `\|α\|q ≤ (n+2p)‖ψ‖`; for odd `n`, `M_n = pq`, `p < q` primes and `q > np²(n+2p)`: `m_n = np²` | `alpha_zero_multiple`, `alpha_bound`, `C2d_min_norm`, `sdc2d` | PastenC2.lean, NW.lean |
| nw:thm:sdc2(d), uniqueness | the minimum `np²` is attained only by `±ψ*` | `C2d_unique`, `sdc2d_unique` | PastenC2.lean, NW.lean |

### Section 4: two bases, Silverman's problem, `h(p)`

| label | statement | Lean name | file |
|---|---|---|---|
| tb:lem:dw (core) | `2^a3^b ≡ 2^c3^d (mod p)`: `p² ∣ difference ↔ p ∣ (a-c)q_p(2)+(b-d)q_p(3)` | `sq_dvd_two_three_iff`, `sq_dvd_two_three_sub_one_iff` | Prop5.lean |
| tb:prop:gp (a) | `p ∣ g_p`; `p² ∣ g_p ↔ DW`; `v_p(g_p) = 1 ↔` not DW (for the ideal `span S_p ⊆ ℤ`) | `prop5a`, `prop5a_padicVal` | Prop5.lean |
| tb:lem:tower (part) | `w_ℓ ≥ 2 ↔ ℓ` is DW; `w_ℓ ≥ 1`; `ℓ ∣ u_e-v_e ⇒ ℓ^{w_ℓ} ∣ u_e-v_e` (i.e. `Λ_ℓ ⊆ Λ_{ℓ^{w_ℓ}}`) | `two_le_wEll_iff`, `wEll_pos`, `tower` | B10.lean, Matthews.lean |
| tb:lem:matthews (for `M(y)`) | pigeonhole: `d_ℓ ≤ y` ⇒ `ℓ ∣ u_e-v_e` for some `e` in the half-box `H`; `Σ_{e∈H}(\|e₁\|log2+\|e₂\|log3) = (log6/2)s(s+1)(2s+1)`; `M(y) ≤ (log6/2)s(s+1)(2s+1) ≤ 3 log6 · y√y` | `exists_mem_Hbox`, `sum_Hbox`, `log_uv_lt`, `matthews`, `matthews_pow` | Matthews.lean |
| tb:lem:index (elementary half) | Fact K: `k ∣ i_ℓ ↔ k ∣ ℓ-1` and `2, 3` are `k`-th powers; `ℓ ≡ ±1 (mod 24)` ⇒ `2 ∣ i_ℓ` | `factK_general`, `factK`, `two_dvd_iEll` | FactK.lean |
| (not stated in the preprint) | `ℓ ∤ jk`: `ℓ ∣ Φ_j(2), ℓ ∣ Φ_k(3) ↔ (ord_ℓ2, ord_ℓ3) = (j,k)` | `dvd_cyclotomic_iff_orderOf`, `lemma4a` | FactK.lean |
| tb:prop:mcrit(a), finite form | `Σ_{5≤ℓ≤y+1, not DW} log ℓ ≥ 2θ'(y)-M(y)` and its steps | `B10b`, `B10b_w`, `B10_sum_le_M`, `B10_two_theta`, `mem_M_support` | B10.lean |
| tb:lem:wit(a),(b) | `ℓ ∣ G(p)` ⇒ `ord_ℓ2 = ord_ℓ3 = p`, `ℓ ≡ 1 (mod 2p)`, `ℓ ≥ 2p+1`; `gcd(G(p), G(p')) = 1` | `witness_orderOf`, `witness_dvd_sub_one`, `witness_two_mul_dvd`, `witness_ge`, `G_coprime` | Witness.lean |
| tb:lem:wit(c) (congruence) | every witness is `≡ ±1 (mod 24)` | `witness_mod24` | Witness.lean |
| tb:lem:wit(d) | `p ≡ 11 (mod 12)` (equivalently `p > 3`, `p ≡ 3 (mod 4)`) and `2p+1` prime ⇒ `2p+1 ∣ G(p)` | `sophieGermain_dvd_G` | Witness.lean |
| tb:lem:M | Minkowski for `{h ≤ R}`: area `≥ V R²`; a lattice `ℤ(d₁,0)+ℤ(c,d₂)` of index `d` contains `e ≠ 0` with `h(e) ≤ 2√(d/V)`; `N ∣ u_e-v_e` for all `e ∈ L` ⇒ `log\|N\| < c_M√d`; every witness has `log ℓ < c_M√p` | `volume_hexagon_ge`, `exists_short_vector`, `lemmaM`, `witness_log_lt_cM` | Minkowski.lean |
| tb:lem:M (all lattices of prime index) | a subgroup of `ℤ²` of prime index `p` has basis `(p,0),(c,1)` or `(1,0),(0,p)`; so it contains `e ≠ 0` with `h(e) ≤ 2√(p/V)`, and the `\|N\|` bound holds | `index_prime_classify`, `minkowski_index_prime`, `lemmaM_index_prime` | Sublattice.lean |
| tb:lem:M (pigeonhole form) | Matthews' certificate: `ℓ ∣ G(p)` ⇒ `ℓ` divides some `2^{a⁺}3^{b⁺}-2^{a⁻}3^{b⁻} ≠ 0` with `\|a\|,\|b\| ≤ ⌊√p⌋`; `ℓ < 6^{⌊√p⌋}` | `exists_small_relation`, `witness_lt_six_pow`, `witness_log_lt` | LemmaM.lean |
| tb:thm:rough | both forms, with the paper's `c_M`: no prime factor `ℓ ≡ ±1 (mod 24)` of `2^p-1` with `log ℓ < c_M√p` ⇒ `G(p) = 1`, and `E_r ⊆ good` | `E24_good_cM`, `E_good_cM`, `E_subset_E24`, `E24_good_of_bound` | Minkowski.lean, LemmaM.lean |
| tb:thm:rough (pigeonhole constant) | the same with `log 6` in place of `c_M` | `E24_good`, `E_good`, `G_eq_one_of_rough` | LemmaM.lean |
| tb:cor:mersenne | `2^p-1` prime (`p ≥ 3`) ⇒ `G(p) = 1` (Euler's criterion, `(3/M_p) = -1`) | `G_eq_one_of_mersenne_prime` | C7.lean |
| (not stated in the preprint) | `G(p) = 1 ↔ gcd(2^p-1, 3·2^j-1) = 1` for all `1 ≤ j < p`; `(3^p-1)/2` prime ⇒ `G(p) = 1` | `G_eq_one_iff_gcd`, `G_eq_one_of_half_prime` | C7.lean |
| tb:thm:Tcrit (finite core) | `p ∣ G(k(p-1))` for primes `p ≥ 5`; `T°(D) ≥ Σ_{5≤p≤D+1} ⌊D/(p-1)⌋ log p` | `dvd_G_mul_pred`, `Tcirc_ge`, `logRadG_eq_log_prod` | Tcirc.lean |
| tb:lem:hbasic(a) | a witness `ℓ` of `p` for `r ≥ 2` has `ord_ℓ2 = p`, `2p ∣ ℓ-1`, `ℓ > r`; every prime `q ≤ r` lies in `⟨2⟩`; disjointness | `IsWitness.orderOf_two`, `IsWitness.two_mul_dvd`, `IsWitness.lt`, `IsWitness.mem_powers_two`, `IsWitness.eq_of_witness` | BP.lean |
| tb:lem:hbasic(b) | `gcd(a^p-1 : 2≤a≤m) = gcd(q^p-1 : q≤m prime)`; `b_p` exists, is prime, and is the least prime `b` with prime-gcd `1`; `r < b_p ↔` `p` has a witness for `r` | `gcdUpTo_eq_gcdPrimesUpTo`, `exists_gcdUpTo_eq_one`, `bp_spec`, `bp_prime`, `bp_isLeast_prime`, `lt_bp_iff_witness` | BP.lean |
| tb:lem:hbasic(c) | `n_ℓ` is prime; `n_ℓ ≤ b_p` for every prime `ℓ`, with equality at some `ℓ ≡ 1 (mod p)` dividing `2^p-1`; `\|H_ℓ\| = p` | `nEll_prime`, `nEll_le_bp`, `exists_nEll_eq_bp`, `card_ker_pow`, `mem_ker_pow_iff` | BP.lean |
| tb:lem:hbasic(d) | `b_p ≥ 3`, and `b_p = 3 ↔ G(p) = 1` | `three_le_bp`, `bp_eq_three_iff` | BP.lean |
| tb:lem:F0 (first statement) | a witness `ℓ` of `p` for `r`, `x ≤ ℓ` ⇒ `Ψ(x,r) ≤ p`; the subgroup form `Ψ(x,r) ≤ \|H\|` | `F0`, `F0_subgroup` | F0.lean |

### Section 5: barriers

| label | statement | Lean name | file |
|---|---|---|---|
| ba:thm:sieve | `(1-1/X)#P₂(D) ≤ R(D)`; `#P₂(D) ≤ 2R(D)`; `ω(a) ≥ 2` and `a² ≤ D^{ω(a)}` (i.e. `ω ≥ 2 log a/log D`) ⇒ `a` has two prime factors with `q₁q₂ ≤ D` | `sieve_wall`, `sieve_wall_two`, `isP2_of_omega`, `key_ineq` | Sieve.lean |
| ba:thm:additive(a) | `D_c` additive on `1+M_d = 2^d` ⇒ `q^{w_q-1} ∣ c_2`; every term of `D_c(N)` is divisible by `q^{v_q(N)-1}` | `additive_a`, `pow_dvd_leibniz` | NW.lean |
| ba:thm:additive(b) | `q` odd non-Wieferich, `D_c` additive at `n = d` and `n = qd` ⇒ `q ∣ c_2` | `additive_b`, `leibniz_mod` | Additive.lean |
| ba:thm:additive(c) | additive at every `n ≥ 2` ⇒ `c_2 = 0`, `D(M_n) = 0`, and `q ∣ c_q` for odd `q` with `q ∤ w_q` | `additive_c` | Additive.lean |
| ba:prop:blind (combinatorial core) / ba:prop:fixedrank | for `m` prime: there are `1+m+⋯+m^{r-1}` lattices `Λ_x` (`m+1` for `r = 2`, `m²+m+1` for `r = 3`), each of index `m`; `ē ≠ 0` lies in exactly `1+⋯+m^{r-2}` of them (`1` for `r = 2`, `m+1` for `r = 3`); `E` meeting all `Λ_x` has `\|E\|·#ℙ^{r-2} ≥ #ℙ^{r-1}`, i.e. `\|E\| > m` | `card_points`, `card_points_orth`, `latt_index`, `G1_count`, `G1_two`, `G1_three` | G1.lean |
| ba:prop:blind / G1, converse | every subgroup of `ℤ^r` of prime index `m` is some `Λ_x`, `x ∈ ℙ^{r-1}(𝔽_m)` (all `r`, in particular `r = 2, 3`) | `exists_latt_eq` | G1.lean |
| ba:lem:inv(i)–(iv) | same relation lattice ⇒ related by an automorphism of the cyclic group; (ii) every automorphism-invariant datum depends only on the lattice, in particular the orders of the `a^{e₁}b^{e₂}`, whether they are `k`-th powers, and `\|⟨a,b⟩\|`; subgroups of a finite cyclic group are determined by their order; every `Λ = ker(e ↦ e₁α+e₂β ∈ ℤ/m)` with `m ∣ ℓ-1` is realised in `𝔽_ℓ^×` | `inv_lemma`, `inv_invariant`, `inv_orderOf_kthPower`, `subgroup_eq_of_card_eq`, `realisation` | Inv.lean |

### Other formalized statements (ported from earlier notes, not in the preprint)

| statement | Lean names | file |
|---|---|---|
| Lemma `lem:opt` (optimisation) | `lem_opt`, `lem_opt_floor`, `lem_opt_general`, `opt_on_line`, `thetaStar_ge`, `Xi_scale`, `lem_opt_floor_delta` | Opt.lean |
| exponent bookkeeping, `lem:HB2` | `coeff_gt`, `theta1_mem`, `theta2_mem`, `theta2_ge`, `theta_order`, `theta2_add_lt`, `exp_case1/2`, `exp_case2'`, `rpow_case1/2`, `exists_delta_eps`, `exists_delta_eps'`, `exists_delta_eps_Q`, `hb2_*` | Bookkeeping.lean |
| primitive coordinates, root height | `coords_coprime`, `coords_gcd_eq_one`, `root_bound_snd`, `root_bound`, `root_bound_of_coeff_le` | Arith.lean |

## Differences from the paper

- **nw:thm:sdc2(d).** `C2d_min_norm` takes `gcd(n, 2p) = 1` as a hypothesis.
  - The wrapper `sdc2d` has exactly the preprint's hypotheses: `n` odd, `M_n = pq` with primes `p < q`, and
    `q > np²(n+2p)`. It derives `p ∤ n` from `lte`, since otherwise `p² ∣ M_n`.
  - The uniqueness clause "attained only by `±ψ*`" is `C2d_unique` / `sdc2d_unique`.
- **tb:lem:M.**
  - **Lattices of prime index.** These are covered in full: `index_prime_classify` finds a triangular basis, and
    `minkowski_index_prime` and `lemmaM_index_prime` give the bound.
  - **Arbitrary index `d`.** `lemmaM` takes the lattice in triangular form `ℤ(d₁,0)+ℤ(c,d₂)`, with `d = d₁d₂`.
    Every finite-index sublattice of `ℤ²` has such a basis (Hermite normal form), but that step is not formalized.
  - **The area.** Only the bound `vol{h ≤ R} ≥ V R²` is proved, which is the direction Minkowski needs.
  - **The witness application.** It uses `Λ_ℓ = ℤ(p,0)+ℤ(-γ,1)`, where `3 ≡ 2^γ`.
- **tb:thm:rough and the sets `E`, `E₂₄`.** These are defined for a general constant `c` (`E c`, `E24 c`).
  - The paper's statement is the instance `c = c_M` (`E24_good_cM`, `E_good_cM`).
  - `E24_good` and `E_good` give the weaker version for `c ≥ log 6`, which needs only the pigeonhole.
  - Witnesses are defined as primes `ℓ ∣ G(p)`. `tb:lem:wit(a)` is used only in that form, without `d_ℓ` or `K_m`.
- **tb:lem:hbasic.**
  - **The `b_p` notation.** `bp p` is the least `m ≥ 2` with `gcd(a^p-1 : 2≤a≤m) = 1`, which is Erdős's `h(p)`
    because the value at `m = 2` is `2^p-1 > 1`.
  - **The subgroup `H_ℓ`.** In the paper, `H_ℓ` is the subgroup of order `p`. The Lean version takes
    `H_ℓ = ker(x ↦ x^p)`; `card_ker_pow` shows it has order `p` when `p ∣ ℓ-1`.
  - **`n_ℓ`.** In the Lean version, `n_ℓ` is the least `n ≥ 1` with `n^p ≢ 1`.
  - **Part (c).** `nEll_le_bp` holds for every prime `ℓ`, which is stronger than the paper's statement.
  - **Not formalized.** The quadratic-non-residue clause of (d), and "`k_ℓ` even, `H_ℓ` ⊆ squares" in (a).
- **ar:thm:mt.** `A_m, B_m` are `Aseq 2 (m-1)`, `Bseq p 2 (m-1)` (orbit indexed from 0).
  - The integer `δ(a) = (a-a^p)/p` stands in for Buium's derivation on `ℤ_p`.
  - The critical case (b) is stated as `s_{i+1+j} ≡ f^j(z) (mod p²)` for any `z` with `4z ≡ 3 (mod p²)`, i.e.
    `s_m ≡ c_k (mod p²)`. The normalisation `C_k = 2^{2^k}c_k` is not formalized.
- **ar:thm:fq.** The valuations are stated with `multiplicity` on `ℤ`.
- **ar:thm:residues.** The second statement of (iii) (`≥ log₂ log x - O(1)` primes) uses the growth of `s_n` and is
  not formalized; the first statement is `dichotomy_count`.
- **ar:thm:sse.** Only (a); (b) is only sketched in the paper.
- **nw:thm:omega4, omega6.** `NW(x)` (`NWcount`) counts the odd primes `p ≤ x` with `w_p = 1`.
- **nw:lem:cyc.**
  - `Φ_n(2)` is `Phi2 n = (cyclotomic n ℤ).eval 2`.
  - The paper says `r = P(n)` exactly when `n = P(n)^a ord_{P(n)}(2)`. The Lean version: the only prime `p ∣ n`
    that can divide `Φ_n(2)` is the largest prime factor of `n`, with `n = ord_p(2) p^a` and `v_p = 1`
    (`nonprimitive_part`, `cyc_valuation_eqa`).
- **nw:thm:MSslack.** `Q(M_n)` is `M_n / rad M_n` with `rad N = ∏_{p∣N} p`. Part (c) (Bézout construction with
  `|e_n| < 3g_n/2`) is not formalized.
- **tb:lem:matthews.** The bound is proved for `M(y) = Σ w_ℓ log ℓ` (B10.lean).
  - The intermediate `W(y)` (weights `k_ℓ` from `d(ℓ^k)`) is not defined, so `M(y) ≤ W(y)` and the bound for `W(y)`
    itself are not formalized.
  - The asymptotic `(log 6 + o(1)) y^{3/2}` is not formalized.
- **ba:thm:additive(c).** The last sentence (`D(N) = N·h(N)` with `h` completely additive) is not formalized.
- **ba:thm:sieve.** `g` needs to be multiplicative only on products of two distinct primes. The `ω` condition is
  stated as `a² ≤ D^{ω(a)}`, to avoid logarithms.
- **ba:prop:blind / ba:prop:fixedrank.**
  - **What is formalized.** The double count over the lattices `Λ_x`, `x ∈ ℙ^{r-1}(𝔽_m)`.
  - **Converse.** Every index-`m` sublattice of `ℤ^r` is a `Λ_x` (`exists_latt_eq`, all `r`).
  - **Not formalized.** The sup-norm integral bound and the final `y^{3/2}` estimate.
- **ba:lem:inv.**
  - **(i)** is proved for any finite cyclic group.
  - **(ii)** is `inv_invariant` (any automorphism-invariant function), with the instances
    `inv_orderOf_kthPower`; the character-multiset and character-sum instances are not spelled out.
  - **(iv)** is stated for the lattices `{e : e₁α+e₂β = 0 in ℤ/m}`, which are exactly the lattices with cyclic
    quotient of order dividing `m`.

## Not formalized

| label | reason |
|---|---|
| ar:thm:sse(b) | Only sketched in the paper ("we omit the details"). |
| nw:thm:chain (count `2^ω-1-2ω`) | Needs nw:lem:res (`Φ_n(2) ≡ 3 (mod 4)` for squarefree `n > 1`, via the coefficient `-μ(n)` of `x` in `Φ_n`, which Mathlib does not provide) and the argument that the primitive part is then not a square. |
| nw:lem:defect | Needs `R(n)`, `E(M_n)`, the gcd computation of nw:lem:powerful at primes with `p ∣ v_p(M_n)`, and nw:lem:forced(b). Not done. |
| nw:thm:MSslack(c), nw:cor:MSslack | The Bézout construction of weights, and `g_n/G_n ≤ n^{1.8√n}` (a prime-sum estimate). Not done. |
| nw:lem:powerful (size part) | `log E(M_n) < 2√n` uses a prime-sum estimate. |
| tb:lem:matthews (`W(y)`, asymptotic form) | See "Differences from the paper". |
| ba:prop:blind (analytic part) | The bound `Σ‖e‖_∞ ≥ N^{3/2}/3-N/2` for `N` distinct vectors, and the prime count `\|P_y\| ~ y/(2 log y)` (PNT). |
| tb:lem:F0(a),(b); tb:thm:Tcrit; tb:prop:mcrit(b),(c); ar:thm:ms | Use (KP) (smooth-number counts), Mertens' theorem or the PNT. |
| tb:lem:index (splitting, degree, density) | Dedekind–Kummer and Chebotarev. |
| analytic inputs | The large sieve, the quadratic large sieve (HB), Burgess, GRH (Bach, LLS), the PNT, Mertens, Konyagin–Pomerance (KP), Garcia–Voloch/Mattarei, Baker and linear forms in logarithms, Bombieri–Vinogradov, Chebotarev: **out of scope** by design. So are all statements that depend on them, and all computer-assisted and conditional statements. |
