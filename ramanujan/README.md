# Modularity of four generalized Nahm sums of types C₃ and B₃, and further notes on Ramanujan's q-series

Preprint, LaTeX source, Lean 4 formalization, and verification scripts.

| Path | Contents |
|---|---|
| `preprint.pdf` | Preprint |
| `preprint/` | LaTeX source (main file `preprint.tex`, section files, bibliography `refs.bib`) |
| `lean/` | Lean 4 + Mathlib formalization (Lake project, library `RamanujanLean`; all `.lean` files flat in `lean/`) |
| `scripts/` | Python scripts that check every identity numerically and produce the data tables (see `scripts/README.md`) |

## Results

Sun and Wang (arXiv:2604.00847) attach a generalized Nahm sum to each pair of Dynkin diagrams and conjecture it is modular. Of the rank ≤ 3 pairs they list seven as open. Shi–Wang and Xia settled three. This work settles the remaining four. Throughout, p = q^{1/2}, φ(q) = Σ_{m∈ℤ} q^{m²}, Ψ(q) = Σ_{m∈ℤ} q^{m²+m} and Θ_a(P) = (P^a, P^{9−a}, P⁹; P⁹)_∞.

- **Theorem A, (C₃,A₁)** (proved; formally verified):
  f = (−p;p)²_∞/(−p⁸;p⁸)_∞ + 4p(−p²;p²)³_∞(−p⁴;p⁴)_∞(−p⁸;p⁸)_∞, so q^{−1/8}f is a sum of two eta quotients.
- **Theorem B, (B₃,A₁)** (proved; formally verified): a sum of two products in p, so q^{−5/32}f is modular. Two companions with non-zero linear term are also proved and formally verified, among them f = 4(−q;q)³_∞.
- **Theorem C, (C₃,T₁)** (proved; formally verified, except the single-product collapse in the last item). For the four linear terms predicted by Sun–Wang duality,
  `(q;q)_∞ f_b = q^s(−q;q²)³_∞Θ_a(q⁴) + 2q^{s′}(−q²;q²)³_∞Θ_{a′}(−q)`, with explicit (a, s, s′).
  - B = 0 gives the modularity of q^{−1/9}f₀.
  - b = (0,−1,2) collapses to the single product 3(q³;q³)²_∞(q⁶;q⁶)_∞/((q;q)²_∞(q²;q²)_∞).
- **Theorem D, (B₃,T₁)** (proved; formally verified). f₀(q) is the even part of (−p;p²)³_∞Θ₄(p)/(p⁴;p⁴)_∞, so q^{−5/36}f₀ is modular.
  - b = (0,0,1) is the even part of the same product with Θ₁.
  - b = (2,−2,1) is p^{−1} times the odd part of the product with Θ₂.
  - f_{(−2,2,−1)} − f_{(2,−2,1)} is p^{−1} times the odd part of the product with Θ₃.
- **Result E** (numerically verified to 38 digits). The four (C₃,T₁) functions and the 2-dissection halves of the four (B₃,T₁) functions at τ/2 span a 12-dimensional irreducible representation of SL₂(ℤ), with S = S₃⊗S₉ and T = T₃⊗T₉. The same holds with C₃ and B₃ exchanged.
  - This explains why each family's effective central charge is half the central charge of the other.
  - We conjecture the same picture for all ranks.
- **Exact asymptotics** (proved, all ranks r ≥ 2): c_eff(C_r,A₁) = r(2r−1)/(2(r+1)) and c_eff(B_r,A₁) = r/2, via the dilogarithm identities of Kirillov and of Abel–Landen.
- **The Rogers–Ramanujan continued fraction.**
  - Proved: Campbell's conjectured value R⁵(e^{−π√(16/15)}) = √(a²+1) − a.
  - Computed: exact minimal polynomials of R(e^{−π√r}) for 87 values of r.
  - Proved: a lemma explaining their degrees through the splitting of 5 in ℚ(√D).
- **Ramanujan's congruences** (formally verified): 5 ∣ p(5n+4) and 7 ∣ p(7n+5), via a formal proof of Jacobi's identity for (q;q)³_∞.

## Formalized results

All results below depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide` and no new axiom. `lean/Axioms.lean` prints the axioms of all 106 listed theorems; run `lake env lean Axioms.lean` in `lean/`. Theorems are in the namespace `Ramanujan.QSeries`, except the congruences and Jacobi's identity, which are in `Ramanujan`.

File paths are relative to `lean/`.

| Paper statement | Lean name | File |
|---|---|---|
| 5 ∣ p(5n+4), 7 ∣ p(7n+5) | `ramanujan_congr_five`, `ramanujan_congr_seven` | `Congruence5.lean`, `Congruence7.lean` |
| Jacobi's identity for (q;q)³_∞ | `pentagonalSeries_pow_three`, `WithPiTopology.hasProd_one_sub_X_pow_pow_three` | `Jacobi.lean` |
| **Theorem A** | `nahm_C3A1`, `nahm_C3A1_cleared` | `NahmC3A1.lean` |
| **Theorem B** | `nahm_B3A1` | `NahmB3A1.lean` |
| The two proved A₁ companions | `nahm_C3A1_F2`, `nahm_B3A1_F2` | `NahmF2.lean` |
| Andrews' q-Bailey and q-Gauss sums (arbitrary parameter) | `andrewsBailey`, `andrewsGauss` | `Andrews.lean` |
| Bailey pairs, Bailey lemma, chain step, the a = 1 → a = q shift | `IsBaileyPair`, `bailey_lemma`, `baileyPair_chain`, `baileyPair_shift` | `Bailey.lean` |
| Lemmas A–C (twisted pairs) | `baileyPair_B`, `baileyPairTw_C`, `baileyPairTw_chain` | `BaileyLemmas.lean` |
| Cauchy/Durfee identity, general-c Durfee step | `durfee`, `durfee_general`, `durfeeC_general` | `Bailey.lean`, `Durfee.lean`, `DurfeeC.lean` |
| Jacobi triple product | `jacobiTripleProduct` | `TripleProduct.lean` |
| q-Chu–Vandermonde | `qChuVandermonde` | `QCV.lean` |
| Terminating very-well-poised ₆φ₅ sums | `sixPhiFive_one`, `sixPhiFive_t` | `BasePairs.lean`, `PairP3.lean` |
| Base Bailey pairs P1–P3 | `pairP1`, `pairP2`, `pairP3` | `PairP1.lean`, `PairP2.lean`, `PairP3.lean` |
| **Theorem D**, B = 0 | `b3t1_B0` | `B3T1.lean` |
| Theorem D, b = (0,0,1), (2,−2,1), fourth function | `b3t1_N1`, `b3t1_N2`, `b3t1_N3`, `b3t1_N3m` | `B3T1N1.lean`, `B3T1N2.lean`, `B3T1N3.lean` |
| **Theorem C**, B = 0 | `c3t1_B0`, `c3t1_B0_phiPsi` | `C3T1.lean` |
| Theorem C, b = (−1,1,0), (1,−1,2), (0,−1,2) (two-term form) | `c3t1_B2`, `c3t1_a1`, `c3t1_a3` | `C3T1B2.lean`, `C3T1A1.lean`, `C3T1A3.lean` |

Proved in the paper only:
- the collapse of the two-term (C₃,T₁) formula for b = (0,−1,2) to a single product, which uses an η-quotient identity on Γ₀(12);
- the eta-quotient forms and the modularity corollaries;
- the asymptotics and the continued-fraction results.

Result E is numerical.
