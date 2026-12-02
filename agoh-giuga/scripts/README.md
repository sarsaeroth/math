# Scripts

Each script tests specific identities or finite claims used in the preprint. They run on random instances or finite ranges, and none of them is a search on an asymptotic question. Requirements: Python 3 with `sympy` and `numpy`. `ff_strong_giuga_additive.py` also needs `cypari2`.

| Script | What it checks |
|---|---|
| `check_r_identities.py` | Lemma 2.9: r(d)/d ≡ Σ_{q\|d} (d/q)^{−2}/q mod 1. The prime-split form behind Lemma 3.1. Lemma 2.8 on all splittings of known Giuga numbers. The Fourier-coefficient bound used in the completion step. |
| `check_preprint_identities.py` | Lemma 3.1, the large-prime parametrisation a·(y + f r(f)) ≡ −1 (mod f²). Lemma 6.3(a). |
| `check_qvdc.py` | The local claims in the proof of Lemma 4.1 (q-van der Corput). |
| `check_cluster_phase.py` | Proposition 5.1: the two-prime phase, including that the earlier variant with s² fails. The complete-sum bounds behind Lemmas 5.2–5.3. |
| `check_lehmer.py` | Section 6: the phase and CRT formulas, the j-equivalence (Lemma 6.3) by brute force, the Kloosterman product formula and Weil–Estermann bound (Lemma 6.5), the reduction n = d·r_L(d), and the per-f bounds of Lemma 6.6. |
| `check_conjecture_L.py` | Lemma 7.1 (consecutive divisors), exhaustively for n ≤ 2·10⁴ and on the known Giuga numbers. The prefix inequalities of Lemma 10.2. |
| `check_cluster3.py` | The three-prime phase identities of Section 10: e₂ as a determinant, and the inverse of e₃ modulo e₂. |
| `three_divides.py` | Remark 8.5: a counterexample divisible by 3 has more than 72,226,056 prime factors. |
| `lean_mirror_m.py` | A Python mirror of the Lean search in `Omega14.lean`, used to size the `decide +kernel` computations. |
| `ff_strong_giuga_additive.py` | Theorem 9.3: T^{p²} − T^p + T splits and is Giuga and Korselt over F_{p^m} with 6 \| m, and it does not split for smaller m. |
