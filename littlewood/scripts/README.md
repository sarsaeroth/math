# Scripts

`mahler.c` produces the finite certificates of Remark 4.3 ("certificates") in the preprint.

The series it treats are those of Mahler type, `Θ(t) = Θ(t^b) + A/B` over `F_q`, for `q` prime or `q ∈ {4, 8, 16, 32, 64}`.

Badziahin's dichotomy (preprint §2.2) gives a threshold `D₀ = (2 deg B − v_t(B))/(b−1)`. Either of the following proves that `Θ` satisfies the t-adic Littlewood conjecture:
- one partial quotient of degree greater than `D₀`, in one shift `{t^m Θ}`;
- equivalently, a Berlekamp–Massey jump above `D₀`, or a pending gap `k + 1 − 2L > D₀`.

The program runs an incremental Berlekamp–Massey over all shifts at once and stops at the first certificate.

```sh
gcc -O2 -o mahler mahler.c
./mahler q b dmin dmax N [maxprint]              # all coprime (A, B), monic B, dmin ≤ deg B ≤ dmax
./mahler q b 0 0 N  B_0 … B_d / A_0 … A_{d−1}    # one series (coefficients low to high)
```

A series reported as `survivor` is unresolved up to length `N`. It is **not** a counterexample.
