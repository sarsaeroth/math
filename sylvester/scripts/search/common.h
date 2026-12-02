/* Shared helpers: 64-bit Montgomery arithmetic (odd p < 2^63),
 * slow 128-bit mulmod (modulus < 2^127), segmented sieve. */
#ifndef SYL_COMMON_H
#define SYL_COMMON_H
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <math.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;
typedef uint32_t u32;

/* ---------- Montgomery, R = 2^64 ---------- */
typedef struct { u64 p, pinv, one, two; } mont_t; /* pinv = -p^{-1} mod 2^64 */

static inline u64 mont_redc(u128 T, u64 p, u64 pinv) {
    u64 m = (u64)T * pinv;
    u64 t = (u64)((T + (u128)m * p) >> 64);
    return t >= p ? t - p : t;
}
static inline mont_t mont_init(u64 p) {
    mont_t M; M.p = p;
    u64 inv = p;                       /* Newton: inv = p^{-1} mod 2^64 */
    for (int i = 0; i < 6; i++) inv *= 2 - p * inv;
    M.pinv = (u64)0 - inv;
    M.one = ((u64)0 - p) % p;          /* 2^64 mod p */
    M.two = (u64)(((u128)M.one * 2) % p);
    return M;
}
/* one Sylvester step x -> x^2 - x + 1 in Montgomery form */
static inline u64 mont_step(u64 x, u64 p, u64 pinv, u64 one) {
    u64 y = mont_redc((u128)x * x, p, pinv);
    y = (y >= x) ? y - x : y + p - x;
    y += one; if (y >= p) y -= p;
    return y;
}

/* ---------- slow exact arithmetic mod m < 2^127 ---------- */
static inline u128 addmod128(u128 a, u128 b, u128 m) { /* a,b < m < 2^127 */
    u128 s = a + b; return s >= m ? s - m : s;
}
static u128 mulmod128(u128 a, u128 b, u128 m) {
    u128 r = 0; a %= m; b %= m;
    while (b) { if (b & 1) r = addmod128(r, a, m); a = addmod128(a, a, m); b >>= 1; }
    return r;
}
/* s_n mod m, s_1 = 2 */
static u128 syl_mod128(int n, u128 m) {
    u128 x = 2 % m;
    for (int i = 1; i < n; i++) {
        u128 y = mulmod128(x, x, m);
        y = (y >= x) ? y - x : y + m - x;
        y = addmod128(y, 1 % m, m);
        x = y;
    }
    return x;
}
static void print_u128(FILE *f, u128 v) {
    char buf[64]; int i = 63; buf[i] = 0;
    if (v == 0) { fputc('0', f); return; }
    while (v) { buf[--i] = '0' + (int)(v % 10); v /= 10; }
    fputs(buf + i, f);
}

/* ---------- base primes by simple sieve ---------- */
static u32 *base_primes(u64 lim, size_t *cnt) {
    char *c = calloc(lim + 1, 1);
    size_t n = 0, cap = 1024; u32 *P = malloc(cap * sizeof(u32));
    for (u64 i = 2; i <= lim; i++) {
        if (c[i]) continue;
        if (n == cap) { cap *= 2; P = realloc(P, cap * sizeof(u32)); }
        P[n++] = (u32)i;
        for (u64 j = i * i; j <= lim; j += i) c[j] = 1;
    }
    free(c); *cnt = n; return P;
}

/* Sieve odd numbers in [lo, hi) (lo even or odd; result lists odd primes
 * >= 3 in range).  bits: workspace of (hi-lo)/2+1 bytes. Returns count. */
static size_t seg_sieve(u64 lo, u64 hi, const u32 *bp, size_t nbp,
                        unsigned char *mark, u64 *out) {
    if (lo < 3) lo = 3;
    if (!(lo & 1)) lo++;
    if (lo >= hi) return 0;
    u64 len = (hi - lo + 1) / 2;       /* odd numbers lo, lo+2, ... < hi */
    memset(mark, 0, len);
    for (size_t i = 1; i < nbp; i++) { /* skip 2 */
        u64 q = bp[i];
        if (q * q >= hi) break;
        u64 s = q * q;
        if (s < lo) { s = ((lo + q - 1) / q) * q; if (!(s & 1)) s += q; }
        for (u64 j = (s - lo) / 2; j < len; j += q) mark[j] = 1;
    }
    size_t k = 0;
    for (u64 j = 0; j < len; j++) if (!mark[j]) out[k++] = lo + 2 * j;
    return k;
}

/* Cache-blocked bit sieve of odd numbers in [lo, hi), lo,hi even-aligned
 * internally.  Returns odd primes >= 3 in [lo,hi) in out (ascending).
 * nxt: workspace of nbp u64.  bits: workspace of BLK/64 u64 words. */
#define BLK_ODDS (1u << 20)   /* 2^20 odd numbers = 128 KiB bitmap per block */
static size_t seg_sieve2(u64 lo, u64 hi, const u32 *bp, size_t nbp,
                         u64 *nxt, u64 *bits, u64 *out) {
    if (lo < 3) lo = 3;
    if (!(lo & 1)) lo++;
    if (lo >= hi) return 0;
    u64 len = (hi - lo + 1) / 2;       /* index j <-> lo + 2j */
    size_t np = 0;
    for (size_t i = 1; i < nbp; i++) {
        u64 q = bp[i];
        if (q * q >= hi) break;
        u64 s = q * q;
        if (s < lo) { s = ((lo + q - 1) / q) * q; if (!(s & 1)) s += q; }
        nxt[i] = (s - lo) / 2;
        np = i + 1;
    }
    size_t k = 0;
    for (u64 b0 = 0; b0 < len; b0 += BLK_ODDS) {
        u64 b1 = b0 + BLK_ODDS; if (b1 > len) b1 = len;
        u64 bl = b1 - b0, nw = (bl + 63) / 64;
        memset(bits, 0, nw * 8);
        for (size_t i = 1; i < np; i++) {
            u64 q = bp[i], j = nxt[i];
            for (; j < b1; j += q) { u64 r = j - b0; bits[r >> 6] |= 1ULL << (r & 63); }
            nxt[i] = j;
        }
        if (bl & 63) bits[nw - 1] |= ~0ULL << (bl & 63);
        for (u64 w = 0; w < nw; w++) {
            u64 v = ~bits[w];
            while (v) { int t = __builtin_ctzll(v); out[k++] = lo + 2 * (b0 + w * 64 + t); v &= v - 1; }
        }
    }
    return k;
}
#endif
