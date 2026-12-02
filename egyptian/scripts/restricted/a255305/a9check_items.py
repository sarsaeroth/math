# a9check_items.py -- independent item generator (own sieve, no sympy, no bk.py).
# Writes all squarefree numbers with exactly k prime factors that are <= L (optionally odd only),
# ascending, one per line.   usage: python3 a9check_items.py k L {all|odd} outfile
import sys
def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b'\x00\x00'
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(range(i*i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]
def items(k, L, odd):
    P = [p for p in primes_upto(max(100, L // 3 ** (k - 1) + 1 if odd else L // 2 ** (k - 1) + 1)) if not (odd and p == 2)]
    out = []
    # iterative DFS: stack of (next prime index, product, primes still to choose)
    st = [(0, 1, k)]
    while st:
        i, m, r = st.pop()
        if r == 0: out.append(m); continue
        while i < len(P):
            # minimal completion: m * P[i] * P[i+1] * ... (r primes)
            if i + r > len(P): break
            t = m
            for j in range(i, i + r): t *= P[j]
            if t > L: break
            st.append((i + 1, m * P[i], r - 1))
            i += 1
    out.sort(); return out
if __name__ == "__main__":
    k, L, mode, fn = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
    it = items(k, L, mode == "odd")
    assert len(set(it)) == len(it)
    open(fn, "w").write("\n".join(map(str, it)) + "\n")
    print(k, L, mode, len(it), it[:3], it[-1])
