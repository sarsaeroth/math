# Exact mirror of the Lean `search left P M A last` (M = m*P carried as state).
from math import gcd
def run(k, m):
    st = {"nodes": 0, "iters": 0, "sols": []}
    def search(left, P, M, A, last, path):
        st["nodes"] += 1
        if not A < M: return
        c = M - A
        if left == 1:
            if (P - 1) % c == 0 and last < (P - 1) // c and ((P - 1) // c) % 2 == 1:
                st["sols"].append(path + [(P - 1) // c])
            return
        lo = max(last + 1, P // c + 1); hi = (left * P - 1) // c
        st["iters"] += max(0, hi + 1 - lo)
        for q in range(lo, hi + 1):
            if q % 2 == 1 and gcd(q, P) == 1:
                search(left - 1, P * q, M * q, A * q + P, q, path + [q])
    search(k, 1, m, 0, 1, [])
    return st
for k, m in [(2,1),(6,1),(10,1),(7,2),(11,2),(12,3),(13,4)]:
    s = run(k, m); print(k, m, s["nodes"], s["iters"], s["sols"])
# sanity: allow even (drop parity) -> should find 2*3*... even Giuga numbers? (parity filter is in code; test variant)
