import json, sys
t=json.load(open(sys.argv[1]))
out=["| r | D | h(D) | deg x | deg R⁵ | deg R | min. poly of x = (η(τ)/η(5τ))⁶, τ = i√r/2 (shown when deg x ≤ 6) |","|---|---|---|---|---|---|---|"]
for x in t:
    mp=x.get('minpoly_x','')
    show=mp if x['deg_x']<=6 else ''
    out.append(f"| {x['r']} | {x['D']} | {x['h']} | {x['deg_x']} | {x['deg_R5']} | {x['deg_R']} | `{show}` |" if show else f"| {x['r']} | {x['D']} | {x['h']} | {x['deg_x']} | {x['deg_R5']} | {x['deg_R']} | |")
print("\n".join(out))
