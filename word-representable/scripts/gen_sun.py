import itertools
exec(open('sunclauses.py').read().split("print(len(tris)")[0])
N={("p","t"):"npt",("p","q"):"npq",("p","w"):"npw",("q","s"):"nqs",("q","w"):"nqw",("w","m"):"nwm"}
def lit(u,v):
    for i,(a,b) in enumerate(E):
        if (a,b)==(u,v): return f"b{i} = true", f"e{i}.2"
        if (b,a)==(u,v): return f"b{i} = false", f"f{i}.2"
def nonadj(x,y):
    if (x,y) in N: return f"hS.{N[(x,y)]}"
    if (y,x) in N: return f"(fun h' => hS.{N[(y,x)]} h'.symm)"
clauses=[];proofs=[]
for a,b,c in cyc:
    ls=[lit(a,b),lit(b,c),lit(c,a)]
    clauses.append("¬ ("+" ∧ ".join(l[0] for l in ls)+")")
    proofs.append(f"fun ⟨h1, h2, h3⟩ => hst.no_cycle3 ({ls[0][1]} h1) ({ls[1][1]} h2) ({ls[2][1]} h3)")
for a,b,c,d in sc:
    ls=[lit(a,b),lit(b,c),lit(c,d),lit(a,d)]
    clauses.append("¬ ("+" ∧ ".join(l[0] for l in ls)+")")
    if (a,c) not in adj: n=f"(fun h => {nonadj(a,c)} h.1)"
    else: n=f"(fun h => {nonadj(b,d)} h.2)"
    proofs.append(f"fun ⟨h1, h2, h3, h4⟩ => hst.no_shortcut4 hD {n} ({ls[0][1]} h1) ({ls[1][1]} h2) ({ls[2][1]} h3) ({ls[3][1]} h4)")
hexa="spmqtw"
arcs=[(hexa[i],hexa[(i+1)%6]) for i in range(6)]
terms=[];rws=[]
for u,v in arcs:
    l=lit(u,v)
    i=l[0].split()[0]
    if l[0].endswith("true"): terms.append(f"(if {i} then 1 else -1)"); rws.append(f"arcSign_of_iff_true e{i[1:]}")
    else: terms.append(f"(if {i} then -1 else 1)"); rws.append(f"arcSign_of_iff_false f{i[1:]}")
expr="("+" + ".join(terms)+" : ℤ)"
bs=" ".join(f"b{i}" for i in range(9))
out=[]
out.append(f"private theorem sun_bool : ∀ {bs} : Bool,")
for c in clauses: out.append(f"    {c} →")
out.append(f"    {expr} = 2 ∨ {expr} = -2 := by")
out.append(f"  intro {bs}")
out.append("  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> cases b8 <;> simp")
out.append("")
out.append("""/-- **Lemma 2 (3-sun).** In every semi-transitive orientation of a graph containing an
induced 3-sun (central triangle `s m t`, tips `p` over `sm`, `q` over `mt`, `w` over
`ts`), the hexagon `s p m q t w` has circulation `2` or `-2`. -/
theorem walkCirc_threeSun (hD : IsOrientation G D) (hst : IsSemiTransitive D)
    {s m t p q w : V} (hS : IsThreeSun G s m t p q w) :
    walkCirc D [s, p, m, q, t, w] = 2 ∨ walkCirc D [s, p, m, q, t, w] = -2 := by""")
fields={("s","m"):"sm",("m","t"):"mt",("t","s"):"ts",("p","s"):"ps",("p","m"):"pm",("q","m"):"qm",("q","t"):"qt",("w","t"):"wt",("w","s"):"ws"}
for i,e in enumerate(E):
    out.append(f"  obtain ⟨b{i}, e{i}, f{i}⟩ := hD.exists_bool hS.{fields[e]}")
out.append("  rw [walkCirc_six, "+", ".join(rws)+"]")
out.append(f"  exact sun_bool {bs}")
for p in proofs: out.append(f"    ({p})")
open('sun_body.lean','w').write("\n".join(out)+"\n")
