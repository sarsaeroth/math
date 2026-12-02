# Emit the per-case part of CertBridge.lean (EnumerationB instances, Lew, unconditional theorems).
import sys
import os
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.environ.get("CERT_DATA", HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'checks'))
from common import g as gk
CASES = [  # name, k, t, targets(pairs), f1
 ('B34',3,4,{6:10,7:15,8:21},9), ('B46',4,6,{8:17,9:26,10:36},14), ('B47',4,7,{10:29,11:39,12:50},22),
 ('B57',5,7,{9:27},11), ('B58',5,8,{10:26,11:39,12:55},14), ('B68',6,8,{10:38},11),
 ('B69',6,9,{11:37,12:57},13), ('B710',7,10,{12:51},13)]
ANALYTIC = {(4,5):'B_4_5',(5,6):'B_5_6',(6,7):'B_6_7',(7,8):'B_7_8',(7,9):'B_7_9'}
def main(done):
    L=['\n/-! ### The eight computer-assisted cases of Theorem B(d) -/\n']
    avail = dict(ANALYTIC)
    for nm,k,t,tg,f1 in CASES:
        if nm not in done: continue
        g=gk(t,k); K=g-t
        fs=sorted(tg)
        L.append(f'def enum{nm} (f : ℕ) : Bool := ' + ' || '.join(f'Nat.beq f {f}' for f in fs))
        L.append(f'def emin{nm} (f : ℕ) : ℕ := ' + ''.join(f'if f = {f} then {tg[f]} else ' for f in fs[:-1]) + str(tg[fs[-1]]))
        others=[ANALYTIC.get((k,a)) or (f'enumB_{k}_{a}' if (k,a) in [(x[1],x[2]) for x in CASES] else None) for a in range(k+1,t)]
        tac = ' | '.join(f'exact {o} V 𝓕 h𝓕' for o in others if o)
        hl = (f'    rcases Nat.lt_or_ge a ({k} + 1) with h | h\n    · exact B_le_k h𝓕 (by norm_num) (by omega)\n'
              + (f'    · interval_cases a <;> first | {tac}\n' if tac else '    · omega\n'))
        # hcert
        alts=[]
        for i,f in enumerate(fs):
            core=f'⟨h, by simpa [h, emin{nm}] using hE⟩'
            pre=''.join('Or.inr (' for _ in range(i))
            post=''.join(')' for _ in range(i))
            last = (i==len(fs)-1)
            alts.append((f, pre + (core if last else f'Or.inl {core}') + post))
        hf = ' ∨ '.join(f'#𝓕 = {f}' for f in fs)
        rc = ' | '.join('h' for _ in fs)
        cert_cases='\n'.join(f'      · exact {a}' for f,a in alts)
        if len(fs)==1:
            cert_cases=f'      exact ⟨h, by simpa [h, emin{nm}] using hE⟩'
        tail = ('tail_34' if nm=='B34' else
                f'(tail_plain {k} {t} {g} {K} 1 {f1} (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))')
        L.append(f'''theorem enumB_{k}_{t} : EnumerationB {k} {t} :=
  B_of_enum {k} {t} {g} {K} 1 {f1} (by norm_num) (by decide) rfl enum{nm} emin{nm}
  (fun a ha V _ _ 𝓕 h𝓕 => by
{hl}  )
  (fun V _ _ 𝓕 hrc he hE => by
    intro ht
    have hf : {hf} := by
      simp only [enum{nm}, Bool.or_eq_true, Nat.beq_eq] at he; omega
    have hc := Cert.{'certM_' if nm in ('B47','B58','B69','B710') else 'cert_'}{nm} 𝓕 hrc (by
      {'rcases hf with ' + rc if len(fs)>1 else 'have h := hf'}
{cert_cases}) ht
    have hg : Cascade.g {k} {t} = {g} := by decide
    simp only [St, hg]; push_cast; push_cast at hc; linarith)
  (by decide +kernel)
  {tail}
''')
    allc = all(nm in done for nm,*_ in CASES)
    if allc:
        L.append('''/-- **Table `tab:T`, unconditional**: Conjecture B for `t ≤ T(k)`, `3 ≤ k ≤ 15`. -/
theorem B_table_full {k t : ℕ} (hk3 : 3 ≤ k) (hk : k ≤ 15) (ht : t ≤ Ttab k) :
    ∀ (V : Type) [Fintype V] [LinearOrder V] (𝓕 : Finset (Finset V)),
      (∀ F ∈ 𝓕, #F = k) → BAt 𝓕 k t :=
  B_table ⟨enumB_3_4, enumB_4_6, enumB_4_7, enumB_5_7, enumB_5_8, enumB_6_8, enumB_6_9, enumB_7_10⟩
    hk3 hk ht
''')
    L.append('''/-! ### Lew's conjecture, small cases and Theorem `thm:lewcases` (i) -/

theorem lewSmallCheck_3_5 : LewSmallCheck 3 5 := by
  intro V _ _ Y hY _ _ hf
  refine lew_small_of_rc (k := 3) (fmax := 5) (by norm_num) (fun V _ _ X hX hXf => ?_) V Y hY hf
  intro hu
  have := Cert.cert_L3 X hX hXf hu
  show St X 2 hu ≤ _
  unfold St
  norm_num at this ⊢
  linarith

theorem lewSmallCheck_4_7 : LewSmallCheck 4 7 := by
  intro V _ _ Y hY _ _ hf
  refine lew_small_of_rc (k := 4) (fmax := 7) (by norm_num) (fun V _ _ X hX hXf => ?_) V Y hY hf
  intro hu
  have := Cert.cert_L4 X hX hXf hu
  show St X 2 hu ≤ _
  unfold St
  norm_num at this ⊢
  linarith

/-- **Theorem `thm:lewcases` (i), dimension 2, unconditional.** -/
theorem lew_dim2_full {𝓕 : Finset (Finset V)} (h𝓕 : ∀ F ∈ 𝓕, #F = 3)
    (he : 2 * adjPairs 𝓕 ≤ 3 * #𝓕) (t : ℕ) : LewAt 𝓕 3 t :=
  lew_dim2 lewSmallCheck_3_5 h𝓕 he t

/-- **Theorem `thm:lewcases` (i), dimension 3, unconditional.** -/
theorem lew_dim3_full {𝓕 : Finset (Finset V)} (h𝓕 : ∀ F ∈ 𝓕, #F = 4)
    (he : 2 * adjPairs 𝓕 ≤ 4 * #𝓕) (t : ℕ) : LewAt 𝓕 4 t :=
  lew_dim3 lewSmallCheck_4_7 h𝓕 he t
''')
    L.append('end Simplicial\n')
    names = ['lewSmallCheck_3_5','lewSmallCheck_4_7','lew_dim2_full','lew_dim3_full'] + \
      [f'enumB_{k}_{t}' for nm,k,t,*_ in CASES if nm in done] + (['B_table_full'] if allc else [])
    for n in names: L.append(f'#print axioms Simplicial.{n}')
    p=os.path.join(HERE, '..', '..', 'lean', 'CertBridge.lean')
    s=open(p).read()
    a=s.index('\n/-! ### The eight computer-assisted') if '### The eight computer-assisted' in s else s.rindex('end Simplicial')
    s=s[:a].rstrip()+'\n'+'\n'.join(L)+'\n'
    open(p,'w').write(s)
if __name__=='__main__':
    main(sys.argv[1:])
