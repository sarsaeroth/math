import CertDefs

/-!
# Bitmask checkers (second version, for the large cases)

Facets are bitmasks `F : ℕ` (vertex `v` present iff `F.testBit v`), families are `List ℕ`.
All operations are `Nat` operations that the kernel evaluates on literals (`&&&`, `|||`, `^^^`,
`/`, `%`, `2 ^ _`), so the checks are much cheaper than the list versions of `CertDefs.lean`.
Soundness is in `CertCompleteB.lean`.

* `cands thr2 Y`: the one-facet extensions `H = (F ∖ {x}) ∪ {w}` of `Y` (`F ∈ Y`, `x ∈ F`,
  `w ≤ freshM Y`, `w ∉ F ∖ {x}`, `H ∉ Y`) with `e2(Y ∪ {H}) ≥ thr2`, computed ridge by ridge:
  for `G = F ∖ {x}` only the facets `⊇ G` (`NG`) and those missing exactly one vertex of `G`
  (`DG`) can be adjacent to `H`, and the whole ridge is skipped when even `|NG| + |DG|` adjacencies
  cannot reach the threshold.
* A witness `n = idx + 2^20 · P` maps an extension onto class `idx`; the vertex map is
  `v ↦ (P / 32^v) % 32` on `v < m` (checked injective there), and `v ↦ v + 32` above.
-/

namespace Simplicial.Cert

def memN (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: l => Nat.beq x y || memN x l

def beqN : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: l, y :: m => Nat.beq x y && beqN l m
  | _, _ => false

/-- the vertices `< m` of a mask -/
def bitsTo (m F : ℕ) : List ℕ := (List.range m).filter (fun v => F.testBit v)

/-- `d` has exactly one bit -/
def one1 (d : ℕ) : Bool := !Nat.beq d 0 && Nat.beq (d &&& (d - 1)) 0

/-- `|a ∖ b| = 1` -/
def dif1 (a b : ℕ) : Bool := one1 (a ^^^ (a &&& b))

/-- `a ⊆ b` -/
def subM (a b : ℕ) : Bool := Nat.beq (a &&& b) a

def adjNM (h : ℕ) (Y : List ℕ) : ℕ := (Y.filter (dif1 h)).length

def e2M (Y : List ℕ) : ℕ := (Y.map (fun a => adjNM a Y)).sum

def orAll : List ℕ → ℕ
  | [] => 0
  | a :: l => a ||| orAll l

/-- number of binary digits (fuel `n`) -/
def bitLen : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, a => if Nat.beq a 0 then 0 else bitLen n (a / 2) + 1

/-- a label above every vertex of `Y` -/
def freshM (Y : List ℕ) : ℕ := bitLen 32 (orAll Y)

def ridgeC (thr2 e2 : ℕ) (Y : List ℕ) (m G : ℕ) : List ℕ :=
  if Nat.blt (e2 + 2 * ((Y.filter (subM G)).length + (Y.filter (dif1 G)).length)) thr2 then []
  else (List.range (m + 1)).filterMap fun w =>
    if G.testBit w then none
    else if memN (G ||| 2 ^ w) (Y.filter (subM G)) then none
    else if Nat.ble thr2 (e2 + 2 * ((Y.filter (subM G)).length +
        ((Y.filter (dif1 G)).filter (fun F => F.testBit w)).length)) then some (G ||| 2 ^ w)
    else none

def cands (thr2 : ℕ) (Y : List ℕ) : List ℕ :=
  Y.flatMap fun F => (bitsTo (freshM Y) F).flatMap fun x =>
    ridgeC thr2 (e2M Y) Y (freshM Y) (F ^^^ 2 ^ x)

/-- the vertex map of a witness -/
def sig (P v : ℕ) : ℕ := (P / 32 ^ v) % 32

def injAcc (P : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | v :: l, acc => !(acc.testBit (sig P v)) && injAcc P l (acc ||| 2 ^ sig P v)

/-- `sig P` is injective on `range m` -/
def injOK (P m : ℕ) : Bool := injAcc P (List.range m) 0

def imgM (P m F : ℕ) : ℕ := (bitsTo m F).foldr (fun v acc => acc ||| 2 ^ sig P v) 0

/-- binary tree of mask classes, addressed by the bits of the index -/
inductive BM where
  | em : BM
  | lf : List ℕ → BM
  | nd : BM → BM → BM

def BM.lookup : BM → ℕ → Option (List ℕ)
  | .em, _ => none
  | .lf z, _ => some z
  | .nd l r, i => if Nat.beq (i % 2) 0 then l.lookup (i / 2) else r.lookup (i / 2)

def BM.toL : BM → List (List ℕ)
  | .em => []
  | .lf z => [z]
  | .nd l r => l.toL ++ r.toL

def BM.sub : BM → ℕ → ℕ → BM
  | T, 0, _ => T
  | .em, _ + 1, _ => .em
  | .lf z, d + 1, c => if Nat.beq (c % 2) 0 then BM.sub (.lf z) d (c / 2) else .em
  | .nd l r, d + 1, c => if Nat.beq (c % 2) 0 then l.sub d (c / 2) else r.sub d (c / 2)

/-- witness check for the extension `H :: Y` (`m = freshM Y + 1`) -/
def validWM (T : BM) (Y : List ℕ) (H : ℕ) (n : ℕ) : Bool :=
  match T.lookup (n % 2 ^ 20) with
  | some Z => injOK (n / 2 ^ 20) (freshM Y + 1) &&
      beqN (((H :: Y).map (imgM (n / 2 ^ 20) (freshM Y + 1))).insertionSort (· ≤ ·)) Z
  | none => false

def extOKM (thr2 : ℕ) (T : BM) (Y : List ℕ) (ws : List ℕ) : Bool :=
  all2 (fun H n => validWM T Y H n) (cands thr2 Y) ws

/-- every listed class has `f` facets, and every vertex is `< 32` -/
def validM (f : ℕ) (T : BM) : Bool :=
  T.toL.all fun Z => Nat.beq Z.length f && Nat.blt (orAll Z) (2 ^ 32)

def LevelOKM (thr2 : ℕ) (P T : BM) : Prop :=
  ∀ Y ∈ P.toL, ∀ H ∈ cands thr2 Y, ∃ n, validWM T Y H n = true

/-- certificates on the list form of the classes with `e2 ≥ emin2` -/
def CertsOKM (k t emin2 : ℕ) (bound : ℕ → ℤ) (T : BM) : Prop :=
  ∀ Z ∈ T.toL, emin2 ≤ e2M Z → validFam k (Z.map (bitsTo 32)) = true ∧
    ∃ c, certOK t (bound Z.length) (Z.map (bitsTo 32)) c = true

lemma mem_BMsub : ∀ (d : ℕ) {T : BM} {Z : List ℕ}, Z ∈ T.toL → ∃ c < 2 ^ d, Z ∈ (T.sub d c).toL
  | 0, T, Z, h => ⟨0, by norm_num, by simpa [BM.sub] using h⟩
  | d + 1, .em, Z, h => by simp [BM.toL] at h
  | d + 1, .lf z, Z, h => by
    obtain ⟨c, hc, hZ⟩ := mem_BMsub d h
    refine ⟨2 * c, by rw [pow_succ]; omega, ?_⟩
    simp only [BM.sub]
    rw [if_pos (by simp [Nat.mul_mod_right]), show 2 * c / 2 = c by omega]
    exact hZ
  | d + 1, .nd l r, Z, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨c, hc, hZ⟩ := mem_BMsub d h
      refine ⟨2 * c, by rw [pow_succ]; omega, ?_⟩
      simp only [BM.sub]
      rw [if_pos (by simp [Nat.mul_mod_right]), show 2 * c / 2 = c by omega]
      exact hZ
    · obtain ⟨c, hc, hZ⟩ := mem_BMsub d h
      refine ⟨2 * c + 1, by rw [pow_succ]; omega, ?_⟩
      simp only [BM.sub]
      rw [if_neg (by simp), show (2 * c + 1) / 2 = c by omega]
      exact hZ

lemma levelOKM_of_sub {thr2 : ℕ} {P T : BM} (d : ℕ) (W : ℕ → List (List ℕ))
    (h : ∀ c < 2 ^ d, all2 (fun Y ws => extOKM thr2 T Y ws) (P.sub d c).toL (W c) = true) :
    LevelOKM thr2 P T := by
  intro Y hY H hH
  obtain ⟨c, hc, hYc⟩ := mem_BMsub d hY
  obtain ⟨ws, hws⟩ := all2_sound (h c hc) Y hYc
  exact all2_sound hws H hH

lemma certsOKM_of_sub {k t emin2 : ℕ} {bound : ℕ → ℤ} {T : BM} (d : ℕ) (C : List (List SCert))
    (h : ∀ c < 2 ^ d, all2 (fun Z c => validFam k (Z.map (bitsTo 32)) &&
        certOK t (bound Z.length) (Z.map (bitsTo 32)) c)
      ((T.sub d c).toL.filter (fun Z => Nat.ble emin2 (e2M Z))) (C.getD c []) = true) :
    CertsOKM k t emin2 bound T := by
  intro Z hZ he
  obtain ⟨c, hc, hZc⟩ := mem_BMsub d hZ
  obtain ⟨n, hn⟩ := all2_sound (h c hc) Z (List.mem_filter.2 ⟨hZc, by simpa [Nat.ble_eq] using he⟩)
  rw [Bool.and_eq_true] at hn
  exact ⟨hn.1, n, hn.2⟩

end Simplicial.Cert
