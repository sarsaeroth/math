import Mathlib.Data.List.Sort
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Computable checkers for the enumeration certificates (Theorem B(d), Lew small cases)

Everything here is plain structural recursion on `List ℕ` / `List ℤ` / `ℕ`, so that the kernel can
evaluate it (`decide +kernel`, no `native_decide`). Soundness is proved in `CertSound.lean`.

Data model.
* A facet is a `List ℕ` (vertex labels); a family is a `List (List ℕ)`.
* `lgram a b` is the facet Gram entry `⟨b_a, b_b⟩`: `#a` if `a ⊆ b` (as sets), the sign
  `(-1)^(pos_a(x) + pos_b(x'))` if `a ∖ b = {x}`, `b ∖ a = {x'}`, and `0` otherwise.
* `exts Y` lists the families `Y ++ [H]` obtained by adding one facet `H` through a ridge of `Y`
  (`H = G ∪ {w}`, `G = F ∖ {x}`, `F ∈ Y`, `w ≤ fresh Y`, `w ∉ G`, `H ∉ Y`).
* A witness `(i, σ)` (σ a list of transpositions) maps an extension onto the `i`-th class of the
  next level (`BT.lookup`).
* A spectral certificate `(Q, Y, A, B)` with `A, B : List (ℕ × List ℤ)` certifies
  `Q · M ⪯ ∑_{(a,u) ∈ A} a u uᵀ + Y·I`, through the remainder
  `R = ∑_A a u uᵀ - ∑_B b w wᵀ - Q M + Y I` being diagonally dominant (`ddOK`).
-/

namespace Simplicial.Cert

/-! ### Lists of naturals -/

def memL (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: l => Nat.beq x y || memL x l

def eraseL (x : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: l => if Nat.beq x y then l else y :: eraseL x l

/-- sorted insertion -/
def insL (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: l => if Nat.ble x y then x :: y :: l else y :: insL x l

def beqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: l, y :: m => Nat.beq x y && beqL l m
  | _, _ => false

def memF (H : List ℕ) : List (List ℕ) → Bool
  | [] => false
  | F :: Y => beqL H F || memF H Y

def beqFam : List (List ℕ) → List (List ℕ) → Bool
  | [], [] => true
  | a :: l, b :: m => beqL a b && beqFam l m
  | _, _ => false

/-- strictly increasing -/
def sortedL : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: l => Nat.blt x y && sortedL (y :: l)

def maxL : List ℕ → ℕ
  | [] => 0
  | x :: l => max x (maxL l)

/-- a label larger than every vertex of the family -/
def fresh (Y : List (List ℕ)) : ℕ := maxL (Y.map maxL) + 1

/-! ### Gram entries, adjacency -/

def diffL (a b : List ℕ) : List ℕ := a.filter (fun x => !memL x b)

def posL (a : List ℕ) (x : ℕ) : ℕ := (a.filter (fun y => Nat.blt y x)).length

def sgnExp (a b : List ℕ) : ℕ := ((diffL a b).map (posL a)).sum

def lgram (a b : List ℕ) : ℤ :=
  match (diffL a b).length with
  | 0 => (a.length : ℤ)
  | 1 => if Nat.beq ((sgnExp a b + sgnExp b a) % 2) 0 then 1 else -1
  | _ => 0

/-- number of facets of `Y` adjacent to `H` (sharing all but one vertex of `H`) -/
def adjN (H : List ℕ) (Y : List (List ℕ)) : ℕ :=
  (Y.filter (fun F => Nat.beq (diffL H F).length 1)).length

/-- twice the number of adjacent pairs -/
def e2L (Y : List (List ℕ)) : ℕ := (Y.map (fun F => adjN F Y)).sum

/-! ### Extensions and witnesses -/

def extsW (Y : List (List ℕ)) (m : ℕ) (F : List ℕ) (x : ℕ) : List (List ℕ) :=
  (List.range (m + 1)).filterMap fun w =>
    if memL w (eraseL x F) then none
    else if memF (insL w (eraseL x F)) Y then none
    else some (insL w (eraseL x F))

def exts (Y : List (List ℕ)) : List (List ℕ) :=
  Y.flatMap fun F => F.flatMap fun x => extsW Y (fresh Y) F x

def applySw : List (ℕ × ℕ) → ℕ → ℕ
  | [], v => v
  | p :: l, v =>
    let u := applySw l v
    if Nat.beq u p.1 then p.2 else if Nat.beq u p.2 then p.1 else u

def lexLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: l, y :: m => Nat.blt x y || (Nat.beq x y && lexLe l m)

def imgF (sw : List (ℕ × ℕ)) (F : List ℕ) : List ℕ :=
  List.insertionSort (· ≤ ·) (F.map (applySw sw))

def imgFam (sw : List (ℕ × ℕ)) (X : List (List ℕ)) : List (List ℕ) :=
  List.insertionSort (fun a b => lexLe a b = true) (X.map (imgF sw))

/-! ### Packed data (decoded by the kernel) -/

/-- base-`2^w` digits of `n` (least significant first; stops at `0`) -/
def digs (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, n => if Nat.beq n 0 then [] else n % 2 ^ w :: digs w fuel (n / 2 ^ w)

def digits (w n : ℕ) : List ℕ := digs w 1048576 n

/-- the set bits of a mask -/
def maskL (m : ℕ) : List ℕ := (List.range 32).filter (fun i => m.testBit i)

/-- a family packed as base-`2^32` facet masks -/
def dF (n : ℕ) : List (List ℕ) := (digits 32 n).map maskL

/-- binary tree of classes, addressed by the bits of the index (least significant first) -/
inductive BT where
  | em : BT
  | lf : List (List ℕ) → BT
  | nd : BT → BT → BT

def BT.lookup : BT → ℕ → Option (List (List ℕ))
  | .em, _ => none
  | .lf z, _ => some z
  | .nd l r, i => if Nat.beq (i % 2) 0 then l.lookup (i / 2) else r.lookup (i / 2)

def BT.toL : BT → List (List (List ℕ))
  | .em => []
  | .lf z => [z]
  | .nd l r => l.toL ++ r.toL

/-- the subtree reached by the `d` low bits of `c` -/
def BT.sub : BT → ℕ → ℕ → BT
  | T, 0, _ => T
  | .em, _ + 1, _ => .em
  | .lf z, d + 1, c => if Nat.beq (c % 2) 0 then BT.sub (.lf z) d (c / 2) else .em
  | .nd l r, d + 1, c => if Nat.beq (c % 2) 0 then l.sub d (c / 2) else r.sub d (c / 2)

def pairsL : ℕ → List ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | m + 1, a :: b :: l => (a, b) :: pairsL m l
  | _ + 1, _ => []

def rdW : ℕ → List ℕ → List (ℕ × List (ℕ × ℕ))
  | 0, _ => []
  | m + 1, l =>
    (l.getD 0 0 + 32 * l.getD 1 0 + 1024 * l.getD 2 0 + 32768 * l.getD 3 0,
      pairsL (l.getD 4 0) (l.drop 5)) :: rdW m (l.drop (5 + 2 * l.getD 4 0))

/-- a packed witness list: base-32 digits `count(4) (idx(4) ns sw…)…`, top sentinel -/
def dW (n : ℕ) : List (ℕ × List (ℕ × ℕ)) :=
  let l := digits 5 n
  rdW (l.getD 0 0 + 32 * l.getD 1 0 + 1024 * l.getD 2 0 + 32768 * l.getD 3 0) (l.drop 4)

def validW (T : BT) (X : List (List ℕ)) (w : ℕ × List (ℕ × ℕ)) : Bool :=
  match T.lookup w.1 with
  | some Z => beqFam (imgFam w.2 X) Z
  | none => false

def all2 {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && all2 p as bs
  | _, _ => false

/-- all facets strictly increasing, of length `k`, pairwise distinct -/
def validFam (k : ℕ) : List (List ℕ) → Bool
  | [] => true
  | F :: Y => sortedL F && Nat.beq F.length k && !memF F Y && validFam k Y

def validT (k : ℕ) (T : BT) : Bool := T.toL.all (validFam k)

/-! ### Spectral certificates -/

structure SCert where
  Q : ℕ
  Y : ℕ
  A : List (ℕ × List ℤ)
  B : List (ℕ × List ℤ)

def zz (x : ℕ) : ℤ := if Nat.beq (x % 2) 0 then ((x / 2 : ℕ) : ℤ) else -((x / 2 : ℕ) : ℤ) - 1

def rdA (f : ℕ) : ℕ → List ℕ → List (ℕ × List ℤ)
  | 0, _ => []
  | m + 1, l => (l.getD 0 0, ((l.drop 1).take f).map zz) :: rdA f m (l.drop (f + 1))

/-- a packed certificate: width `w` (8 bits), then base-`2^w` digits
`Q Y nA (a u₁…u_f)… nB (b w₁…w_f)…` (entries of `u, w` zigzag-coded), top sentinel -/
def dC (f n : ℕ) : SCert :=
  let w := n % 256
  let l := digits w (n / 256)
  let nA := l.getD 2 0
  let l' := l.drop (3 + nA * (f + 1))
  ⟨l.getD 0 0, l.getD 1 0, rdA f nA (l.drop 3), rdA f (l'.getD 0 0) (l'.drop 1)⟩

def vg (u : List ℤ) (i : ℕ) : ℤ := u.getD i 0

def qt (A : List (ℕ × List ℤ)) (i j : ℕ) : ℤ :=
  (A.map (fun p => (p.1 : ℤ) * vg p.2 i * vg p.2 j)).sum

def rent (Z : List (List ℕ)) (c : SCert) (i j : ℕ) : ℤ :=
  qt c.A i j - qt c.B i j - (c.Q : ℤ) * lgram (Z.getD i []) (Z.getD j []) +
    (if Nat.beq i j then (c.Y : ℤ) else 0)

/-- `g 0 + ⋯ + g (n-1)` by structural recursion -/
def sumR (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumR g n + g n

def offAbsR (f : ℕ) (R : ℕ → ℕ → ℤ) (i : ℕ) : ℤ :=
  sumR (fun j => if Nat.beq i j then 0 else ((R i j).natAbs + (R j i).natAbs : ℕ)) f

def offAbs (Z : List (List ℕ)) (c : SCert) (i : ℕ) : ℤ := offAbsR Z.length (rent Z c) i

def ddOK (Z : List (List ℕ)) (c : SCert) : Bool :=
  (List.range Z.length).all fun i => decide (offAbs Z c i ≤ 2 * rent Z c i i)

def sq2 (Z : List (List ℕ)) (u : List ℤ) : ℤ := sumR (fun i => vg u i * vg u i) Z.length

def sumA (Z : List (List ℕ)) : List (ℕ × List ℤ) → ℤ
  | [] => 0
  | p :: A => (p.1 : ℤ) * sq2 Z p.2 + sumA Z A

/-- `Q > 0` and `∑_A a ‖u‖² + t Y ≤ Q · bound` and `R` diagonally dominant -/
def certOK (t : ℕ) (bound : ℤ) (Z : List (List ℕ)) (c : SCert) : Bool :=
  Nat.blt 0 c.Q &&
  decide (sumA Z c.A + (t : ℤ) * c.Y ≤ (c.Q : ℤ) * bound) &&
  ddOK Z c

/-! ### Chunked checks and their list-level consequences -/

def extOK (thr2 : ℕ) (T : BT) (Y : List (List ℕ)) (ws : List (ℕ × List (ℕ × ℕ))) : Bool :=
  all2 (fun H w => validW T (Y ++ [H]) w)
    ((exts Y).filter (fun H => Nat.ble thr2 (e2L Y + 2 * adjN H Y))) ws

/-- every extension (with `e2 ≥ thr2`) of a class of `P` is mapped onto a class of `T` -/
def LevelOK (thr2 : ℕ) (P T : BT) : Prop :=
  ∀ Y ∈ P.toL, ∀ H ∈ exts Y, thr2 ≤ e2L Y + 2 * adjN H Y → ∃ w, validW T (Y ++ [H]) w = true

/-- every class of `T` with `e2 ≥ emin2` has a valid spectral certificate -/
def CertsOK (t emin2 : ℕ) (bound : ℕ → ℤ) (T : BT) : Prop :=
  ∀ Z ∈ T.toL, emin2 ≤ e2L Z → ∃ c, certOK t (bound Z.length) Z c = true

lemma all2_sound {α β : Type} {p : α → β → Bool} :
    ∀ {l₁ : List α} {l₂ : List β}, all2 p l₁ l₂ = true → ∀ a ∈ l₁, ∃ b, p a b = true
  | [], _, _, a, ha => by simp at ha
  | a' :: l₁, [], h, _, _ => by simp [all2] at h
  | a' :: l₁, b :: l₂, h, a, ha => by
    simp only [all2, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b, h.1⟩
    · exact all2_sound h.2 a ha

lemma mem_sub : ∀ (d : ℕ) {T : BT} {Z : List (List ℕ)}, Z ∈ T.toL → ∃ c < 2 ^ d, Z ∈ (T.sub d c).toL
  | 0, T, Z, h => ⟨0, by norm_num, by simpa [BT.sub] using h⟩
  | d + 1, .em, Z, h => by simp [BT.toL] at h
  | d + 1, .lf z, Z, h => by
    obtain ⟨c, hc, hZ⟩ := mem_sub d h
    refine ⟨2 * c, by rw [pow_succ]; omega, ?_⟩
    simp only [BT.sub]
    rw [if_pos (by simp [Nat.beq_eq, Nat.mul_mod_right]),
      show 2 * c / 2 = c by omega]
    exact hZ
  | d + 1, .nd l r, Z, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨c, hc, hZ⟩ := mem_sub d h
      refine ⟨2 * c, by rw [pow_succ]; omega, ?_⟩
      simp only [BT.sub]
      rw [if_pos (by simp [Nat.beq_eq, Nat.mul_mod_right]), show 2 * c / 2 = c by omega]
      exact hZ
    · obtain ⟨c, hc, hZ⟩ := mem_sub d h
      refine ⟨2 * c + 1, by rw [pow_succ]; omega, ?_⟩
      simp only [BT.sub]
      rw [if_neg (by simp [Nat.beq_eq]), show (2 * c + 1) / 2 = c by omega]
      exact hZ

lemma levelOK_of_sub {thr2 : ℕ} {P T : BT} (d : ℕ) (W : List (List (List ℕ)))
    (h : ∀ c < 2 ^ d, all2 (fun Y ns => extOK thr2 T Y (ns.flatMap dW)) (P.sub d c).toL
      (W.getD c []) = true) :
    LevelOK thr2 P T := by
  intro Y hY H hH hthr
  obtain ⟨c, hc, hYc⟩ := mem_sub d hY
  obtain ⟨n, hn⟩ := all2_sound (h c hc) Y hYc
  obtain ⟨w, hw⟩ := all2_sound hn H (by
    rw [List.mem_filter]; exact ⟨hH, by simpa [Nat.ble_eq] using hthr⟩)
  exact ⟨w, hw⟩

lemma certsOK_of_sub {t emin2 : ℕ} {bound : ℕ → ℤ} {T : BT} (d : ℕ) (C : List (List ℕ))
    (h : ∀ c < 2 ^ d, all2 (fun Z n => certOK t (bound Z.length) Z (dC Z.length n))
      ((T.sub d c).toL.filter (fun Z => Nat.ble emin2 (e2L Z))) (C.getD c []) = true) :
    CertsOK t emin2 bound T := by
  intro Z hZ he
  obtain ⟨c, hc, hZc⟩ := mem_sub d hZ
  obtain ⟨n, hn⟩ := all2_sound (h c hc) Z (List.mem_filter.2 ⟨hZc, by simpa [Nat.ble_eq] using he⟩)
  exact ⟨_, hn⟩

end Simplicial.Cert
