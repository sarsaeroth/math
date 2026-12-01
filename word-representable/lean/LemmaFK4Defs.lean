import LemmaF

/-!
# Lemma F on the `K₄`-based graphs: definitions

Preprint, Lemma 6.2: the two `K₄`-based graphs that the local
models of `LemmaF` do not cover (model `HK4` fails in isolation): `𝒯₁` on `K₄` (edge `01`
of `K₄` replaced by Havel's quasi-edge `H₀`) and Havel's `H₁` (edge `23` replaced by a
second `H₀`). The paper checks them as whole graphs, in every plane embedding, as
`scripts/lemmaF_k4base.py` does. Here a graph `K` is given by neighbourhood bitmasks on
`Fin n` and an embedding by its list of faces (closed walks).

For a colouring `c : Fin n → Fin 4`:

* `FaceOK G F c`: `c` is proper and good on `G`, and every face of `F` sees at most three
  colours (`(f.map c).toFinset.card ≤ 3`).
* `PlacementD G f i c` (fifth triangle on the edge `c₁ c₂ = f i, f (i+1)`, apex inside `f`):
  (F1) if `|f| = 5`, the colour of the vertex `f (i+3)` opposite `c₁ c₂` occurs at least twice
  on `f`; (F2) every `r ∉ f` adjacent to `c₁` and `c₂` has a colour of `f`, or
  `c c₁ - c c₂ ≠ 2` (i.e. `c₁, c₂` are not an opposite pair of the cyclic pattern).
* `ValidChord G f i`: `f` is a 5-face and `c₂ = f (i+1)` is the only common neighbour of
  `c₁ = f i` and `c₃ = f (i+2)` (placement (e), chord `c₁ c₃` inside `f`).
* `PlacementE G f i c`: (E1) `c c₁ ≠ c c₃`; (E2) `c` is good on `K + c₁c₃` (`withChord`).

`K4BaseGoal G F`: every (d) placement and every valid (e) placement on every face of `F` is
realized by a colouring with `FaceOK`. `IsFaceSystem G F` certifies that `F` is a
cellular embedding of genus 0: each face is a closed walk of `G`, every dart (ordered
adjacent pair) occurs exactly once along the faces, and `|V| − |E| + |F| = 2`.

`goal_of_cover` reduces `K4BaseGoal` to finitely many kernel checks against a list of
witness colourings; `good_withChord` reduces goodness on `K + c₁c₃` to the 4-cycles
through the chord.
-/

namespace WRPlanar.LemmaFK4

open WRPlanar

variable {n : ℕ}

/-- The graph on `Fin n` given by neighbourhood bitmasks (`v ∈ N(u)` iff bit `v` of
`M[u]`); symmetric by construction. -/
def maskGraph (M : List ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (M.getD u.val 0).testBit v.val = true ∧ (M.getD v.val 0).testBit u.val = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (M : List ℕ) : DecidableRel (maskGraph (n := n) M).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (M.getD u.val 0).testBit v.val = true ∧
    (M.getD v.val 0).testBit u.val = true))

/-- `G` plus the chord `ab`. -/
def withChord {V : Type*} (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)))
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl h.symm) fun h =>
    Or.inr ⟨h.1.symm, h.2.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩⟩⟩
  loopless := ⟨fun _ h => h.elim (G.loopless.1 _) fun h => h.1 rfl⟩

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    DecidableRel (withChord G a b).Adj := fun u v =>
  inferInstanceAs (Decidable (G.Adj u v ∨ (u ≠ v ∧ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)))))

section chord

variable {V : Type*} {G : SimpleGraph V} {a b : V} {c : V → Fin 4}

/-- If no closed 4-walk `a b u v` through the chord carries the cyclic pattern, then no
4-cycle using the chord (in either direction) does. -/
theorem chord_noPat
    (hch : ∀ u v, (withChord G a b).Adj b u → (withChord G a b).Adj u v →
      (withChord G a b).Adj v a → ¬ CycPat (c a) (c b) (c u) (c v))
    {p q s t : V} (h2 : (withChord G a b).Adj q s) (h3 : (withChord G a b).Adj s t)
    (h4 : (withChord G a b).Adj t p) (hk : (p = a ∧ q = b) ∨ (p = b ∧ q = a)) :
    ¬ CycPat (c p) (c q) (c s) (c t) := by
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hch s t h2 h3 h4
  · intro hP
    exact hch t s h4.symm h3.symm h2.symm hP.refl.rot.rot.rot

/-- **Goodness on `K + ab`** from goodness on `K` and the 4-walks through the chord. -/
theorem good_withChord (hg : IsGoodColouring G c)
    (hch : ∀ u v, (withChord G a b).Adj b u → (withChord G a b).Adj u v →
      (withChord G a b).Adj v a → ¬ CycPat (c a) (c b) (c u) (c v)) :
    IsGoodColouring (withChord G a b) c := by
  intro w x y z h1 h2 h3 h4 e1 e2 e3 e4
  have hP : CycPat (c w) (c x) (c y) (c z) := by rw [e1, e2, e3, e4]; decide
  have hW : ∀ {u v}, (withChord G a b).Adj u v →
      G.Adj u v ∨ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := fun h => h.imp id (·.2)
  rcases hW h1 with g1 | k1
  · rcases hW h2 with g2 | k2
    · rcases hW h3 with g3 | k3
      · rcases hW h4 with g4 | k4
        · obtain ⟨p1, p2⟩ := hg w x y z g1 g2 g3 g4 e1 e2 e3 e4
          exact ⟨Or.inl p1, Or.inl p2⟩
        · exact (chord_noPat hch h1 h2 h3 k4 hP.rot.rot.rot).elim
      · exact (chord_noPat hch h4 h1 h2 k3 hP.rot.rot).elim
    · exact (chord_noPat hch h3 h4 h1 k2 hP.rot).elim
  · exact (chord_noPat hch h2 h3 h4 k1 hP).elim

end chord

variable [NeZero n]

/-- The vertex at cyclic position `k` of the face `f`. -/
def at' (f : List (Fin n)) (k : ℕ) : Fin n := f.getD (k % f.length) 0

/-- The darts (consecutive ordered pairs) along all faces. -/
def darts (F : List (List (Fin n))) : List (Fin n × Fin n) :=
  F.flatMap fun f => (List.range f.length).map fun k => (at' f k, at' f (k + 1))

/-- `F` is the face set of a cellular embedding of `G` in the sphere: every dart of `G`
occurs exactly once along the faces (so faces are closed walks of `G`, and every edge lies
on two face sides), and Euler's formula `|V| − |E| + |F| = 2` holds (`|darts| = 2|E|`). -/
def IsFaceSystem (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (F : List (List (Fin n))) :
    Prop :=
  (darts F).Nodup ∧ (∀ d ∈ darts F, G.Adj d.1 d.2) ∧ (∀ u v, G.Adj u v → (u, v) ∈ darts F) ∧
    2 * n + 2 * F.length = (darts F).length + 4

/-- Proper, good, and every face sees at most three colours. -/
def FaceOK (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (F : List (List (Fin n)))
    (c : Fin n → Fin 4) : Prop :=
  IsProperColouring G c ∧ IsGoodColouring G c ∧ ∀ f ∈ F, (f.map c).toFinset.card ≤ 3

/-- Placement (d) on the edge `f i, f (i+1)`: conditions (F1) and (F2). -/
def PlacementD (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : List (Fin n)) (i : ℕ)
    (c : Fin n → Fin 4) : Prop :=
  (f.length = 5 → 2 ≤ (f.map c).count (c (at' f (i + 3)))) ∧
  ∀ r, G.Adj r (at' f i) → G.Adj r (at' f (i + 1)) → r ∉ f →
    c r ∈ f.map c ∨ c (at' f i) - c (at' f (i + 1)) ≠ 2

/-- The chord `f i, f (i+2)` of a 5-face is a placement (e): `f (i+1)` is the only common
neighbour of its ends. -/
def ValidChord (G : SimpleGraph (Fin n)) (f : List (Fin n)) (i : ℕ) : Prop :=
  f.length = 5 ∧ ∀ r, G.Adj (at' f i) r → G.Adj (at' f (i + 2)) r → r = at' f (i + 1)

/-- Placement (e): (E1) the chord ends get distinct colours; (E2) the colouring is good on
`K + c₁c₃`. -/
def PlacementE (G : SimpleGraph (Fin n)) (f : List (Fin n)) (i : ℕ) (c : Fin n → Fin 4) :
    Prop :=
  c (at' f i) ≠ c (at' f (i + 2)) ∧ IsGoodColouring (withChord G (at' f i) (at' f (i + 2))) c

/-- The kernel-checkable form of (E1, E2) (closed 4-walks through the chord). -/
def ChordLocal (G : SimpleGraph (Fin n)) (f : List (Fin n)) (i : ℕ) (c : Fin n → Fin 4) :
    Prop :=
  c (at' f i) ≠ c (at' f (i + 2)) ∧
  ∀ u v, (withChord G (at' f i) (at' f (i + 2))).Adj (at' f (i + 2)) u →
    (withChord G (at' f i) (at' f (i + 2))).Adj u v →
    (withChord G (at' f i) (at' f (i + 2))).Adj v (at' f i) →
    ¬ CycPat (c (at' f i)) (c (at' f (i + 2))) (c u) (c v)

instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (F : List (List (Fin n))) :
    Decidable (IsFaceSystem G F) := by unfold IsFaceSystem; infer_instance
/-- Goodness with the colour tests first (so that the kernel prunes the search). -/
def GoodCheck (G : SimpleGraph (Fin n)) (c : Fin n → Fin 4) : Prop :=
  ∀ a, c a = 0 → ∀ b, c b = 1 → G.Adj a b → ∀ c', c c' = 2 → G.Adj b c' →
    ∀ d, c d = 3 → G.Adj c' d → G.Adj d a → G.Adj a c' ∧ G.Adj b d

omit [NeZero n] in
theorem goodCheck_iff {G : SimpleGraph (Fin n)} {c : Fin n → Fin 4} :
    GoodCheck G c ↔ IsGoodColouring G c :=
  ⟨fun h a b c' d h1 h2 h3 h4 e1 e2 e3 e4 => h a e1 b e2 h1 c' e3 h2 d e4 h3 h4,
    fun h a e1 b e2 h1 c' e3 h2 d e4 h3 h4 => h a b c' d h1 h2 h3 h4 e1 e2 e3 e4⟩

instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : Fin n → Fin 4) :
    Decidable (GoodCheck G c) := by unfold GoodCheck; infer_instance

instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (F : List (List (Fin n)))
    (c : Fin n → Fin 4) : Decidable (FaceOK G F c) :=
  decidable_of_iff ((∀ u v, G.Adj u v → c u ≠ c v) ∧ GoodCheck G c ∧
      ∀ f ∈ F, (f.map c).toFinset.card ≤ 3)
    (by unfold FaceOK IsProperColouring; rw [goodCheck_iff])
instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : List (Fin n)) (i : ℕ)
    (c : Fin n → Fin 4) : Decidable (PlacementD G f i c) := by unfold PlacementD; infer_instance
instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : List (Fin n)) (i : ℕ) :
    Decidable (ValidChord G f i) := by unfold ValidChord; infer_instance
instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : List (Fin n)) (i : ℕ)
    (c : Fin n → Fin 4) : Decidable (ChordLocal G f i c) := by unfold ChordLocal; infer_instance

theorem ChordLocal.placementE {G : SimpleGraph (Fin n)} {f : List (Fin n)} {i : ℕ}
    {c : Fin n → Fin 4} (hg : IsGoodColouring G c) (h : ChordLocal G f i c) :
    PlacementE G f i c :=
  ⟨h.1, good_withChord hg h.2⟩

/-- **Lemma F on a whole graph `K` with faces `F`**: every (d) placement and every valid (e)
placement is realized by a colouring that is proper, good and face-tame. -/
def K4BaseGoal (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (F : List (List (Fin n))) :
    Prop :=
  (∀ f ∈ F, ∀ i < f.length, ∃ c, FaceOK G F c ∧ PlacementD G f i c) ∧
  (∀ f ∈ F, ∀ i < f.length, ValidChord G f i → ∃ c, FaceOK G F c ∧ PlacementE G f i c)

/-- Decode a base-4 witness code: digit `v` is the colour of `v`. -/
def decodeN (w : ℕ) : Fin n → Fin 4 := fun v => LemmaF.dig w v.val

/-- Witness table check for the (d) placements: `A[5 fi + i]` indexes a witness in `W`
realizing placement (d) at position `i` of face `fi`. -/
def CoverD (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (F : List (List (Fin n)))
    (W A : List ℕ) : Prop :=
  ∀ fi < F.length, ∀ i < (F.getD fi []).length, A.getD (5 * fi + i) 0 < W.length ∧
    PlacementD G (F.getD fi []) i (decodeN (W.getD (A.getD (5 * fi + i) 0) 0))

/-- Witness table check for the valid (e) placements (`A[5 (|F| + fi) + i]`). -/
def CoverE (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (F : List (List (Fin n)))
    (W A : List ℕ) : Prop :=
  ∀ fi < F.length, ∀ i < (F.getD fi []).length, ValidChord G (F.getD fi []) i →
    A.getD (5 * (F.length + fi) + i) 0 < W.length ∧
    ChordLocal G (F.getD fi []) i (decodeN (W.getD (A.getD (5 * (F.length + fi) + i) 0) 0))

instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (F : List (List (Fin n))) (W A : List ℕ) :
    Decidable (CoverD G F W A) := by unfold CoverD; infer_instance
instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (F : List (List (Fin n))) (W A : List ℕ) :
    Decidable (CoverE G F W A) := by unfold CoverE; infer_instance

/-- Assembling `K4BaseGoal` from witness codes `W` (each checked `FaceOK`) and a table `A`
assigning a witness to each placement (`5 fi + i` for (d), `5 (|F| + fi) + i` for (e)). -/
theorem goal_of_cover (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (F : List (List (Fin n)))
    (W A : List ℕ) (hL : ∀ j < W.length, FaceOK G F (decodeN (W.getD j 0)))
    (hD : CoverD G F W A) (hE : CoverE G F W A) :
    K4BaseGoal G F := by
  have hmem : ∀ f ∈ F, ∃ fi < F.length, F.getD fi [] = f := by
    intro f hf
    obtain ⟨fi, hfi, rfl⟩ := List.mem_iff_getElem.1 hf
    exact ⟨fi, hfi, by simp [List.getD_eq_getElem?_getD, hfi]⟩
  refine ⟨fun f hf i hi => ?_, fun f hf i hi hv => ?_⟩
  · obtain ⟨fi, hfi, rfl⟩ := hmem f hf
    obtain ⟨h1, h2⟩ := hD fi hfi i hi
    exact ⟨_, hL _ h1, h2⟩
  · obtain ⟨fi, hfi, rfl⟩ := hmem f hf
    obtain ⟨h1, h2⟩ := hE fi hfi i hi hv
    exact ⟨_, hL _ h1, h2.placementE (hL _ h1).2.1⟩

end WRPlanar.LemmaFK4
