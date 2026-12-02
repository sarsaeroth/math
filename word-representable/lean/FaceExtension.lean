import GoodBasics

/-!
# The face-extension lemma (proof of Theorem 3, (iii) ⇒ (ii))

Abstract, embedding-free version of the argument in the paper. We have

* a graph `G` with a proper colouring `c : V → Fin 4`;
* a vertex set `K` with a graph `GK ≤ G` supported on `K` (the 4-critical
  subgraph), which is *induced*: every `G`-edge between `K`-vertices is a
  `GK`-edge; `c` is good on `GK`;
* a family of "faces" `f : F`, each with a boundary closed walk
  `bd f : Fin (len f) → V` of length `≤ 5` along `GK`-edges, and an interior set `I f`
  disjoint from `K`; every vertex outside `K` is in some interior;

and hypotheses

* (H1) a vertex of `I f` is adjacent only to vertices of `I f` or of `bd f`;
* (H2) no triangle of `G` contains a vertex outside `K`;
* (H4) for each face, the colours used on `I f ∪ bd f` lie in a set of at most
  three colours.

Conclusion (`faceExtension_good`): `c` is good on `G`. Also `G` is `K₄`-free if
`GK` is (`faceExtension_K4Free`).

The planarity facts justifying the hypotheses are documented in
the README. Note that `GK` need not be `K₄`-free, so the lemma covers
both the `K = K₄` case and the `K₄`-free case of the proof.
-/

set_option linter.flexible false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

namespace WRPlanar

variable {V F : Type*}

/-- On a closed walk of length `n ≤ 5`, two distinct positions that are not
joined by the relation have a common neighbour on the walk. -/
theorem cycle_common_nbr {n : ℕ} (hn : n ≤ 5) {A : Fin n → Fin n → Prop}
    (hsymm : ∀ i j, A i j → A j i) (hA : ∀ i, A i (finRotate n i)) (i j : Fin n)
    (hij : i ≠ j) (hnij : ¬ A i j) : ∃ k, A i k ∧ A k j := by
  have key : ∀ i j : Fin n, i ≠ j → j = finRotate n i ∨ i = finRotate n j ∨
      j = finRotate n (finRotate n i) ∨ i = finRotate n (finRotate n j) := by
    interval_cases n <;> decide
  rcases key i j hij with rfl | rfl | rfl | rfl
  · exact (hnij (hA i)).elim
  · exact (hnij (hsymm _ _ (hA j))).elim
  · exact ⟨_, hA i, hA _⟩
  · exact ⟨_, hsymm _ _ (hA _), hsymm _ _ (hA j)⟩

private theorem card_four : ∀ a b x y : Fin 4, a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y →
    x ≠ y → ({a, b, x, y} : Finset (Fin 4)).card = 4 := by
  intro a b x y h1 h2 h3 h4 h5 h6
  rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
    Finset.card_insert_of_notMem (by simp [h4, h5]), Finset.card_pair h6]

/-- In a palette of at most three colours, two colours differing from two given
distinct palette colours are equal. -/
theorem third_colour {S : Finset (Fin 4)} (hS : S.card ≤ 3) {a b x y : Fin 4}
    (ha : a ∈ S) (hb : b ∈ S) (hx : x ∈ S) (hy : y ∈ S) (hab : a ≠ b)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) : x = y := by
  by_contra hxy
  have hsub : ({a, b, x, y} : Finset (Fin 4)) ⊆ S := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  rw [card_four a b x y hab (Ne.symm hxa) (Ne.symm hya) (Ne.symm hxb) (Ne.symm hyb) hxy] at this
  omega

/-- Four pairwise distinct colours do not fit in a palette of at most three. -/
theorem not_four_in_palette {S : Finset (Fin 4)} (hS : S.card ≤ 3) {a b x y : Fin 4}
    (ha : a ∈ S) (hb : b ∈ S) (hx : x ∈ S) (hy : y ∈ S) (hp : CycPat a b x y) : False := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hp.distinct
  have hsub : ({a, b, x, y} : Finset (Fin 4)) ⊆ S := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  rw [card_four a b x y d1 d2 d3 d4 d5 d6] at this
  omega

/-- Abstract face structure of `G` relative to the subgraph `(K, GK)`. -/
structure FaceData (G GK : SimpleGraph V) (K : Set V) (F : Type*) where
  /-- length of the boundary walk -/
  len : F → ℕ
  /-- boundary walk of the face -/
  bd : (f : F) → Fin (len f) → V
  /-- interior of the face (vertices of `G` drawn strictly inside) -/
  I : F → Set V
  /-- faces of `K` have length at most `5` -/
  len_le : ∀ f, len f ≤ 5
  /-- consecutive boundary vertices are joined by edges of `K` -/
  bd_adj : ∀ f i, GK.Adj (bd f i) (bd f (finRotate _ i))
  /-- interiors avoid `K` -/
  I_disj : ∀ f u, u ∈ I f → u ∉ K
  /-- every vertex outside `K` lies inside some face -/
  cover : ∀ u, u ∉ K → ∃ f, u ∈ I f
  /-- (H1) interior vertices only see the closed face -/
  H1 : ∀ f p u, p ∈ I f → G.Adj p u → u ∈ I f ∨ ∃ i, u = bd f i

variable {G GK : SimpleGraph V} {K : Set V} {c : V → Fin 4}

section
variable (FD : FaceData G GK K F) (hGK : GK ≤ G) (hsupp : ∀ u v, GK.Adj u v → u ∈ K)
  (hind : ∀ u v, u ∈ K → v ∈ K → G.Adj u v → GK.Adj u v)
  (hc : IsProperColouring G c)
  (H2 : ∀ p q s, p ∉ K → G.Adj p q → G.Adj p s → ¬ G.Adj q s)
  (H4 : ∀ f, ∃ S : Finset (Fin 4), S.card ≤ 3 ∧ ∀ u, (u ∈ FD.I f ∨ ∃ i, u = FD.bd f i) → c u ∈ S)

include hsupp in
theorem FaceData.bd_mem (f : F) (i) : FD.bd f i ∈ K := hsupp _ _ (FD.bd_adj f i)

omit hsupp in
include hGK hc H2 H4 in
/-- The colour of an interior vertex `p` adjacent to two boundary vertices `q ≠ s`
of its face is the colour of a common boundary neighbour `m` of `q, s`. -/
theorem FaceData.middle (f : F) {p q s : V} (hp : p ∈ FD.I f) (hpK : p ∉ K)
    (hq : ∃ i, q = FD.bd f i) (hs : ∃ j, s = FD.bd f j) (hpq : G.Adj p q) (hps : G.Adj p s)
    (hqs : c q ≠ c s) : ∃ m, GK.Adj q m ∧ GK.Adj m s ∧ c m = c p := by
  obtain ⟨i, rfl⟩ := hq
  obtain ⟨j, rfl⟩ := hs
  have hij : i ≠ j := by rintro rfl; exact hqs rfl
  obtain ⟨k, hk1, hk2⟩ := cycle_common_nbr (FD.len_le f)
    (A := fun i j => GK.Adj (FD.bd f i) (FD.bd f j)) (fun _ _ h => h.symm) (FD.bd_adj f) i j hij (fun h => H2 p _ _ hpK hpq hps (hGK h))
  obtain ⟨S, hS, hSm⟩ := H4 f
  refine ⟨FD.bd f k, hk1, hk2, third_colour hS (hSm _ (Or.inr ⟨i, rfl⟩))
    (hSm _ (Or.inr ⟨j, rfl⟩)) (hSm _ (Or.inr ⟨k, rfl⟩)) (hSm _ (Or.inl hp)) hqs
    (hc (hGK hk1)).symm (hc (hGK hk2)) (hc hpq) (hc hps)⟩

include hGK hsupp hind hc H2 H4 in
/-- Core of the case analysis: a 4-cycle `p q r s` carrying the rainbow pattern
cannot have `p ∉ K`, provided `c` is good on `GK`. -/
theorem FaceData.core (hgK : IsGoodColouring GK c) {p q r s : V}
    (h1 : G.Adj p q) (h2 : G.Adj q r) (h3 : G.Adj r s) (h4 : G.Adj s p)
    (hpat : CycPat (c p) (c q) (c r) (c s)) (hpK : p ∉ K) : False := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hpat.distinct
  obtain ⟨f, hpf⟩ := FD.cover p hpK
  have hq := FD.H1 f p q hpf h1
  have hs := FD.H1 f p s hpf h4.symm
  by_cases hr : r ∈ FD.I f ∨ ∃ i, r = FD.bd f i
  · -- the whole cycle lies in the closed face: at most three colours
    obtain ⟨S, hS, hSm⟩ := H4 f
    exact not_four_in_palette hS (hSm p (Or.inl hpf)) (hSm q hq) (hSm r hr) (hSm s hs) hpat
  -- otherwise `q` and `s` are on the boundary of `f`
  have hq' : ∃ i, q = FD.bd f i := by
    rcases hq with hq | hq
    · exact (hr (FD.H1 f q r hq h2)).elim
    · exact hq
  have hs' : ∃ i, s = FD.bd f i := by
    rcases hs with hs | hs
    · exact (hr (FD.H1 f s r hs h3.symm)).elim
    · exact hs
  have hqK : q ∈ K := by obtain ⟨i, rfl⟩ := hq'; exact FD.bd_mem hsupp f i
  have hsK : s ∈ K := by obtain ⟨i, rfl⟩ := hs'; exact FD.bd_mem hsupp f i
  obtain ⟨m, hqm, hms, hcm⟩ := FD.middle hGK hc H2 H4 f hpf hpK hq' hs' h1 h4.symm d5
  -- the vertex opposite to `p` is replaced by a vertex of `K` of the same colour
  have hr' : ∃ r', GK.Adj s r' ∧ GK.Adj r' q ∧ c r' = c r := by
    by_cases hrK : r ∈ K
    · exact ⟨r, hind _ _ hsK hrK h3.symm, hind _ _ hrK hqK h2.symm, rfl⟩
    · obtain ⟨g, hrg⟩ := FD.cover r hrK
      have hqg : ∃ i, q = FD.bd g i := by
        rcases FD.H1 g r q hrg h2.symm with h | h
        · exact (FD.I_disj g q h hqK).elim
        · exact h
      have hsg : ∃ i, s = FD.bd g i := by
        rcases FD.H1 g r s hrg h3 with h | h
        · exact (FD.I_disj g s h hsK).elim
        · exact h
      obtain ⟨m', hqm', hm's, hcm'⟩ :=
        FD.middle hGK hc H2 H4 g hrg hrK hqg hsg h2.symm h3 d5
      exact ⟨m', hm's.symm, hqm'.symm, hcm'⟩
  obtain ⟨r', hsr', hr'q, hcr'⟩ := hr'
  have hpat' : CycPat (c q) (c m) (c s) (c r') := by
    rw [hcm, hcr']; exact hpat.rot.refl
  exact H2 p q s hpK h1 h4.symm (hGK (hgK.chords_of_cycPat hqm hms hsr' hr'q hpat').1)

include hGK hsupp hind hc H2 H4 in
/-- **Face-extension lemma.** Under (H1), (H2), (H4), induced `K` and boundary walks of
length `≤ 5`, a proper colouring of `G` that is good on `K` is good on `G`. -/
theorem faceExtension_good (hgK : IsGoodColouring GK c) : IsGoodColouring G c := by
  intro a b c' d h1 h2 h3 h4 e1 e2 e3 e4
  have hp : CycPat (c a) (c b) (c c') (c d) := by rw [e1, e2, e3, e4]; decide
  have core := fun {p q r s : V} =>
    @FaceData.core V F G GK K c FD hGK hsupp hind hc H2 H4 hgK p q r s
  by_cases ha : a ∈ K
  · by_cases hb : b ∈ K
    · by_cases hc' : c' ∈ K
      · by_cases hd : d ∈ K
        · obtain ⟨x, y⟩ := hgK a b c' d (hind _ _ ha hb h1) (hind _ _ hb hc' h2)
            (hind _ _ hc' hd h3) (hind _ _ hd ha h4) e1 e2 e3 e4
          exact ⟨hGK x, hGK y⟩
        · exact (core h4 h1 h2 h3 hp.rot.rot.rot hd).elim
      · exact (core h3 h4 h1 h2 hp.rot.rot hc').elim
    · exact (core h2 h3 h4 h1 hp.rot hb).elim
  · exact (core h1 h2 h3 h4 hp ha).elim

include hGK hsupp hind hc H2 H4 in
/-- Consequence via Lemma A: under the hypotheses of the face-extension lemma, `G` is
semi-transitively orientable. This is the (iii) ⇒ (ii) ⇒ (i) step of Theorem 3 in the
non-3-colourable case, *conditional* on the face data and on the extended colouring
(supplied in the paper by BDKLY, Lemma E, Gimbel–Thomassen and Grünbaum–Aksenov). -/
theorem semiTransitive_of_faceExtension (hgK : IsGoodColouring GK c) :
    IsSemiTransitivelyOrientable G :=
  isSemiTransitivelyOrientable_of_goodColouring hc
    (faceExtension_good FD hGK hsupp hind hc H2 H4 hgK)

end

/-- The 3-colourable case of Theorem 3, (iii) ⇒ (ii) ⇒ (i): a proper colouring avoiding a
colour is good, so the graph is semi-transitively orientable. -/
theorem semiTransitive_of_threeColouring {k : Fin 4} (hc : IsProperColouring G c)
    (hk : ∀ v, c v ≠ k) : IsSemiTransitivelyOrientable G :=
  isSemiTransitivelyOrientable_of_goodColouring hc (isGood_of_avoids hk)

/-- If `GK` is `K₄`-free, `K` is induced and no triangle meets `V ∖ K`, then `G`
is `K₄`-free. -/
theorem faceExtension_K4Free (hind : ∀ u v, u ∈ K → v ∈ K → G.Adj u v → GK.Adj u v)
    (H2 : ∀ p q s, p ∉ K → G.Adj p q → G.Adj p s → ¬ G.Adj q s) (hK4 : IsK4Free GK) :
    IsK4Free G := by
  intro a b c d h1 h2 h3 h4 h5 h6
  by_cases ha : a ∈ K
  · by_cases hb : b ∈ K
    · by_cases hc : c ∈ K
      · by_cases hd : d ∈ K
        · exact hK4 a b c d (hind _ _ ha hb h1) (hind _ _ ha hc h2) (hind _ _ ha hd h3)
            (hind _ _ hb hc h4) (hind _ _ hb hd h5) (hind _ _ hc hd h6)
        · exact H2 d a b hd h3.symm h5.symm h1
      · exact H2 c a b hc h2.symm h4.symm h1
    · exact H2 b a c hb h1.symm h4 h2
  · exact H2 a b c ha h1 h2 h4

end WRPlanar
