import FaceExtension

/-!
# The apex extension (Theorem 5, case (d))

Preprint, Theorem 6.1: `G` planar with exactly five triangles,
`K ⊆ G` 4-critical with four of them. In case (d) the fifth triangle is `p₀ c₁ c₂` with
`c₁ c₂` an edge of the boundary of a face `f₀` of `K` and the apex `p₀` inside `f₀`.

This generalizes `faceExtension_good` by allowing exactly this triangle:

* (H2′) the only triangle of `G` with a vertex outside `K` is `p₀ c₁ c₂`
  (`p₀ ∈ I f₀`, `c₁, c₂` on `∂f₀`);
* (F2) every `K`-vertex `r` off `∂f₀` adjacent to `c₁` and `c₂` has colour in the
  palette `S₀` of `f₀`, or `c c₁, c c₂` are not opposite (`c c₁ - c c₂ ≠ 2` in `ZMod 4`
  arithmetic on `Fin 4`);
* the closed face `f₀` uses colours from `S₀`, `|S₀| ≤ 3` (an instance of (H4)).

Conclusion (`apexExtension_good`): a proper colouring of `G` that is good on `K` is good on
`G`. `apexExtension_K4Free`: `G` is `K₄`-free if `K` is.

The only new 4-cycles compared with Theorem 3 are `p₀ c₁ r c₂`. If `r ∉ K`, then `r c₁ c₂`
is a triangle with a vertex outside `K`, so `r = p₀` by (H2′), impossible. If `r` lies on
`∂f₀`, the whole cycle lies in the closed face `f₀` (≤ 3 colours). Otherwise (F2) applies:
either a colour repeats in `S₀`, or the cycle is not in the bad cyclic order, because in
the pattern `0,1,2,3` opposite vertices differ by 2.

**Case (e)** (the fifth triangle `c₁ c₂ c₃` uses the chord `c₁ c₃` of a 5-face) needs no
new lemma: it is `faceExtension_good` applied to `GK ⊔ (edge c₁ c₃)` with the face `f₀`
split into the triangle and a 4-face; (E2) is the hypothesis that `c` is good on that
graph, and (H2) holds because all five triangles are now in the core.
-/

set_option linter.flexible false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

namespace WRPlanar

variable {V F : Type*}

/-- In the cyclic pattern `0,1,2,3`, opposite positions differ by `2`. -/
theorem CycPat.opp {k₀ k₁ k₂ k₃ : Fin 4} (h : CycPat k₀ k₁ k₂ k₃) :
    k₁ - k₃ = 2 ∧ k₀ - k₂ = 2 := by
  revert h; revert k₀ k₁ k₂ k₃; decide

variable {G GK : SimpleGraph V} {K : Set V} {c : V → Fin 4}

section
variable (FD : FaceData G GK K F) (hGK : GK ≤ G) (hsupp : ∀ u v, GK.Adj u v → u ∈ K)
  (hind : ∀ u v, u ∈ K → v ∈ K → G.Adj u v → GK.Adj u v)
  (hc : IsProperColouring G c)
  (H4 : ∀ f, ∃ S : Finset (Fin 4), S.card ≤ 3 ∧ ∀ u, (u ∈ FD.I f ∨ ∃ i, u = FD.bd f i) → c u ∈ S)

include hGK hc H4 in
/-- `FaceData.middle` with the non-adjacency of `q, s` given directly. -/
theorem FaceData.middle' (f : F) {p q s : V} (hp : p ∈ FD.I f)
    (hq : ∃ i, q = FD.bd f i) (hs : ∃ j, s = FD.bd f j) (hpq : G.Adj p q) (hps : G.Adj p s)
    (hqs : c q ≠ c s) (hn : ¬ G.Adj q s) : ∃ m, GK.Adj q m ∧ GK.Adj m s ∧ c m = c p := by
  obtain ⟨i, rfl⟩ := hq
  obtain ⟨j, rfl⟩ := hs
  have hij : i ≠ j := by rintro rfl; exact hqs rfl
  obtain ⟨k, hk1, hk2⟩ := cycle_common_nbr (FD.len_le f)
    (A := fun i j => GK.Adj (FD.bd f i) (FD.bd f j)) (fun _ _ h => h.symm) (FD.bd_adj f) i j hij
    (fun h => hn (hGK h))
  obtain ⟨S, hS, hSm⟩ := H4 f
  refine ⟨FD.bd f k, hk1, hk2, third_colour hS (hSm _ (Or.inr ⟨i, rfl⟩))
    (hSm _ (Or.inr ⟨j, rfl⟩)) (hSm _ (Or.inr ⟨k, rfl⟩)) (hSm _ (Or.inl hp)) hqs
    (hc (hGK hk1)).symm (hc (hGK hk2)) (hc hpq) (hc hps)⟩

variable {f₀ : F} {p₀ c₁ c₂ : V} (hp₀ : p₀ ∈ FD.I f₀) (hc₁ : ∃ i, c₁ = FD.bd f₀ i)
  (hc₂ : ∃ i, c₂ = FD.bd f₀ i)
  (H2' : ∀ p q s, p ∉ K → G.Adj p q → G.Adj p s → G.Adj q s →
    p = p₀ ∧ ((q = c₁ ∧ s = c₂) ∨ (q = c₂ ∧ s = c₁)))
  {S₀ : Finset (Fin 4)} (hS₀ : S₀.card ≤ 3)
  (hS₀m : ∀ u, (u ∈ FD.I f₀ ∨ ∃ i, u = FD.bd f₀ i) → c u ∈ S₀)
  (F2 : ∀ r, r ∈ K → G.Adj r c₁ → G.Adj r c₂ → (¬ ∃ i, r = FD.bd f₀ i) →
    c r ∈ S₀ ∨ c c₁ - c c₂ ≠ 2)

omit hp₀ in
private theorem fin4_sub_two : ∀ a b : Fin 4, a - b = 2 → b - a = 2 := by decide

include hp₀ hc₁ hc₂ H2' hS₀ hS₀m F2 in
/-- The new 4-cycles: `p₀ q r s` with `{q, s} = {c₁, c₂}` does not carry the pattern. -/
theorem apex_cycle {q r s : V} (hqs : (q = c₁ ∧ s = c₂) ∨ (q = c₂ ∧ s = c₁))
    (hadj : G.Adj q s) (h2 : G.Adj q r) (h3 : G.Adj r s)
    (hpat : CycPat (c p₀) (c q) (c r) (c s)) : False := by
  obtain ⟨-, d2, -, -, -, -⟩ := hpat.distinct
  have hq0 : c q ∈ S₀ := by
    rcases hqs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hS₀m _ (Or.inr hc₁)
    · exact hS₀m _ (Or.inr hc₂)
  have hs0 : c s ∈ S₀ := by
    rcases hqs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hS₀m _ (Or.inr hc₂)
    · exact hS₀m _ (Or.inr hc₁)
  have hp0 : c p₀ ∈ S₀ := hS₀m _ (Or.inl hp₀)
  have hrc : G.Adj r c₁ ∧ G.Adj r c₂ := by
    rcases hqs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h2.symm, h3⟩
    · exact ⟨h3, h2.symm⟩
  by_cases hrK : r ∈ K
  · have hr0 : c r ∈ S₀ ∨ c c₁ - c c₂ ≠ 2 := by
      by_cases hrb : ∃ i, r = FD.bd f₀ i
      · exact Or.inl (hS₀m _ (Or.inr hrb))
      · exact F2 r hrK hrc.1 hrc.2 hrb
    rcases hr0 with hr0 | hopp
    · exact not_four_in_palette hS₀ hp0 hq0 hr0 hs0 hpat
    · apply hopp
      have := hpat.opp.1
      rcases hqs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact this
      · exact fin4_sub_two _ _ this
  · -- `r c₁ c₂` would be a second triangle with a vertex outside `K`
    obtain ⟨rfl, -⟩ := H2' r q s hrK h2.symm h3 hadj
    exact d2 rfl

include hGK hsupp hind hc H4 hp₀ hc₁ hc₂ H2' hS₀ hS₀m F2 in
/-- Core of the case analysis with the apex: a patterned 4-cycle `p q r s` cannot have
`p ∉ K`, provided `c` is good on `GK`. -/
theorem FaceData.apex_core (hgK : IsGoodColouring GK c) {p q r s : V}
    (h1 : G.Adj p q) (h2 : G.Adj q r) (h3 : G.Adj r s) (h4 : G.Adj s p)
    (hpat : CycPat (c p) (c q) (c r) (c s)) (hpK : p ∉ K) : False := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hpat.distinct
  obtain ⟨f, hpf⟩ := FD.cover p hpK
  have hq := FD.H1 f p q hpf h1
  have hs := FD.H1 f p s hpf h4.symm
  by_cases hr : r ∈ FD.I f ∨ ∃ i, r = FD.bd f i
  · obtain ⟨S, hS, hSm⟩ := H4 f
    exact not_four_in_palette hS (hSm p (Or.inl hpf)) (hSm q hq) (hSm r hr) (hSm s hs) hpat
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
  by_cases hqs : G.Adj q s
  · -- the apex triangle
    obtain ⟨rfl, h⟩ := H2' p q s hpK h1 h4.symm hqs
    exact apex_cycle FD hp₀ hc₁ hc₂ H2' hS₀ hS₀m F2 h hqs h2 h3 hpat
  obtain ⟨m, hqm, hms, hcm⟩ := FD.middle' hGK hc H4 f hpf hq' hs' h1 h4.symm d5 hqs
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
        FD.middle' hGK hc H4 g hrg hqg hsg h2.symm h3 d5 hqs
      exact ⟨m', hm's.symm, hqm'.symm, hcm'⟩
  obtain ⟨r', hsr', hr'q, hcr'⟩ := hr'
  have hpat' : CycPat (c q) (c m) (c s) (c r') := by
    rw [hcm, hcr']; exact hpat.rot.refl
  exact hqs (hGK (hgK.chords_of_cycPat hqm hms hsr' hr'q hpat').1)

include hGK hsupp hind hc H4 hp₀ hc₁ hc₂ H2' hS₀ hS₀m F2 in
/-- **Apex-extension lemma (Theorem 5, case (d)).** As `faceExtension_good`, but `G` may
have one triangle `p₀ c₁ c₂` with a vertex outside `K` (`p₀` inside the face `f₀`, `c₁, c₂`
on its boundary), provided (F2) holds for the palette `S₀` of `f₀`. A proper colouring of
`G` that is good on `K` is good on `G`. -/
theorem apexExtension_good (hgK : IsGoodColouring GK c) : IsGoodColouring G c := by
  intro a b c' d h1 h2 h3 h4 e1 e2 e3 e4
  have hp : CycPat (c a) (c b) (c c') (c d) := by rw [e1, e2, e3, e4]; decide
  have core := fun {p q r s : V} =>
    @FaceData.apex_core V F G GK K c FD hGK hsupp hind hc H4 f₀ p₀ c₁ c₂ hp₀ hc₁ hc₂ H2' S₀
      hS₀ hS₀m F2 hgK p q r s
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

include hGK hsupp hind hc H4 hp₀ hc₁ hc₂ H2' hS₀ hS₀m F2 in
/-- Via Lemma A: under the apex-extension hypotheses, `G` is semi-transitively orientable. -/
theorem semiTransitive_of_apexExtension (hgK : IsGoodColouring GK c) :
    IsSemiTransitivelyOrientable G :=
  isSemiTransitivelyOrientable_of_goodColouring hc
    (apexExtension_good FD hGK hsupp hind hc H4 hp₀ hc₁ hc₂ H2' hS₀ hS₀m F2 hgK)

end

/-- `K₄`-freeness with one apex triangle: if `GK` is `K₄`-free, `K` is induced and the only
triangle meeting `V ∖ K` is `p₀ c₁ c₂`, then `G` is `K₄`-free. -/
theorem apexExtension_K4Free {p₀ c₁ c₂ : V}
    (hind : ∀ u v, u ∈ K → v ∈ K → G.Adj u v → GK.Adj u v)
    (H2' : ∀ p q s, p ∉ K → G.Adj p q → G.Adj p s → G.Adj q s →
      p = p₀ ∧ ((q = c₁ ∧ s = c₂) ∨ (q = c₂ ∧ s = c₁)))
    (hK4 : IsK4Free GK) : IsK4Free G := by
  -- a `K₄` with a vertex `a ∉ K` has two triangles `a b c`, `a b d` at `a` with `c ≠ d`
  have two : ∀ a b c d, a ∉ K → G.Adj a b → G.Adj a c → G.Adj a d → G.Adj b c → G.Adj b d →
      G.Adj c d → False := by
    intro a b c d ha hab hac had hbc hbd hcd
    obtain ⟨-, h1⟩ := H2' a b c ha hab hac hbc
    obtain ⟨-, h2⟩ := H2' a b d ha hab had hbd
    rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h2 with ⟨e3, e4⟩ | ⟨e3, e4⟩
    · exact hcd.ne (e2.trans e4.symm)
    · exact hbc.ne (e3.trans e2.symm)
    · exact hbc.ne (e3.trans e2.symm)
    · exact hcd.ne (e2.trans e4.symm)
  intro a b c d h1 h2 h3 h4 h5 h6
  by_cases ha : a ∈ K
  · by_cases hb : b ∈ K
    · by_cases hc : c ∈ K
      · by_cases hd : d ∈ K
        · exact hK4 a b c d (hind _ _ ha hb h1) (hind _ _ ha hc h2) (hind _ _ ha hd h3)
            (hind _ _ hb hc h4) (hind _ _ hb hd h5) (hind _ _ hc hd h6)
        · exact two d a b c hd h3.symm h5.symm h6.symm h1 h2 h4
      · exact two c a b d hc h2.symm h4.symm h6 h1 h3 h5
    · exact two b a c d hb h1.symm h4 h5 h2 h3 h6
  · exact two a b c d ha h1 h2 h3 h4 h5 h6

end WRPlanar
