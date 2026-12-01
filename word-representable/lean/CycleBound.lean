import Circulation

/-!
# Lemma 1.1: circulation bounds for cycles

In a semi-transitive orientation, a closed walk `v₀ … v_{k-1}` in `G` has
circulation `|walkCirc| ≤ k - 2` (it has a forward and a backward arc, by
acyclicity), and `|walkCirc| ≤ k - 4` when `k ≥ 4` and two distinct vertices of
the walk are non-adjacent (exactly one backward arc would make the other `k - 1`
arcs a directed path whose ends are joined by an arc, i.e. a shortcut, so the
vertex set would be a clique). The walk circulation also has the parity of `k`.

No distinctness of the walk's vertices is needed. The special case `k = 4`
(`walkCirc_fourCycle`) is Lemma 1 without inducedness: a 4-cycle `a b c d` with
`¬ (a ~ c ∧ b ~ d)` has circulation `0`.
-/

namespace WRPlanar

variable {V : Type*} {G : SimpleGraph V} {D : V → V → Prop}

theorem arcSign_cases (u v : V) : arcSign D u v = 1 ∨ arcSign D u v = -1 := by
  unfold arcSign; split_ifs <;> simp

theorem arcSign_swap (hD : IsOrientation G D) {u v : V} (h : G.Adj u v) :
    arcSign D v u = - arcSign D u v := by
  rcases hD.total h with h' | h'
  · simp [arcSign, h', hD.asymm h']
  · simp [arcSign, h', hD.asymm h']

/-! ### Paths -/

theorem pathSum_parity : ∀ (a : V) (l : List V),
    (pathSum (arcSign D) (a :: l) - l.length) % 2 = 0
  | a, [] => by simp [pathSum]
  | a, b :: l => by
    have ih := pathSum_parity b l
    simp only [pathSum, List.length_cons, Nat.cast_add, Nat.cast_one]
    rcases arcSign_cases (D := D) a b with h | h <;> rw [h] <;> omega

theorem pathSum_le : ∀ (a : V) (l : List V), pathSum (arcSign D) (a :: l) ≤ l.length
  | a, [] => by simp [pathSum]
  | a, b :: l => by
    have ih := pathSum_le b l
    simp only [pathSum, List.length_cons, Nat.cast_add, Nat.cast_one]
    rcases arcSign_cases (D := D) a b with h | h <;> rw [h] <;> omega

theorem isChain_of_pathSum_eq : ∀ (a : V) (l : List V),
    pathSum (arcSign D) (a :: l) = l.length → (a :: l).IsChain D
  | a, [], _ => List.IsChain.singleton a
  | a, b :: l, h => by
    simp only [pathSum, List.length_cons, Nat.cast_add, Nat.cast_one] at h
    have h1 := pathSum_le (D := D) b l
    have hab : D a b := by
      by_contra hn; rw [arcSign_of_neg hn] at h; omega
    rw [arcSign_of_pos hab] at h
    exact List.IsChain.cons_cons hab (isChain_of_pathSum_eq b l (by omega))

/-- Exactly one backward pair: the path splits at it into two directed paths. -/
theorem split_of_pathSum_eq : ∀ (a : V) (l : List V),
    pathSum (arcSign D) (a :: l) + 2 = l.length →
    ∃ s₁ s₂ x y, a :: l = s₁ ++ x :: y :: s₂ ∧ (s₁ ++ [x]).IsChain D ∧
      (y :: s₂).IsChain D ∧ ¬ D x y
  | a, [], h => by simp [pathSum] at h
  | a, b :: l, h => by
    simp only [pathSum, List.length_cons, Nat.cast_add, Nat.cast_one] at h
    by_cases hab : D a b
    · rw [arcSign_of_pos hab] at h
      obtain ⟨s₁, s₂, x, y, he, h1, h2, h3⟩ := split_of_pathSum_eq b l (by omega)
      refine ⟨a :: s₁, s₂, x, y, by simp [he], ?_, h2, h3⟩
      rw [List.cons_append, List.isChain_cons]
      refine ⟨fun z hz => ?_, h1⟩
      cases s₁ with
      | nil => simp at he hz; rw [← hz, ← he.1]; exact hab
      | cons c s => simp at he hz; rw [← hz, ← he.1]; exact hab
    · rw [arcSign_of_neg hab] at h
      exact ⟨[], l, a, b, rfl, List.IsChain.singleton a,
        isChain_of_pathSum_eq b l (by omega), hab⟩

theorem transGen_of_isChain : ∀ (a b : V) (l : List V), (a :: b :: l).IsChain D →
    Relation.TransGen D a ((b :: l).getLast (by simp))
  | a, b, [], h => .single (List.isChain_cons_cons.1 h).1
  | a, b, c :: l, h => by
    rw [List.isChain_cons_cons] at h
    have := transGen_of_isChain b c l h.2
    exact Relation.TransGen.head h.1 (by simpa using this)

/-! ### Reversal -/

theorem IsOrientation.flip (hD : IsOrientation G D) : IsOrientation G (flip D) where
  adj h := (hD.adj h).symm
  total h := (hD.total h).symm
  asymm h := hD.asymm h

theorem IsSemiTransitive.flip (h : IsSemiTransitive D) : IsSemiTransitive (flip D) := by
  refine ⟨fun v hv => h.1 v (Relation.transGen_swap.1 hv), ?_⟩
  intro p hp hlen hch hD
  have hr : p.reverse ≠ [] := by simpa using hp
  have := h.2 p.reverse hr (by simpa using hlen) (List.isChain_reverse.2 hch)
    (by rw [List.head_reverse, List.getLast_reverse]; exact hD)
  exact List.pairwise_reverse.1 this

theorem pathSum_flip (hD : IsOrientation G D) : ∀ l : List V, l.IsChain G.Adj →
    pathSum (arcSign (flip D)) l = - pathSum (arcSign D) l
  | [], _ => by simp [pathSum]
  | [a], _ => by simp [pathSum]
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    simp only [pathSum]
    rw [pathSum_flip hD (b :: l) h.2]
    have : arcSign (flip D) a b = - arcSign D a b := by
      rcases hD.total h.1 with h' | h'
      · simp [arcSign, Function.flip_def, h', hD.asymm h']
      · simp [arcSign, Function.flip_def, h', hD.asymm h']
    rw [this]; ring

theorem walkCirc_flip (hD : IsOrientation G D) {a : V} {l : List V}
    (hW : (a :: l ++ [a]).IsChain G.Adj) :
    walkCirc (flip D) (a :: l) = - walkCirc D (a :: l) :=
  pathSum_flip hD _ hW

/-! ### Closed walks -/

theorem walkCirc_eq_pathSum (a : V) (l : List V) :
    walkCirc D (a :: l) = pathSum (arcSign D) (a :: (l ++ [a])) := rfl

/-- The circulation of a closed walk of length `k` has the parity of `k`. -/
theorem walkCirc_parity (a : V) (l : List V) :
    (walkCirc D (a :: l) - (l.length + 1)) % 2 = 0 := by
  have := pathSum_parity (D := D) a (l ++ [a])
  rw [walkCirc_eq_pathSum]; simpa using this

theorem walkCirc_le_aux (hst : IsSemiTransitive D) (a : V) (l : List V) :
    walkCirc D (a :: l) ≤ l.length - 1 := by
  have hle := pathSum_le (D := D) a (l ++ [a])
  have hpar := walkCirc_parity (D := D) a l
  rw [walkCirc_eq_pathSum] at hpar ⊢
  simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hle
  by_contra hlt
  have heq : pathSum (arcSign D) (a :: (l ++ [a])) = ((l ++ [a]).length : ℤ) := by
    simp; omega
  have hch := isChain_of_pathSum_eq _ _ heq
  cases l with
  | nil =>
    exact hst.1 a (.single (List.isChain_cons_cons.1 hch).1)
  | cons b l =>
    have := transGen_of_isChain a b (l ++ [a]) hch
    simp at this
    exact hst.1 a this

/-- **Lemma 1.1, first bound.** A closed walk of length `k = l.length + 1` in a
semi-transitive orientation has `|walkCirc| ≤ k - 2`. -/
theorem abs_walkCirc_le (hD : IsOrientation G D) (hst : IsSemiTransitive D)
    {a : V} {l : List V} (hW : (a :: l ++ [a]).IsChain G.Adj) :
    |walkCirc D (a :: l)| ≤ l.length - 1 := by
  have h1 := walkCirc_le_aux hst a l
  have h2 := walkCirc_le_aux hst.flip a l
  rw [walkCirc_flip hD hW] at h2
  rw [abs_le]; constructor <;> linarith

theorem walkCirc_le_nonclique_aux (hD : IsOrientation G D) (hst : IsSemiTransitive D)
    {a : V} {l : List V} (hW : (a :: l ++ [a]).IsChain G.Adj) (hlen : 3 ≤ l.length)
    {x y : V} (hx : x ∈ a :: l) (hy : y ∈ a :: l) (hxy : x ≠ y) (hn : ¬ G.Adj x y) :
    walkCirc D (a :: l) ≤ l.length - 3 := by
  have hle := walkCirc_le_aux hst a l
  have hpar := walkCirc_parity (D := D) a l
  by_contra hlt
  have heq : pathSum (arcSign D) (a :: (l ++ [a])) + 2 = ((l ++ [a]).length : ℤ) := by
    rw [← walkCirc_eq_pathSum]; simp; omega
  obtain ⟨s₁, s₂, u, w, he, h1, h2, h3⟩ := split_of_pathSum_eq a (l ++ [a]) heq
  have hP : a :: (l ++ [a]) = (s₁ ++ [u]) ++ (w :: s₂) := by simp [he]
  -- `s₁ ++ [u] = a :: t`
  obtain ⟨t, ht⟩ : ∃ t, s₁ ++ [u] = a :: t := by
    cases s₁ with
    | nil => simp at he; exact ⟨[], by simp [he.1]⟩
    | cons c s => simp at he; exact ⟨s ++ [u], by simp [he.1]⟩
  -- `w :: s₂ = r ++ [a]`
  obtain ⟨r, hr⟩ : ∃ r, w :: s₂ = r ++ [a] := by
    obtain ⟨r, z, hrz⟩ := List.eq_nil_or_concat (w :: s₂) |>.resolve_left (by simp)
    refine ⟨r, ?_⟩
    have h' : (a :: l) ++ [a] = (s₁ ++ [u] ++ r) ++ [z] := by
      rw [List.cons_append, hP, hrz]; simp
    have := (List.append_inj' h' rfl).2
    rw [hrz]; simp at this ⊢; exact this.symm
  have hadj : G.Adj u w := by
    have := hW
    rw [List.cons_append, hP] at this
    exact (List.isChain_append.1 this).2.2 u (by simp) w (by simp)
  have hwu : D w u := (hD.total hadj).resolve_left h3
  -- the rotated directed path `r ++ a :: t` from `w` to `u`
  have hR : (r ++ [a] ++ t).IsChain D := by
    refine List.IsChain.append_overlap (hr ▸ h2) ?_ (by simp)
    rw [List.singleton_append, ← ht]; exact h1
  have hRne : r ++ [a] ++ t ≠ [] := by simp
  have hhead : (r ++ [a] ++ t).head hRne = w := by
    have : (r ++ [a] ++ t).head? = some w := by
      rw [← hr]; simp
    rw [List.head?_eq_some_head hRne] at this; exact Option.some.inj this
  have hlast : (r ++ [a] ++ t).getLast hRne = u := by
    have : (r ++ [a] ++ t).getLast? = some u := by
      rw [List.append_assoc, List.singleton_append, ← ht]; simp [List.getLast?_append]
    rw [List.getLast?_eq_some_getLast hRne] at this; exact Option.some.inj this
  have hmem : ∀ z ∈ a :: l, z ∈ r ++ [a] ++ t := by
    intro z hz
    have hz' : z ∈ (s₁ ++ [u]) ++ (w :: s₂) := by rw [← hP]; simp at hz ⊢; tauto
    rw [ht, hr] at hz'
    simp at hz' ⊢; tauto
  have hlenR : 4 ≤ (r ++ [a] ++ t).length := by
    have := congrArg List.length hP
    rw [ht, hr] at this
    simp at this ⊢; omega
  have hpw := hst.2 _ hRne hlenR hR (by rw [hhead, hlast]; exact hwu)
  have : Std.Symm G.Adj := ⟨fun _ _ h => h.symm⟩
  exact hn ((hpw.imp (fun h => hD.adj h)).forall (hmem x hx) (hmem y hy) hxy)

/-- **Lemma 1.1, second bound.** If the closed walk has length `k ≥ 4` and two distinct
vertices on it are non-adjacent, then `|walkCirc| ≤ k - 4`. -/
theorem abs_walkCirc_le_nonclique (hD : IsOrientation G D) (hst : IsSemiTransitive D)
    {a : V} {l : List V} (hW : (a :: l ++ [a]).IsChain G.Adj) (hlen : 3 ≤ l.length)
    {x y : V} (hx : x ∈ a :: l) (hy : y ∈ a :: l) (hxy : x ≠ y) (hn : ¬ G.Adj x y) :
    |walkCirc D (a :: l)| ≤ l.length - 3 := by
  have h1 := walkCirc_le_nonclique_aux hD hst hW hlen hx hy hxy hn
  have h2 := walkCirc_le_nonclique_aux hD.flip hst.flip hW hlen hx hy hxy hn
  rw [walkCirc_flip hD hW] at h2
  rw [abs_le]; constructor <;> linarith

/-- A (not necessarily induced) 4-cycle that does not span a `K₄`: the four cycle
edges are present and at least one diagonal is missing. Distinctness is not
required. -/
structure IsNonCliqueFourCycle (G : SimpleGraph V) (a b c d : V) : Prop where
  ab : G.Adj a b
  bc : G.Adj b c
  cd : G.Adj c d
  da : G.Adj d a
  diag : ¬ G.Adj a c ∨ ¬ G.Adj b d

theorem IsInducedFourCycle.toNonClique {a b c d : V} (h : IsInducedFourCycle G a b c d) :
    IsNonCliqueFourCycle G a b c d := ⟨h.ab, h.bc, h.cd, h.da, Or.inl h.nac⟩

theorem IsNonCliqueFourCycle.isChain {a b c d : V} (h : IsNonCliqueFourCycle G a b c d) :
    ([a, b, c, d] ++ [a]).IsChain G.Adj := by
  simp [h.ab, h.bc, h.cd, h.da]

/-- **Lemma 1 without inducedness.** In a semi-transitive orientation every 4-cycle
`a b c d` with a missing diagonal has circulation `0`. -/
theorem walkCirc_fourCycle (hD : IsOrientation G D) (hst : IsSemiTransitive D)
    {a b c d : V} (hC : IsNonCliqueFourCycle G a b c d) :
    walkCirc D [a, b, c, d] = 0 := by
  have key : ∀ {x y : V}, x ∈ [a, b, c, d] → y ∈ [a, b, c, d] → x ≠ y → ¬ G.Adj x y →
      walkCirc D [a, b, c, d] = 0 := by
    intro x y hx hy hxy hn
    have := abs_walkCirc_le_nonclique hD hst hC.isChain (by simp) hx hy hxy hn
    simp at this; exact this
  rcases hC.diag with h | h
  · by_cases hac : a = c
    · subst hac
      rw [walkCirc_four, arcSign_swap hD hC.ab, arcSign_swap hD hC.da.symm]; ring
    · exact key (by simp) (by simp) hac h
  · by_cases hbd : b = d
    · subst hbd
      rw [walkCirc_four, arcSign_swap hD hC.bc, arcSign_swap hD hC.ab]; ring
    · exact key (by simp) (by simp) hbd h

end WRPlanar
