import CycleBound

/-!
# Theorem G(i): the fan-sun family `G_j`

`G_j` (`j ≥ 1`) has a hub `h`, a rim path `r_0 … r_{2j+1}` all adjacent to `h`, ears
`e_i` (`i` odd, `1 ≤ i ≤ 2j-1`) adjacent to `r_i, r_{i+1}`, the ear path
`e_1 e_3 … e_{2j-1}`, and a vertex `c` adjacent to `r_0`, `r_{2j+1}` and `e_1`.
Here ears are indexed by `t = 0, …, j-1` (`e t` is the ear on the rim edge
`r_{2t+1} r_{2t+2}`), and we write `j = n + 1`.

**Theorem.** `G_j` is not semi-transitively orientable, for every `j ≥ 1`.

The proof is the circulation argument, done directly with arc signs. Put
`A i = σ(h, r_i)`, `B i = σ(r_i, r_{i+1})`, `φ i = A i + B i - A (i+1)` (the fan
triangle `h r_i r_{i+1}`). The non-clique 4-cycles
* `h r_i r_{i+1} r_{i+2}` give `φ (i+1) = - φ i` (linked fan triangles alternate),
* `h r_{2t+1} e_t r_{2t+2}`, `e_t r_{2t+2} r_{2t+3} e_{t+1}`, `c r_0 r_1 e_0`,
  `c r_{2j+1} h r_0` all have circulation `0` (Lemma 1, non-clique form).
Summing, the outer face `c e_0 … e_{j-1} r_{2j} r_{2j+1}` (length `j + 3`) has
circulation `(j + 1) · φ 0`, which is odd times `j + 1`, so of absolute value
`≥ j + 1`. But it is a closed walk of length `j + 3` with the non-adjacent pair
`c, r_{2j}`, so by Lemma 1.1 its circulation is at most `j - 1` in absolute value.

`fanSun_not_semiTransitivelyOrientable` is stated for any graph containing the
configuration (only the listed adjacencies and non-adjacencies are used);
`fanSunGraph_not_semiTransitivelyOrientable` applies it to the explicit `G_j`.
-/

namespace WRPlanar

open Finset

variable {V : Type*} {G : SimpleGraph V} {D : V → V → Prop}

theorem pathSum_append_cons {M : Type*} [AddCommMonoid M] (g : V → V → M) :
    ∀ (L : List V) (hL : L ≠ []) (b : V) (R : List V),
    pathSum g (L ++ b :: R) = pathSum g L + g (L.getLast hL) b + pathSum g (b :: R)
  | [a], _, b, R => by simp [pathSum]
  | a :: a' :: L, _, b, R => by
    have := pathSum_append_cons g (a' :: L) (by simp) b R
    simp only [List.cons_append] at this ⊢
    simp only [pathSum, this, List.getLast_cons_cons]
    abel

theorem pathSum_map_range {M : Type*} [AddCommMonoid M] (g : V → V → M) (e : ℕ → V) :
    ∀ m : ℕ, pathSum g ((List.range (m + 1)).map e) = ∑ t ∈ range m, g (e t) (e (t + 1))
  | 0 => by simp [pathSum]
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton,
      pathSum_append_cons g _ (by simp), pathSum_map_range g e m, sum_range_succ]
    simp [pathSum]

theorem isChain_map_range {R : V → V → Prop} (e : ℕ → V) :
    ∀ m : ℕ, (∀ t < m, R (e t) (e (t + 1))) → ((List.range (m + 1)).map e).IsChain R
  | 0, _ => by simp
  | m + 1, h => by
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine List.IsChain.append (isChain_map_range e m fun t ht => h t (by omega))
      (List.IsChain.singleton _) ?_
    intro x hx y hy
    simp [List.getLast?_range] at hx hy
    rw [← hx, ← hy]; exact h m (by omega)

/-- The linear algebra of Theorem G(i). `A i = σ(h, r_i)`, `B i = σ(r_i, r_{i+1})`,
`X t = σ(r_{2t+1}, e_t)`, `Y t = σ(e_t, r_{2t+2})`, `P t = σ(e_t, e_{t+1})`, `cr0 = σ(c, r_0)`,
`ce0 = σ(c, e_0)`, `cr3 = σ(c, r_{2n+3})`. The hypotheses are the zero circulations of the
non-clique 4-cycles; the conclusion is the circulation of the outer face. -/
theorem fanSun_algebra (n : ℕ) (A B X Y P : ℕ → ℤ) (cr0 ce0 cr3 : ℤ)
    (f1 : ∀ i ≤ 2 * n + 1, A i + B i + B (i + 1) - A (i + 2) = 0)
    (f2 : ∀ t ≤ n, A (2 * t + 1) + X t + Y t - A (2 * t + 2) = 0)
    (f3 : ∀ t < n, Y t + B (2 * t + 2) + X (t + 1) - P t = 0)
    (f4 : cr0 + B 0 + X 0 - ce0 = 0)
    (f5 : cr3 - A (2 * n + 3) + A 0 - cr0 = 0) :
    ce0 + ∑ t ∈ range n, P t + Y n + B (2 * n + 2) - cr3 =
      (n + 2) * (A 0 + B 0 - A 1) := by
  -- linked fan triangles alternate: the even ones all equal the first
  have even : ∀ t ≤ n + 1, A (2 * t) + B (2 * t) - A (2 * t + 1) = A 0 + B 0 - A 1 := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have h1 := f1 (2 * t) (by omega)
      have h2 := f1 (2 * t + 1) (by omega)
      have ih := ih (by omega)
      rw [show 2 * t + 1 + 1 = 2 * t + 2 by omega, show 2 * t + 1 + 2 = 2 * t + 3 by omega]
        at h2
      rw [show 2 * t + 2 = 2 * t + 2 by rfl] at h1
      rw [show 2 * (t + 1) = 2 * t + 2 by omega, show 2 * t + 2 + 1 = 2 * t + 3 by omega]
      linarith
  have tele : ∀ m ≤ n, ce0 + ∑ t ∈ range m, P t + Y m =
      cr0 + B 0 - A 1 + A (2 * m + 2) + m * (A 0 + B 0 - A 1) := by
    intro m hm
    induction m with
    | zero =>
      have := f2 0 (by omega)
      simp only [range_zero, sum_empty, CharP.cast_eq_zero, zero_mul, add_zero, mul_zero]
        at this ⊢
      linarith
    | succ m ih =>
      have ih := ih (by omega)
      have g3 := f3 m (by omega)
      have g2 := f2 (m + 1) hm
      have gφ := even (m + 1) (by omega)
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, show 2 * (m + 1) + 2 = 2 * m + 4 by omega]
        at g2
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, show 2 * m + 2 + 1 = 2 * m + 3 by omega] at gφ
      rw [show 2 * (m + 1) + 2 = 2 * m + 4 by omega, sum_range_succ]
      push_cast
      linarith
  have := tele n le_rfl
  have gφ := even (n + 1) le_rfl
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, show 2 * n + 2 + 1 = 2 * n + 3 by omega] at gφ
  linarith

/-- **Theorem G(i), abstract form.** Any graph containing the fan-sun configuration
`G_{n+1}` (hub `h`, rim `r 0 … r (2n+3)`, ears `e 0 … e n`, apex `c`) with the listed
adjacencies and non-adjacencies is not semi-transitively orientable. -/
theorem fanSun_not_semiTransitivelyOrientable (n : ℕ) (h c : V) (r e : ℕ → V)
    (hr : ∀ i ≤ 2 * n + 3, G.Adj h (r i))
    (hrr : ∀ i ≤ 2 * n + 2, G.Adj (r i) (r (i + 1)))
    (hnrr : ∀ i ≤ 2 * n + 1, ¬ G.Adj (r i) (r (i + 2)))
    (he1 : ∀ t ≤ n, G.Adj (e t) (r (2 * t + 1)))
    (he2 : ∀ t ≤ n, G.Adj (e t) (r (2 * t + 2)))
    (hne : ∀ t ≤ n, ¬ G.Adj h (e t))
    (hee : ∀ t < n, G.Adj (e t) (e (t + 1)))
    (hnq : ∀ t < n, ¬ G.Adj (e t) (r (2 * t + 3)))
    (hc0 : G.Adj c (r 0)) (hc1 : G.Adj c (r (2 * n + 3))) (hce : G.Adj c (e 0))
    (hnc1 : ¬ G.Adj c (r 1)) (hnch : ¬ G.Adj c h)
    (hnO : ¬ G.Adj c (r (2 * n + 2))) (hcO : c ≠ r (2 * n + 2)) :
    ¬ IsSemiTransitivelyOrientable G := by
  rintro ⟨D, hD, hst⟩
  -- the zero-circulation 4-cycles
  have f1 : ∀ i ≤ 2 * n + 1, arcSign D h (r i) + arcSign D (r i) (r (i + 1)) +
      arcSign D (r (i + 1)) (r (i + 1 + 1)) - arcSign D h (r (i + 2)) = 0 := by
    intro i hi
    have := walkCirc_fourCycle hD hst (a := h) (b := r i) (c := r (i + 1)) (d := r (i + 2))
      ⟨hr i (by omega), hrr i (by omega), hrr (i + 1) (by omega), (hr _ (by omega)).symm,
        Or.inr (hnrr i hi)⟩
    rw [walkCirc_four, arcSign_swap hD (hr _ (by omega))] at this
    rw [← this]; ring
  have f2 : ∀ t ≤ n, arcSign D h (r (2 * t + 1)) + arcSign D (r (2 * t + 1)) (e t) +
      arcSign D (e t) (r (2 * t + 2)) - arcSign D h (r (2 * t + 2)) = 0 := by
    intro t ht
    have := walkCirc_fourCycle hD hst (a := h) (b := r (2 * t + 1)) (c := e t)
      (d := r (2 * t + 2))
      ⟨hr _ (by omega), (he1 t ht).symm, he2 t ht, (hr _ (by omega)).symm,
        Or.inl (hne t ht)⟩
    rw [walkCirc_four, arcSign_swap hD (hr _ (by omega))] at this
    rw [← this]; ring
  have f3 : ∀ t < n, arcSign D (e t) (r (2 * t + 2)) +
      arcSign D (r (2 * t + 2)) (r (2 * t + 2 + 1)) +
      arcSign D (r (2 * (t + 1) + 1)) (e (t + 1)) - arcSign D (e t) (e (t + 1)) = 0 := by
    intro t ht
    have e3 : 2 * (t + 1) + 1 = 2 * t + 2 + 1 := by ring
    have := walkCirc_fourCycle hD hst (a := e t) (b := r (2 * t + 2)) (c := r (2 * t + 2 + 1))
      (d := e (t + 1))
      ⟨he2 t (by omega), hrr _ (by omega), (e3 ▸ he1 (t + 1) (by omega)).symm,
        (hee t ht).symm, Or.inl (hnq t ht)⟩
    rw [walkCirc_four, arcSign_swap hD (hee t ht)] at this
    rw [e3, ← this]; ring
  have f4 : arcSign D c (r 0) + arcSign D (r 0) (r (0 + 1)) + arcSign D (r (2 * 0 + 1)) (e 0)
      - arcSign D c (e 0) = 0 := by
    have := walkCirc_fourCycle hD hst (a := c) (b := r 0) (c := r 1) (d := e 0)
      ⟨hc0, hrr 0 (by omega), (he1 0 (by omega)).symm, hce.symm, Or.inl hnc1⟩
    rw [walkCirc_four, arcSign_swap hD hce] at this
    rw [← this]; ring
  have f5 : arcSign D c (r (2 * n + 3)) - arcSign D h (r (2 * n + 3)) + arcSign D h (r 0)
      - arcSign D c (r 0) = 0 := by
    have := walkCirc_fourCycle hD hst (a := c) (b := r (2 * n + 3)) (c := h) (d := r 0)
      ⟨hc1, (hr _ le_rfl).symm, hr 0 (by omega), hc0.symm, Or.inl hnch⟩
    rw [walkCirc_four, arcSign_swap hD (hr _ le_rfl), arcSign_swap hD hc0] at this
    rw [← this]; ring
  have alg := fanSun_algebra n (fun i => arcSign D h (r i))
    (fun i => arcSign D (r i) (r (i + 1))) (fun t => arcSign D (r (2 * t + 1)) (e t))
    (fun t => arcSign D (e t) (r (2 * t + 2))) (fun t => arcSign D (e t) (e (t + 1)))
    (arcSign D c (r 0)) (arcSign D c (e 0)) (arcSign D c (r (2 * n + 3))) f1 f2 f3 f4 f5
  set φ : ℤ := arcSign D h (r 0) + arcSign D (r 0) (r (0 + 1)) - arcSign D h (r 1) with hφ
  -- the outer face
  set L : List V := (List.range (n + 1)).map e with hL
  have hLne : L ≠ [] := by simp [hL]
  have hLlast : L.getLast hLne = e n := by simp [hL]
  have hcirc : walkCirc D (c :: (L ++ [r (2 * n + 2), r (2 * n + 3)])) = (n + 2) * φ := by
    rw [walkCirc_eq_pathSum, ← alg]
    have hc : c :: (L ++ [r (2 * n + 2), r (2 * n + 3)] ++ [c]) =
        (c :: L) ++ r (2 * n + 2) :: [r (2 * n + 3), c] := by simp
    have hL0 : L = e 0 :: ((List.range n).map (fun t => e (t + 1))) := by
      simp [hL, List.range_succ_eq_map]
    have hcL : pathSum (arcSign D) (c :: L) = arcSign D c (e 0) + pathSum (arcSign D) L := by
      rw [hL0]; rfl
    have hlast : (c :: L).getLast (by simp) = e n := by
      rw [List.getLast_cons hLne, hLlast]
    rw [hc, pathSum_append_cons (arcSign D) (c :: L) (by simp), hlast, hcL, hL,
      pathSum_map_range]
    simp only [pathSum, add_zero]
    rw [arcSign_swap hD hc1.symm]
    ring
  -- Lemma 1.1 bound for the outer face
  have hW : (c :: (L ++ [r (2 * n + 2), r (2 * n + 3)]) ++ [c]).IsChain G.Adj := by
    have hLc : L.IsChain G.Adj := isChain_map_range e n hee
    have : c :: (L ++ [r (2 * n + 2), r (2 * n + 3)]) ++ [c] =
        (c :: L) ++ [r (2 * n + 2), r (2 * n + 3), c] := by simp
    rw [this]
    refine List.IsChain.append ?_ ?_ ?_
    · rw [List.isChain_cons]
      refine ⟨fun y hy => ?_, hLc⟩
      simp [hL, List.head?_range] at hy
      rw [← hy]; exact hce
    · simp [hrr _ (le_refl _), hc1.symm]
    · intro x hx y hy
      have hx' : x = e n := by
        rw [List.getLast?_cons, hL] at hx
        simp [List.getLast?_range] at hx
        exact hx.symm
      simp at hy; rw [hx', ← hy]; exact he2 n le_rfl
  have hbound := abs_walkCirc_le_nonclique hD hst hW (by simp [hL]) (x := c)
    (y := r (2 * n + 2)) (by simp) (by simp) hcO hnO
  rw [hcirc] at hbound
  have hlen : ((L ++ [r (2 * n + 2), r (2 * n + 3)]).length : ℤ) = n + 3 := by
    simp [hL]; ring
  rw [hlen] at hbound
  -- `φ` is odd
  have hodd : φ ≠ 0 := by
    rw [hφ]
    rcases arcSign_cases (D := D) h (r 0) with h1 | h1 <;>
    rcases arcSign_cases (D := D) (r 0) (r (0 + 1)) with h2 | h2 <;>
    rcases arcSign_cases (D := D) h (r 1) with h3 | h3 <;>
    · rw [h1, h2, h3]; norm_num
  rw [abs_mul] at hbound
  have : (1 : ℤ) ≤ |φ| := Int.one_le_abs hodd
  have h2 : |((n : ℤ) + 2)| = n + 2 := abs_of_nonneg (by positivity)
  rw [h2] at hbound
  nlinarith

/-! ### The explicit graph `G_{n+1}` -/

/-- Vertices of `G_{n+1}`: hub, rim `r_0 … r_{2n+3}`, ears `e_0 … e_n` (ear `e_t` sits on the
rim edge `r_{2t+1} r_{2t+2}`), and the apex `c`. -/
inductive FanSunVertex (n : ℕ)
  | hub
  | rim (i : Fin (2 * n + 4))
  | ear (t : Fin (n + 1))
  | apex
  deriving DecidableEq

namespace FanSunVertex

/-- The edges of `G_{n+1}`, each listed in one direction. -/
def rel (n : ℕ) : FanSunVertex n → FanSunVertex n → Prop
  | hub, rim _ => True
  | rim i, rim i' => i'.val = i.val + 1
  | ear t, rim i => i.val = 2 * t.val + 1 ∨ i.val = 2 * t.val + 2
  | ear t, ear t' => t'.val = t.val + 1
  | apex, rim i => i.val = 0 ∨ i.val = 2 * n + 3
  | apex, ear t => t.val = 0
  | _, _ => False

/-- Rim vertex `r_i` (junk value `hub` out of range). -/
def r (n i : ℕ) : FanSunVertex n := if h : i < 2 * n + 4 then rim ⟨i, h⟩ else hub

/-- Ear `e_t` (junk value `hub` out of range). -/
def e (n t : ℕ) : FanSunVertex n := if h : t < n + 1 then ear ⟨t, h⟩ else hub

theorem r_eq {n i : ℕ} (h : i < 2 * n + 4) : r n i = rim ⟨i, h⟩ := by simp [r, h]

theorem e_eq {n t : ℕ} (h : t < n + 1) : e n t = ear ⟨t, h⟩ := by simp [e, h]

end FanSunVertex

open FanSunVertex in
/-- The fan-sun graph `G_j` with `j = n + 1`. -/
def fanSunGraph (n : ℕ) : SimpleGraph (FanSunVertex n) := SimpleGraph.fromRel (FanSunVertex.rel n)

open FanSunVertex in
/-- **Theorem G(i).** For every `j = n + 1 ≥ 1`, the fan-sun graph `G_j` is not
semi-transitively orientable. -/
theorem fanSunGraph_not_semiTransitivelyOrientable (n : ℕ) :
    ¬ IsSemiTransitivelyOrientable (fanSunGraph n) := by
  refine fanSun_not_semiTransitivelyOrientable n hub apex (r n) (e n) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [r_eq (by omega)]; simp [fanSunGraph, rel]
  · intro i hi; rw [r_eq (by omega), r_eq (by omega)]; simp [fanSunGraph, rel]
  · intro i hi; rw [r_eq (by omega), r_eq (by omega)]; simp [fanSunGraph, rel]; omega
  · intro t ht; rw [e_eq (by omega), r_eq (by omega)]; simp [fanSunGraph, rel]
  · intro t ht; rw [e_eq (by omega), r_eq (by omega)]; simp [fanSunGraph, rel]
  · intro t ht; rw [e_eq (by omega)]; simp [fanSunGraph, rel]
  · intro t ht; rw [e_eq (by omega), e_eq (by omega)]; simp [fanSunGraph, rel]
  · intro t ht; rw [e_eq (by omega), r_eq (by omega)]; simp [fanSunGraph, rel]
  · rw [r_eq (by omega)]; simp [fanSunGraph, rel]
  · rw [r_eq (by omega)]; simp [fanSunGraph, rel]
  · rw [e_eq (by omega)]; simp [fanSunGraph, rel]
  · rw [r_eq (by omega)]; simp [fanSunGraph, rel]
  · simp [fanSunGraph, rel]
  · rw [r_eq (by omega)]; simp [fanSunGraph, rel]
  · rw [r_eq (by omega)]; simp

end WRPlanar
