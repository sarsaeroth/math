import FourCycle
import SunLemma
import Mathlib.Algebra.BigOperators.Pi

/-!
# The circulation theorem

Oriented 1-chains are functions `χ : V → V → ℤ`. The 1-chain of a closed walk
`[v₀, …, vₖ₋₁]` is the sum over its consecutive (cyclic) pairs `(u, v)` of
`[u → v] - [v → u]`; its value at `(u, v)` is the number of traversals `u → v`
minus the number of traversals `v → u`. The circulation of a chain with respect
to `D` is `∑ u, ∑ v, if D u v then χ u v else 0`; it is additive, and on the chain
of a closed walk in `G` it equals the walk circulation `walkCirc`.

**Theorem.** If the hexagon of an induced 3-sun is, as a 1-chain, an integer
combination of induced 4-cycles of `G`, then `G` has no semi-transitive
orientation (so, by Halldórsson–Kitaev–Pyatkin, is not word-representable).
-/

namespace WRPlanar

open Finset

variable {V : Type*} {G : SimpleGraph V} {D : V → V → Prop}

theorem map_pathSum {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] (φ : M →+ N)
    (f : V → V → M) : ∀ l : List V, φ (pathSum f l) = pathSum (fun a b => φ (f a b)) l
  | [] => by simp [pathSum]
  | [a] => by simp [pathSum]
  | a :: b :: l => by simp [pathSum, map_pathSum φ f (b :: l)]

theorem pathSum_congr {M : Type*} [AddCommMonoid M] {f g : V → V → M}
    (hfg : ∀ x y, G.Adj x y → f x y = g x y) : ∀ l : List V, l.IsChain G.Adj →
    pathSum f l = pathSum g l
  | [], _ => by simp [pathSum]
  | [a], _ => by simp [pathSum]
  | a :: b :: l, h => by
    simp only [List.isChain_cons_cons] at h
    simp [pathSum, hfg a b h.1, pathSum_congr hfg (b :: l) h.2]

variable [Fintype V] [DecidableEq V]

/-- The indicator chain of the ordered pair `(x, y)`. -/
def pairChain (x y : V) : V → V → ℤ :=
  fun u v => if u = x ∧ v = y then 1 else 0

/-- The chain of one traversal `x → y`. -/
def edgeChain (x y : V) : V → V → ℤ :=
  pairChain x y - pairChain y x

/-- The 1-chain of a closed walk: traversals `u → v` minus traversals `v → u`. -/
def walkChain (p : List V) : V → V → ℤ :=
  cycleSum edgeChain p

open Classical in
/-- Circulation of a 1-chain with respect to `D`. -/
noncomputable def chainCirc (D : V → V → Prop) (χ : V → V → ℤ) : ℤ :=
  ∑ u, ∑ v, if D u v then χ u v else 0

/-- `chainCirc D` as an additive map. -/
noncomputable def chainCircHom (D : V → V → Prop) : (V → V → ℤ) →+ ℤ where
  toFun := chainCirc D
  map_zero' := by simp [chainCirc]
  map_add' χ ψ := by
    classical
    simp only [chainCirc, Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    split_ifs <;> simp

omit [DecidableEq V] in
theorem chainCircHom_apply (χ : V → V → ℤ) : chainCircHom D χ = chainCirc D χ := rfl

theorem chainCirc_pairChain (x y : V) :
    chainCirc D (pairChain x y) = by classical exact if D x y then 1 else 0 := by
  classical
  simp only [chainCirc, pairChain]
  have : ∀ u v, (if D u v then (if u = x ∧ v = y then (1 : ℤ) else 0) else 0) =
      if u = x then (if v = y then (if D x y then 1 else 0) else 0) else 0 := by
    intro u v
    by_cases hu : u = x <;> by_cases hv : v = y <;> simp [hu, hv]
  simp only [this]
  simp [Finset.sum_ite_eq', Finset.sum_ite_irrel]

theorem chainCirc_edgeChain (hD : IsOrientation G D) {x y : V} (h : G.Adj x y) :
    chainCircHom D (edgeChain x y) = arcSign D x y := by
  classical
  rw [edgeChain, map_sub, chainCircHom_apply, chainCircHom_apply, chainCirc_pairChain,
    chainCirc_pairChain]
  rcases hD.total h with h' | h'
  · simp [h', hD.asymm h', arcSign]
  · simp [h', hD.asymm h', arcSign]

/-- The chain circulation of a closed walk in `G` equals its walk circulation. -/
theorem chainCirc_walkChain (hD : IsOrientation G D) {a : V} {l : List V}
    (h : (a :: l ++ [a]).IsChain G.Adj) :
    chainCircHom D (walkChain (a :: l)) = walkCirc D (a :: l) := by
  simp only [walkChain, walkCirc, cycleSum]
  rw [map_pathSum]
  exact pathSum_congr (fun x y hxy => chainCirc_edgeChain hD hxy) _ h

/-- **Circulation theorem, weak form.** As `not_semiTransitivelyOrientable_of_sun_combination`,
but the 3-sun need only satisfy `IsSunHex`: `s m t` a triangle, tips adjacent to their
base vertices, and each tip non-adjacent to the opposite central vertex. -/
theorem not_semiTransitivelyOrientable_of_sunHex_combination
    {s m t p q w : V} (hS : IsSunHex G s m t p q w)
    {ι : Type*} [Fintype ι] (C : ι → Fin 4 → V)
    (hC : ∀ i, IsInducedFourCycle G (C i 0) (C i 1) (C i 2) (C i 3)) (n : ι → ℤ)
    (h : walkChain [s, p, m, q, t, w] =
      ∑ i, n i • walkChain [C i 0, C i 1, C i 2, C i 3]) :
    ¬ IsSemiTransitivelyOrientable G := by
  rintro ⟨D, hD, hst⟩
  have key := congrArg (chainCircHom D) h
  rw [map_sum] at key
  have hsum : ∀ i, chainCircHom D (n i • walkChain [C i 0, C i 1, C i 2, C i 3]) = 0 := by
    intro i
    rw [map_zsmul, chainCirc_walkChain hD, walkCirc_inducedFourCycle hD hst (hC i), smul_zero]
    have hi := hC i
    simp [hi.ab, hi.bc, hi.cd, hi.da]
  simp only [hsum, sum_const_zero] at key
  rw [chainCirc_walkChain hD (by simp [hS.ps.symm, hS.pm, hS.qm.symm, hS.qt, hS.wt.symm,
    hS.ws])] at key
  rcases walkCirc_sunHex hD hst hS with h2 | h2 <;> omega

/-- **Circulation theorem.** Suppose `G` contains an induced 3-sun whose hexagon
`s p m q t w`, as a 1-chain, is an integer combination `∑ i, n i • C i` of
1-chains of induced 4-cycles `C i` of `G`. Then `G` has no semi-transitive
orientation. -/
theorem not_semiTransitivelyOrientable_of_sun_combination
    {s m t p q w : V} (hS : IsThreeSun G s m t p q w)
    {ι : Type*} [Fintype ι] (C : ι → Fin 4 → V)
    (hC : ∀ i, IsInducedFourCycle G (C i 0) (C i 1) (C i 2) (C i 3)) (n : ι → ℤ)
    (h : walkChain [s, p, m, q, t, w] =
      ∑ i, n i • walkChain [C i 0, C i 1, C i 2, C i 3]) :
    ¬ IsSemiTransitivelyOrientable G :=
  not_semiTransitivelyOrientable_of_sunHex_combination hS.toSunHex C hC n h

end WRPlanar
