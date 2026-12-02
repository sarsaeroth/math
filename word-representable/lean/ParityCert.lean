import CycleBound

/-!
# Theorem A: parity certificates

**Theorem A.** If a closed walk `W` of odd length and an integer `m ≠ 0` satisfy
`m • walkChain W = ∑ i, n i • walkChain (C i)` with every `C i` a 4-cycle that
does not span a `K₄`, then `G` is not semi-transitively orientable.

Proof: apply the circulation `chainCirc D` of a semi-transitive orientation. The
right side has circulation `0` (Lemma 1 without inducedness, `walkCirc_fourCycle`),
so `m · walkCirc D W = 0`, but the circulation of a closed walk has the parity of
its length (`walkCirc_parity`), so it is odd, hence nonzero.

Corollaries:
* the **3-sun**: a triangle with three ear tips, each non-adjacent to the opposite
  triangle vertex, whose hexagon chain is a combination of non-clique 4-cycles
  (no inducedness, no triangle counting);
* the **odd wheels** `W_k` (hub + rim cycle of odd length `k ≥ 5`).
-/

namespace WRPlanar

open Finset

variable {V : Type*} {G : SimpleGraph V} {D : V → V → Prop}

section
variable [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem edgeChain_swap (x y : V) : edgeChain y x = - edgeChain x y := by
  simp [edgeChain]

theorem chainCirc_fourCycle (hD : IsOrientation G D) (hst : IsSemiTransitive D)
    {a b c d : V} (hC : IsNonCliqueFourCycle G a b c d) :
    chainCircHom D (walkChain [a, b, c, d]) = 0 := by
  rw [chainCirc_walkChain hD hC.isChain, walkCirc_fourCycle hD hst hC]

theorem chainCirc_fourCycle_sum (hD : IsOrientation G D) (hst : IsSemiTransitive D)
    {ι : Type*} [Fintype ι] (C : ι → Fin 4 → V)
    (hC : ∀ i, IsNonCliqueFourCycle G (C i 0) (C i 1) (C i 2) (C i 3)) (n : ι → ℤ) :
    chainCircHom D (∑ i, n i • walkChain [C i 0, C i 1, C i 2, C i 3]) = 0 := by
  rw [map_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [map_zsmul, chainCirc_fourCycle hD hst (hC i), smul_zero]

omit [DecidableEq V] in
/-- **Theorem A, abstract core.** If every semi-transitive orientation gives `χ` odd
circulation and `ψ` circulation `0`, then `m • χ = ψ` with `m ≠ 0` is impossible
for a semi-transitively orientable `G`. -/
theorem not_semiTransitivelyOrientable_of_zsmul {χ ψ : V → V → ℤ} {m : ℤ} (hm : m ≠ 0)
    (hχ : ∀ D, IsOrientation G D → IsSemiTransitive D → chainCircHom D χ % 2 = 1)
    (hψ : ∀ D, IsOrientation G D → IsSemiTransitive D → chainCircHom D ψ = 0)
    (h : m • χ = ψ) : ¬ IsSemiTransitivelyOrientable G := by
  rintro ⟨D, hD, hst⟩
  have key := congrArg (chainCircHom D) h
  rw [map_zsmul, hψ D hD hst, smul_eq_mul] at key
  have h1 := hχ D hD hst
  rcases mul_eq_zero.1 key with h | h
  · exact hm h
  · rw [h] at h1; simp at h1

theorem chainCirc_walkChain_odd (hD : IsOrientation G D) {a : V} {l : List V}
    (hW : (a :: l ++ [a]).IsChain G.Adj) (hev : Even l.length) :
    chainCircHom D (walkChain (a :: l)) % 2 = 1 := by
  rw [chainCirc_walkChain hD hW]
  have := walkCirc_parity (D := D) a l
  obtain ⟨r, hr⟩ := hev
  rw [hr] at this; push_cast at this; omega

/-- **Theorem A (parity certificate).** Let `W = a :: l` be a closed walk in `G` of odd
length (`l.length` even) and `m ≠ 0`. If `m • walkChain W` is an integer combination of
chains of 4-cycles of `G` that do not span a `K₄`, then `G` is not semi-transitively
orientable. -/
theorem not_semiTransitivelyOrientable_of_parity {a : V} {l : List V}
    (hW : (a :: l ++ [a]).IsChain G.Adj) (hev : Even l.length) {m : ℤ} (hm : m ≠ 0)
    {ι : Type*} [Fintype ι] (C : ι → Fin 4 → V)
    (hC : ∀ i, IsNonCliqueFourCycle G (C i 0) (C i 1) (C i 2) (C i 3)) (n : ι → ℤ)
    (h : m • walkChain (a :: l) = ∑ i, n i • walkChain [C i 0, C i 1, C i 2, C i 3]) :
    ¬ IsSemiTransitivelyOrientable G :=
  not_semiTransitivelyOrientable_of_zsmul hm
    (fun _ hD _ => chainCirc_walkChain_odd hD hW hev)
    (fun _ hD hst => chainCirc_fourCycle_sum hD hst C hC n) h

/-! ### The 3-sun -/

omit [Fintype V] in
/-- The diamond identity: the three diamonds minus the hexagon is twice the triangle. -/
theorem walkChain_diamonds (x y z x' y' z' : V) :
    walkChain [x, z', y, z] + walkChain [y, x', z, x] + walkChain [z, y', x, y]
      - walkChain [x, z', y, x', z, y'] = (2 : ℤ) • walkChain [x, y, z] := by
  simp only [walkChain, cycleSum, pathSum, List.cons_append, List.nil_append]
  rw [two_zsmul]; abel

/-- **3-sun corollary of Theorem A.** Let `x y z` be a triangle with ear tips `z'`
(adjacent to `x, y`, not to `z`), `x'` (adjacent to `y, z`, not to `x`) and `y'`
(adjacent to `z, x`, not to `y`). If the hexagon chain `x z' y x' z y'` is an integer
combination of chains of non-clique 4-cycles, then `G` is not semi-transitively
orientable. No inducedness, distinctness or triangle count is assumed. -/
theorem not_semiTransitivelyOrientable_of_threeSun_chain {x y z x' y' z' : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x)
    (hz'x : G.Adj z' x) (hz'y : G.Adj z' y) (hz'z : ¬ G.Adj z' z)
    (hx'y : G.Adj x' y) (hx'z : G.Adj x' z) (hx'x : ¬ G.Adj x' x)
    (hy'z : G.Adj y' z) (hy'x : G.Adj y' x) (hy'y : ¬ G.Adj y' y)
    {ι : Type*} [Fintype ι] (C : ι → Fin 4 → V)
    (hC : ∀ i, IsNonCliqueFourCycle G (C i 0) (C i 1) (C i 2) (C i 3)) (n : ι → ℤ)
    (h : walkChain [x, z', y, x', z, y'] =
      ∑ i, n i • walkChain [C i 0, C i 1, C i 2, C i 3]) :
    ¬ IsSemiTransitivelyOrientable G := by
  have d1 : IsNonCliqueFourCycle G x z' y z := ⟨hz'x.symm, hz'y, hyz, hzx, Or.inr hz'z⟩
  have d2 : IsNonCliqueFourCycle G y x' z x := ⟨hx'y.symm, hx'z, hzx, hxy, Or.inr hx'x⟩
  have d3 : IsNonCliqueFourCycle G z y' x y := ⟨hy'z.symm, hy'x, hxy, hyz, Or.inr hy'y⟩
  refine not_semiTransitivelyOrientable_of_zsmul (m := 2) (by norm_num)
    (fun _ hD _ => chainCirc_walkChain_odd (l := [y, z]) hD (by simp [hxy, hyz, hzx])
      ⟨1, rfl⟩)
    (fun D hD hst => ?_) (walkChain_diamonds x y z x' y' z').symm
  rw [map_sub, map_add, map_add, chainCirc_fourCycle hD hst d1, chainCirc_fourCycle hD hst d2,
    chainCirc_fourCycle hD hst d3, h, chainCirc_fourCycle_sum hD hst C hC n]
  simp

/-- The 3-sun corollary in the `IsSunHex` notation of Proposition 5: the hexagon of a weak
3-sun is not a combination of non-clique 4-cycles in a semi-transitively orientable graph.
This extends `not_semiTransitivelyOrientable_of_sunHex_combination` from induced to
non-clique 4-cycles. -/
theorem not_semiTransitivelyOrientable_of_sunHex_nonClique
    {s m t p q w : V} (hS : IsSunHex G s m t p q w)
    {ι : Type*} [Fintype ι] (C : ι → Fin 4 → V)
    (hC : ∀ i, IsNonCliqueFourCycle G (C i 0) (C i 1) (C i 2) (C i 3)) (n : ι → ℤ)
    (h : walkChain [s, p, m, q, t, w] =
      ∑ i, n i • walkChain [C i 0, C i 1, C i 2, C i 3]) :
    ¬ IsSemiTransitivelyOrientable G :=
  not_semiTransitivelyOrientable_of_threeSun_chain hS.sm hS.mt hS.ts hS.ps hS.pm
    (fun h' => hS.npt h') hS.qm hS.qt hS.nqs hS.wt hS.ws hS.nwm C hC n h

end

/-! ### Odd wheels -/

/-- The rim relation of the wheel: hub to rim, and `i → i + 1` along the rim. -/
def wheelRel (n : ℕ) : Option (Fin (n + 1)) → Option (Fin (n + 1)) → Prop
  | none, some _ => True
  | some i, some j => j = i + 1
  | _, _ => False

/-- The wheel `W_{n+1}`: hub `none`, rim `some 0, …, some n` (a cycle of length `n + 1`). -/
def wheel (n : ℕ) : SimpleGraph (Option (Fin (n + 1))) := SimpleGraph.fromRel (wheelRel n)

theorem wheel_hub_adj (n : ℕ) (i : Fin (n + 1)) : (wheel n).Adj none (some i) := by
  simp [wheel, wheelRel]

theorem fin_one_ne_zero' {n : ℕ} (hn : 1 ≤ n) : (1 : Fin (n + 1)) ≠ 0 := by
  intro h
  rw [Fin.one_eq_zero_iff] at h; omega

theorem fin_three_ne_zero' {n : ℕ} (hn : 3 ≤ n) : (1 + (1 + 1) : Fin (n + 1)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < n + 1 by omega)] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this; omega

theorem wheel_rim_adj {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    (wheel n).Adj (some i) (some (i + 1)) := by
  have : i ≠ i + 1 := fun h => fin_one_ne_zero' hn (by simpa using h)
  simp [wheel, wheelRel, this]

theorem wheel_not_adj_two {n : ℕ} (hn : 3 ≤ n) (i : Fin (n + 1)) :
    ¬ (wheel n).Adj (some i) (some (i + 1 + 1)) := by
  have h1 : i + 1 + 1 ≠ i + 1 := fun h => fin_one_ne_zero' (n := n) (by omega) (by simpa using h)
  have h3 : i ≠ i + 1 + 1 + 1 := fun h =>
    fin_three_ne_zero' hn (by rw [add_assoc, add_assoc] at h; simpa only [left_eq_add] using h)
  simp only [wheel, wheelRel, SimpleGraph.fromRel_adj, ne_eq, Option.some.injEq, not_and,
    not_or]
  exact fun _ => ⟨h1, h3⟩

theorem sum_pm_one_mod_two {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) : (∑ i ∈ s, f i - s.card) % 2 = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha]
    push_cast
    rcases hf a with h | h <;> rw [h] <;> omega

/-- **Odd wheels.** The wheel with an odd rim of length `n + 1 ≥ 5` is not
semi-transitively orientable. By Theorem A: the `n + 1` 4-cycles
`hub, r_i, r_{i+1}, r_{i+2}` (non-clique since `r_i ≁ r_{i+2}`) sum to twice the rim. -/
theorem wheel_not_semiTransitivelyOrientable {n : ℕ} (hn : 4 ≤ n) (hev : Even n) :
    ¬ IsSemiTransitivelyOrientable (wheel n) := by
  classical
  set r : Fin (n + 1) → Option (Fin (n + 1)) := some
  have hrim : ∀ i, (wheel n).Adj (r i) (r (i + 1)) := wheel_rim_adj (by omega)
  have hC : ∀ i, IsNonCliqueFourCycle (wheel n) none (r i) (r (i + 1)) (r (i + 1 + 1)) :=
    fun i => ⟨wheel_hub_adj n i, hrim i, hrim (i + 1), (wheel_hub_adj n _).symm,
      Or.inr (wheel_not_adj_two (by omega) i)⟩
  refine not_semiTransitivelyOrientable_of_zsmul (m := 2)
    (χ := ∑ i, edgeChain (r i) (r (i + 1)))
    (ψ := ∑ i, walkChain [none, r i, r (i + 1), r (i + 1 + 1)]) (by norm_num) ?_ ?_ ?_
  · intro D hD _
    rw [map_sum]
    rw [sum_congr rfl fun i _ => chainCirc_edgeChain hD (hrim i)]
    have := sum_pm_one_mod_two (univ : Finset (Fin (n + 1)))
      (fun i => arcSign D (r i) (r (i + 1))) (fun i => arcSign_cases _ _)
    obtain ⟨k, hk⟩ := hev
    simp only [card_univ, Fintype.card_fin] at this
    have hk' : (n : ℤ) = k + k := by exact_mod_cast hk
    push_cast at this; omega
  · intro D hD hst
    rw [map_sum]
    exact sum_eq_zero fun i _ => chainCirc_fourCycle hD hst (hC i)
  · simp only [walkChain, cycleSum, pathSum, List.cons_append, List.nil_append, add_zero,
      sum_add_distrib]
    have e1 : ∑ i : Fin (n + 1), edgeChain (r (i + 1 + 1)) none =
        - ∑ i, edgeChain none (r i) := by
      have h0 := Equiv.sum_comp (Equiv.addRight (1 + 1 : Fin (n + 1)))
        (fun i => edgeChain (r i) none)
      simp only [Equiv.coe_addRight, ← add_assoc] at h0
      rw [h0, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => edgeChain_swap _ _
    have e2 : ∑ i : Fin (n + 1), edgeChain (r (i + 1)) (r (i + 1 + 1)) =
        ∑ i, edgeChain (r i) (r (i + 1)) :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1))) (fun i => edgeChain (r i) (r (i + 1)))
    rw [e1, e2, two_zsmul]; abel

end WRPlanar
