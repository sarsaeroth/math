import FanSun

/-!
# Theorem H: the graphs `H_j = G_j − r₀` need height `⌊j/2⌋ + 2`

Preprint, Theorem 3.2. `H_j` is the fan-sun graph `G_j` (`FanSun`) with the
rim vertex `r₀` deleted: hub `h`, rim `r_1 … r_{2j+1}` (all adjacent to `h`), ears
`e_0 … e_{j-1}` (`e_t` on the rim edge `r_{2t+1} r_{2t+2}`), the ear path, and the apex `c`
adjacent to `r_{2j+1}` and `e_0`. Write `j = n + 1`.

**Theorem H (lower bound).** In every semi-transitive orientation of `H_j` there is a
directed path on `⌊j/2⌋ + 2` (distinct) vertices.

Proof (the charge argument of the report, with arc signs as in `FanSun`):
* the non-clique 4-cycles `h r_i r_{i+1} r_{i+2}` (`1 ≤ i ≤ 2j-1`), `h r_{2t+1} e_t r_{2t+2}`
  and `e_t r_{2t+2} r_{2t+3} e_{t+1}` have circulation `0`, so the fan triangles alternate
  with value `±φ` (`φ` the circulation of `h r₁ r₂`, odd) and the outer face
  `O = c e_0 … e_{j-1} r_{2j} r_{2j+1}` (length `j + 3`) has circulation `π − j φ`, where
  `π` is the circulation of the pentagon `c e_0 r_1 h r_{2j+1}` (`heightH_algebra`);
* Lemma 1.1(b): `|π| ≤ 1` (non-adjacent `c, h`), `|circ O| ≤ j − 1` (non-adjacent `c, r_{2j}`);
  as `φ` is odd this forces `|circ O| = j − 1` (`heightH_outer_tight`: `O` is tight);
* **tight-cycle lemma** (`exists_path_of_tight`): a closed walk of length `k` with
  circulation `k − 4` has exactly two backward arcs, so a cyclic run of at least
  `⌊(k−1)/2⌋ = ⌈(k−2)/2⌉` consecutive forward arcs, i.e. a directed path on
  `⌊(k−1)/2⌋ + 1` vertices (distinct by acyclicity). For circulation `−(k−4)` apply this to
  the reversed orientation. With `k = j + 3` this gives `⌊j/2⌋ + 2` vertices.

The upper bound / word-representability of `H_j` (computed for `j ≤ 8`) is not formalized.
-/

namespace WRPlanar

open Finset

variable {V : Type*} {G : SimpleGraph V} {D : V → V → Prop}

/-! ### Directed walks in acyclic orientations are paths -/

theorem transGen_of_mem_isChain {a : V} :
    ∀ {l : List V}, (a :: l).IsChain D → ∀ x ∈ l, Relation.TransGen D a x
  | [], _, x, hx => by simp at hx
  | b :: l, h, x, hx => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .single h.1
    · exact .head h.1 (transGen_of_mem_isChain h.2 x hx)

theorem nodup_of_isChain (hac : IsAcyclic D) : ∀ {l : List V}, l.IsChain D → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    refine List.nodup_cons.2 ⟨fun ha => hac a (transGen_of_mem_isChain h a ha), ?_⟩
    exact nodup_of_isChain hac h.tail

/-! ### Runs in a cyclic Boolean sequence with at most two `false`s -/

theorem mod_cases_lt_two_mul {x k : ℕ} (h : x < 2 * k) :
    (x % k = x ∧ x < k) ∨ (x % k = x - k ∧ k ≤ x) := by
  rcases lt_or_ge x k with h1 | h1
  · exact Or.inl ⟨Nat.mod_eq_of_lt h1, h1⟩
  · refine Or.inr ⟨?_, h1⟩
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

theorem run_aux (k : ℕ) (b : ℕ → Bool) {p q : ℕ} (hpq : p < q) (hq : q < k)
    (hF : ∀ i, i < 2 * k → b i = false → i % k = p ∨ i % k = q) :
    ∃ s, ∀ i < (k - 1) / 2, b (s + i) = true := by
  by_cases hd : (k - 1) / 2 < q - p
  · refine ⟨p + 1, fun i hi => ?_⟩
    by_contra hb
    have h := hF (p + 1 + i) (by omega) (by simpa using hb)
    rcases mod_cases_lt_two_mul (x := p + 1 + i) (k := k) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1] at h <;> omega
  · refine ⟨q + 1, fun i hi => ?_⟩
    by_contra hb
    have h := hF (q + 1 + i) (by omega) (by simpa using hb)
    rcases mod_cases_lt_two_mul (x := q + 1 + i) (k := k) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1] at h <;> omega

theorem periodic_mod {α : Type*} (k : ℕ) (b : ℕ → α) (hper : ∀ i, b (i + k) = b i) (i : ℕ) :
    b i = b (i % k) := by
  conv_lhs => rw [← Nat.mod_add_div i k]
  generalize i / k = m
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]

/-- A `k`-periodic Boolean sequence (`k ≥ 2`) with at most two `false`s per period has a run of
`⌊(k−1)/2⌋` consecutive `true`s. -/
theorem exists_run (k : ℕ) (hk : 2 ≤ k) (b : ℕ → Bool) (hper : ∀ i, b (i + k) = b i)
    (hcnt : ((range k).filter fun i => b i = false).card ≤ 2) :
    ∃ s, ∀ i < (k - 1) / 2, b (s + i) = true := by
  set F := (range k).filter fun i => b i = false with hFdef
  have hmem : ∀ i, b i = false → i % k ∈ F := by
    intro i hi
    rw [hFdef, mem_filter, mem_range, ← periodic_mod k b hper]
    exact ⟨Nat.mod_lt _ (by omega), hi⟩
  have hFk : ∀ x ∈ F, x < k := fun x hx => by simpa using (mem_filter.1 hx).1
  obtain ⟨p, q, hpq, hq, hsub⟩ : ∃ p q, p < q ∧ q < k ∧ ∀ x ∈ F, x = p ∨ x = q := by
    rcases Nat.lt_or_ge F.card 1 with h0 | h1
    · have : F = ∅ := card_eq_zero.1 (by omega)
      exact ⟨0, 1, by omega, by omega, by simp [this]⟩
    rcases Nat.lt_or_ge F.card 2 with h1' | h2
    · obtain ⟨a, ha⟩ := card_eq_one.1 (by omega : F.card = 1)
      have hak : a < k := hFk a (by simp [ha])
      by_cases a0 : a = 0
      · exact ⟨0, 1, by omega, by omega, by simp [ha, a0]⟩
      · exact ⟨0, a, by omega, hak, by simp [ha]⟩
    · obtain ⟨a, c, hac, hF2⟩ := card_eq_two.1 (by omega : F.card = 2)
      have hak : a < k := hFk a (by simp [hF2])
      have hck : c < k := hFk c (by simp [hF2])
      rcases lt_or_gt_of_ne hac with h | h
      · exact ⟨a, c, h, hck, by simp [hF2]⟩
      · exact ⟨c, a, h, hak, fun x hx => by simp [hF2] at hx; tauto⟩
  exact run_aux k b hpq hq fun i _ hi => hsub _ (hmem i hi)

/-! ### The tight-cycle lemma -/

open Classical in
theorem sum_arcSign_eq (k : ℕ) (o : ℕ → V) :
    ∑ i ∈ range k, arcSign D (o i) (o (i + 1)) =
      k - 2 * ((range k).filter fun i => decide (D (o i) (o (i + 1))) = false).card := by
  have : ∀ i ∈ range k, arcSign D (o i) (o (i + 1)) =
      1 - 2 * (if decide (D (o i) (o (i + 1))) = false then (1 : ℤ) else 0) := by
    intro i _
    by_cases h : D (o i) (o (i + 1)) <;> simp [arcSign, h]
  rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, sum_boole]
  simp

/-- **Tight-cycle lemma.** Let `o` be a `k`-periodic sequence of vertices (a closed walk of
length `k ≥ 2`) whose circulation `∑ σ(o i, o (i+1))` is `k − 4` under an acyclic `D`. Then
`D` has a directed path on `⌊(k−1)/2⌋ + 1` distinct vertices of the walk. -/
theorem exists_path_of_tight (hac : IsAcyclic D) (k : ℕ) (hk : 2 ≤ k) (o : ℕ → V)
    (hper : ∀ i, o (i + k) = o i)
    (hsum : ∑ i ∈ range k, arcSign D (o i) (o (i + 1)) = k - 4) :
    ∃ p : List V, p.length = (k - 1) / 2 + 1 ∧ p.IsChain D ∧ p.Nodup ∧ ∀ x ∈ p, ∃ i, x = o i := by
  classical
  set b : ℕ → Bool := fun i => decide (D (o i) (o (i + 1))) with hb
  have hcnt : ((range k).filter fun i => b i = false).card ≤ 2 := by
    have := sum_arcSign_eq (D := D) k o
    rw [hsum] at this
    have h2 : (((range k).filter fun i => decide (D (o i) (o (i + 1))) = false).card : ℤ) = 2 := by
      linarith
    simp only [hb]
    convert le_of_eq (by exact_mod_cast h2) using 2
  have hperb : ∀ i, b (i + k) = b i := by
    intro i
    simp only [hb, hper, show i + k + 1 = i + 1 + k by ring]
  obtain ⟨s, hs⟩ := exists_run k hk b hperb hcnt
  set m := (k - 1) / 2
  refine ⟨(List.range (m + 1)).map fun i => o (s + i), by simp, ?_, ?_, ?_⟩
  · exact isChain_map_range (fun i => o (s + i)) m fun t ht => by
      have := hs t ht; simp only [hb, decide_eq_true_eq] at this; exact this
  · exact nodup_of_isChain hac (isChain_map_range (fun i => o (s + i)) m fun t ht => by
      have := hs t ht; simp only [hb, decide_eq_true_eq] at this; exact this)
  · intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact ⟨s + i, rfl⟩

/-! ### The algebra of the outer face of `H_j` -/

/-- `A i = σ(h, r_i)`, `B i = σ(r_i, r_{i+1})`, `X t = σ(r_{2t+1}, e_t)`, `Y t = σ(e_t, r_{2t+2})`,
`P t = σ(e_t, e_{t+1})`, `ce0 = σ(c, e_0)`, `cr = σ(c, r_{2n+3})`. From the zero circulations
of the fan, ear and inner 4-cycles: the outer face `c e_0 … e_n r_{2n+2} r_{2n+3}` has
circulation `π − (n+1) φ`, with `π` the pentagon `c e_0 r_1 h r_{2n+3}` and `φ` the fan
triangle `h r_1 r_2`. -/
theorem heightH_algebra (n : ℕ) (A B X Y P : ℕ → ℤ) (ce0 cr : ℤ)
    (f1 : ∀ i, 1 ≤ i → i ≤ 2 * n + 1 → A i + B i + B (i + 1) - A (i + 2) = 0)
    (f2 : ∀ t ≤ n, A (2 * t + 1) + X t + Y t - A (2 * t + 2) = 0)
    (f3 : ∀ t < n, Y t + B (2 * t + 2) + X (t + 1) - P t = 0) (φ : ℤ) (hφ : A 1 + B 1 - A 2 = φ) :
    ce0 + ∑ t ∈ range n, P t + Y n + B (2 * n + 2) - cr =
      (ce0 - X 0 - A 1 + A (2 * n + 3) - cr) - (n + 1) * φ := by
  subst hφ
  -- the even-indexed fan triangles `h r_{2t+2} r_{2t+3}` all equal `-φ`
  have odd : ∀ t ≤ n, A (2 * t + 1) + B (2 * t + 1) - A (2 * t + 2) = A 1 + B 1 - A 2 := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have h1 := f1 (2 * t + 1) (by omega) (by omega)
      have h2 := f1 (2 * t + 2) (by omega) (by omega)
      have ih := ih (by omega)
      rw [show 2 * t + 1 + 1 = 2 * t + 2 by omega, show 2 * t + 1 + 2 = 2 * t + 3 by omega]
        at h1
      rw [show 2 * t + 2 + 1 = 2 * t + 3 by omega, show 2 * t + 2 + 2 = 2 * t + 4 by omega]
        at h2
      rw [show 2 * (t + 1) + 1 = 2 * t + 3 by omega, show 2 * (t + 1) + 2 = 2 * t + 4 by omega]
      linarith
  have even : ∀ t ≤ n, A (2 * t + 2) + B (2 * t + 2) - A (2 * t + 3) = -(A 1 + B 1 - A 2) := by
    intro t ht
    have h1 := f1 (2 * t + 1) (by omega) (by omega)
    have := odd t ht
    rw [show 2 * t + 1 + 1 = 2 * t + 2 by omega, show 2 * t + 1 + 2 = 2 * t + 3 by omega] at h1
    linarith
  have tele : ∀ m ≤ n, ∑ t ∈ range m, P t + Y m =
      A (2 * m + 2) - A 1 - X 0 - m * (A 1 + B 1 - A 2) := by
    intro m hm
    induction m with
    | zero =>
      have := f2 0 (by omega)
      simp only [range_zero, sum_empty, CharP.cast_eq_zero, zero_mul, mul_zero] at this ⊢
      linarith
    | succ m ih =>
      have ih := ih (by omega)
      have g3 := f3 m (by omega)
      have g2 := f2 (m + 1) hm
      have gφ := even m (by omega)
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, show 2 * (m + 1) + 2 = 2 * m + 4 by omega]
        at g2
      rw [show 2 * (m + 1) + 2 = 2 * m + 4 by omega, sum_range_succ]
      push_cast
      linarith
  have := tele n le_rfl
  have gφ := even n le_rfl
  linarith

/-! ### Theorem H, abstract form -/

section abstract

variable (n : ℕ) (h c : V) (r e : ℕ → V)

/-- The vertices of the outer face `O = c e_0 … e_n r_{2n+2} r_{2n+3}` as a `(n+4)`-periodic
sequence. -/
def outerSeq (i : ℕ) : V :=
  let m := i % (n + 4)
  if m = 0 then c else if m ≤ n + 1 then e (m - 1) else if m = n + 2 then r (2 * n + 2)
  else r (2 * n + 3)

theorem outerSeq_periodic (i : ℕ) : outerSeq n c r e (i + (n + 4)) = outerSeq n c r e i := by
  simp only [outerSeq, Nat.add_mod_right]

theorem sum_outerSeq (D : V → V → Prop) :
    ∑ i ∈ range (n + 4), arcSign D (outerSeq n c r e i) (outerSeq n c r e (i + 1)) =
      arcSign D c (e 0) + ∑ t ∈ range n, arcSign D (e t) (e (t + 1)) +
        arcSign D (e n) (r (2 * n + 2)) + arcSign D (r (2 * n + 2)) (r (2 * n + 3)) +
        arcSign D (r (2 * n + 3)) c := by
  have hmod : ∀ i, i < n + 4 → i % (n + 4) = i := fun i hi => Nat.mod_eq_of_lt hi
  rw [show n + 4 = n + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_succ']
  have h0 : outerSeq n c r e 0 = c := by simp [outerSeq]
  have hmid : ∀ t < n + 1, outerSeq n c r e (t + 1) = e t := by
    intro t ht
    simp only [outerSeq, hmod (t + 1) (by omega)]
    split_ifs <;> first | rfl | (exfalso; omega)
  have h2 : outerSeq n c r e (n + 1 + 1) = r (2 * n + 2) := by
    simp only [outerSeq, hmod (n + 1 + 1) (by omega)]
    split_ifs <;> first | rfl | (exfalso; omega)
  have h3 : outerSeq n c r e (n + 1 + 1 + 1) = r (2 * n + 3) := by
    simp only [outerSeq, hmod (n + 1 + 1 + 1) (by omega)]
    split_ifs <;> first | rfl | (exfalso; omega)
  have h4 : outerSeq n c r e (n + 1 + 1 + 1 + 1) = c := by
    simp [outerSeq]
  rw [h0, hmid 0 (by omega), hmid n (by omega), h2, h3, h4]
  rw [sum_congr rfl fun t ht => by
    rw [hmid t (by simp at ht; omega), hmid (t + 1) (by simp at ht; omega)]]
  ring

variable {n h c r e}

/-- The adjacencies and non-adjacencies of `H_{n+1}` used by Theorem H. -/
structure IsHeightConfig (G : SimpleGraph V) (n : ℕ) (h c : V) (r e : ℕ → V) : Prop where
  hr : ∀ i, 1 ≤ i → i ≤ 2 * n + 3 → G.Adj h (r i)
  hrr : ∀ i, 1 ≤ i → i ≤ 2 * n + 2 → G.Adj (r i) (r (i + 1))
  hnrr : ∀ i, 1 ≤ i → i ≤ 2 * n + 1 → ¬ G.Adj (r i) (r (i + 2))
  he1 : ∀ t ≤ n, G.Adj (e t) (r (2 * t + 1))
  he2 : ∀ t ≤ n, G.Adj (e t) (r (2 * t + 2))
  hne : ∀ t ≤ n, ¬ G.Adj h (e t)
  hee : ∀ t < n, G.Adj (e t) (e (t + 1))
  hnq : ∀ t < n, ¬ G.Adj (e t) (r (2 * t + 3))
  hc1 : G.Adj c (r (2 * n + 3))
  hce : G.Adj c (e 0)
  hnch : ¬ G.Adj c h
  hch : c ≠ h
  hnO : ¬ G.Adj c (r (2 * n + 2))
  hcO : c ≠ r (2 * n + 2)

/-- **`O` is tight.** In every semi-transitive orientation of a graph containing the `H_{n+1}`
configuration, the outer face `O` (length `n + 4 = j + 3`) has circulation `± n = ±(j − 1)`. -/
theorem heightH_outer_tight (hH : IsHeightConfig G n h c r e) (hD : IsOrientation G D)
    (hst : IsSemiTransitive D) :
    |∑ i ∈ range (n + 4), arcSign D (outerSeq n c r e i) (outerSeq n c r e (i + 1))| = n := by
  obtain ⟨hr, hrr, hnrr, he1, he2, hne, hee, hnq, hc1, hce, hnch, hch, hnO, hcO⟩ := hH
  have f1 : ∀ i, 1 ≤ i → i ≤ 2 * n + 1 → arcSign D h (r i) + arcSign D (r i) (r (i + 1)) +
      arcSign D (r (i + 1)) (r (i + 1 + 1)) - arcSign D h (r (i + 2)) = 0 := by
    intro i hi1 hi
    have := walkCirc_fourCycle hD hst (a := h) (b := r i) (c := r (i + 1)) (d := r (i + 2))
      ⟨hr i hi1 (by omega), hrr i hi1 (by omega), hrr (i + 1) (by omega) (by omega),
        (hr _ (by omega) (by omega)).symm, Or.inr (hnrr i hi1 hi)⟩
    rw [walkCirc_four, arcSign_swap hD (hr _ (by omega) (by omega))] at this
    rw [← this]; ring
  have f2 : ∀ t ≤ n, arcSign D h (r (2 * t + 1)) + arcSign D (r (2 * t + 1)) (e t) +
      arcSign D (e t) (r (2 * t + 2)) - arcSign D h (r (2 * t + 2)) = 0 := by
    intro t ht
    have := walkCirc_fourCycle hD hst (a := h) (b := r (2 * t + 1)) (c := e t)
      (d := r (2 * t + 2))
      ⟨hr _ (by omega) (by omega), (he1 t ht).symm, he2 t ht,
        (hr _ (by omega) (by omega)).symm, Or.inl (hne t ht)⟩
    rw [walkCirc_four, arcSign_swap hD (hr _ (by omega) (by omega))] at this
    rw [← this]; ring
  have f3 : ∀ t < n, arcSign D (e t) (r (2 * t + 2)) +
      arcSign D (r (2 * t + 2)) (r (2 * t + 2 + 1)) +
      arcSign D (r (2 * (t + 1) + 1)) (e (t + 1)) - arcSign D (e t) (e (t + 1)) = 0 := by
    intro t ht
    have e3 : 2 * (t + 1) + 1 = 2 * t + 2 + 1 := by ring
    have := walkCirc_fourCycle hD hst (a := e t) (b := r (2 * t + 2)) (c := r (2 * t + 2 + 1))
      (d := e (t + 1))
      ⟨he2 t (by omega), hrr _ (by omega) (by omega), (e3 ▸ he1 (t + 1) (by omega)).symm,
        (hee t ht).symm, Or.inl (hnq t ht)⟩
    rw [walkCirc_four, arcSign_swap hD (hee t ht)] at this
    rw [e3, ← this]; ring
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℤ, arcSign D h (r 1) + arcSign D (r 1) (r (1 + 1)) - arcSign D h (r 2) = φ :=
    ⟨_, rfl⟩
  have alg := heightH_algebra n (fun i => arcSign D h (r i))
    (fun i => arcSign D (r i) (r (i + 1))) (fun t => arcSign D (r (2 * t + 1)) (e t))
    (fun t => arcSign D (e t) (r (2 * t + 2))) (fun t => arcSign D (e t) (e (t + 1)))
    (arcSign D c (e 0)) (arcSign D c (r (2 * n + 3))) f1 f2 f3 φ hφdef
  beta_reduce at alg
  rw [show 2 * n + 2 + 1 = 2 * n + 3 by ring] at alg
  -- `φ` is odd
  have hφ' : φ = 1 ∨ φ = -1 ∨ φ = 3 ∨ φ = -3 := by
    rw [← hφdef]
    rcases arcSign_cases (D := D) h (r 1) with h1 | h1 <;>
    rcases arcSign_cases (D := D) (r 1) (r (1 + 1)) with h2 | h2 <;>
    rcases arcSign_cases (D := D) h (r 2) with h3 | h3 <;>
    · rw [h1, h2, h3]; norm_num
  -- the pentagon `c e₀ r₁ h r_{2n+3}`: `|π| ≤ 1`
  have hP := abs_walkCirc_le_nonclique hD hst (a := c) (l := [e 0, r 1, h, r (2 * n + 3)])
    (by simp [hce, he1 0 (by omega), (hr 1 le_rfl (by omega)).symm,
      hr (2 * n + 3) (by omega) le_rfl, hc1.symm])
    (by simp) (x := c) (y := h) (by simp) (by simp) hch hnch
  rw [walkCirc_eq_pathSum] at hP
  simp only [List.cons_append, List.nil_append, pathSum, add_zero, List.length_cons,
    List.length_nil] at hP
  rw [arcSign_swap hD (he1 0 (by omega)).symm, arcSign_swap hD (hr 1 le_rfl (by omega)),
    arcSign_swap hD hc1] at hP
  norm_num at hP
  -- the outer face: `|circ O| ≤ n`
  set L : List V := (List.range (n + 1)).map e with hL
  have hLne : L ≠ [] := by simp [hL]
  have hLlast : L.getLast hLne = e n := by simp [hL]
  have hcirc : walkCirc D (c :: (L ++ [r (2 * n + 2), r (2 * n + 3)])) =
      arcSign D c (e 0) + ∑ t ∈ range n, arcSign D (e t) (e (t + 1)) +
        arcSign D (e n) (r (2 * n + 2)) + arcSign D (r (2 * n + 2)) (r (2 * n + 3)) -
        arcSign D c (r (2 * n + 3)) := by
    rw [walkCirc_eq_pathSum]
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
    · simp [hrr _ (by omega) (le_refl _), hc1.symm]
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
  rw [sum_outerSeq, arcSign_swap hD hc1]
  have hn : (0 : ℤ) ≤ n := by positivity
  obtain ⟨hP1, hP2⟩ := abs_le.1 hP
  obtain ⟨hb1, hb2⟩ := abs_le.1 hbound
  rw [abs_eq hn]
  rcases hφ' with e1 | e1 | e1 | e1 <;> subst e1
  · right; linarith
  · left; linarith
  · exfalso; linarith
  · exfalso; linarith

theorem arcSign_flip (hD : IsOrientation G D) {u v : V} (huv : G.Adj u v) :
    arcSign (flip D) u v = - arcSign D u v := by
  rw [← arcSign_swap hD huv]; rfl

/-- **Theorem H, abstract form.** In every semi-transitive orientation of a graph containing
the `H_{n+1}` configuration there is a directed path on `⌊j/2⌋ + 2 = (n + 1) / 2 + 2` distinct
vertices (all on the outer face `O`). -/
theorem heightH_path (hH : IsHeightConfig G n h c r e) (hD : IsOrientation G D)
    (hst : IsSemiTransitive D) :
    ∃ p : List V, p.length = (n + 1) / 2 + 2 ∧ p.IsChain D ∧ p.Nodup ∧
      ∀ x ∈ p, ∃ i, x = outerSeq n c r e i := by
  have ht := heightH_outer_tight hH hD hst
  have hn : (0 : ℤ) ≤ n := by positivity
  rcases (abs_eq hn).1 ht with hS | hS
  · obtain ⟨p, hp, h1, h2, h3⟩ := exists_path_of_tight hst.1 (n + 4) (by omega) _
      (outerSeq_periodic n c r e) (by rw [hS]; push_cast; ring)
    exact ⟨p, by rw [hp]; omega, h1, h2, h3⟩
  · have hflip : ∑ i ∈ range (n + 4), arcSign (flip D) (outerSeq n c r e i)
        (outerSeq n c r e (i + 1)) = n := by
      rw [sum_outerSeq] at hS ⊢
      rw [arcSign_flip hD hH.hce, sum_congr rfl fun t ht =>
        arcSign_flip hD (hH.hee t (by simpa using ht)), arcSign_flip hD (hH.he2 n le_rfl),
        arcSign_flip hD (hH.hrr (2 * n + 2) (by omega) le_rfl), arcSign_flip hD hH.hc1.symm,
        sum_neg_distrib]
      linarith
    obtain ⟨p, hp, h1, h2, h3⟩ := exists_path_of_tight hst.flip.1 (n + 4) (by omega) _
      (outerSeq_periodic n c r e) (by rw [hflip]; push_cast; ring)
    refine ⟨p.reverse, by rw [List.length_reverse, hp]; omega, List.isChain_reverse.2 h1,
      List.nodup_reverse.2 h2, fun x hx => h3 x (List.mem_reverse.1 hx)⟩

end abstract

/-! ### The explicit graph `H_{n+1}` -/

/-- Vertices of `H_{n+1}`: hub, rim `rim i = r_{i+1}` (`0 ≤ i ≤ 2n+2`), ears `e_0 … e_n`, apex. -/
inductive HeightVertex (n : ℕ)
  | hub
  | rim (i : Fin (2 * n + 3))
  | ear (t : Fin (n + 1))
  | apex
  deriving DecidableEq

namespace HeightVertex

/-- The edges of `H_{n+1}` (`rim i = r_{i+1}`), each listed in one direction. -/
def rel (n : ℕ) : HeightVertex n → HeightVertex n → Prop
  | hub, rim _ => True
  | rim i, rim i' => i'.val = i.val + 1
  | ear t, rim i => i.val = 2 * t.val ∨ i.val = 2 * t.val + 1
  | ear t, ear t' => t'.val = t.val + 1
  | apex, rim i => i.val = 2 * n + 2
  | apex, ear t => t.val = 0
  | _, _ => False

/-- Rim vertex `r_i`, `1 ≤ i ≤ 2n+3` (junk value `hub` out of range). -/
def r (n i : ℕ) : HeightVertex n :=
  if h : 1 ≤ i ∧ i ≤ 2 * n + 3 then rim ⟨i - 1, by omega⟩ else hub

/-- Ear `e_t` (junk value `hub` out of range). -/
def e (n t : ℕ) : HeightVertex n := if h : t < n + 1 then ear ⟨t, h⟩ else hub

theorem r_eq {n i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ 2 * n + 3) : r n i = rim ⟨i - 1, by omega⟩ := by
  simp [r, h1, h2]

theorem e_eq {n t : ℕ} (h : t < n + 1) : e n t = ear ⟨t, h⟩ := by simp [e, h]

/-- `H_{n+1}` sits in `G_{n+1}` as `G_{n+1} − r₀`. -/
def toG {n : ℕ} : HeightVertex n → FanSunVertex n
  | hub => .hub
  | rim i => .rim ⟨i.val + 1, by omega⟩
  | ear t => .ear t
  | apex => .apex

end HeightVertex

open HeightVertex in
/-- The graph `H_j = G_j − r₀`, `j = n + 1`. -/
def heightGraph (n : ℕ) : SimpleGraph (HeightVertex n) := SimpleGraph.fromRel (HeightVertex.rel n)

open HeightVertex in
/-- `heightGraph n` is the induced subgraph of `fanSunGraph n` on all vertices but `r₀`. -/
theorem heightGraph_eq_fanSun_minus_r0 (n : ℕ) :
    Function.Injective (toG (n := n)) ∧
      (∀ v : FanSunVertex n, v ≠ FanSunVertex.rim 0 ↔ ∃ u : HeightVertex n, toG u = v) ∧
    ∀ u v, (heightGraph n).Adj u v ↔ (fanSunGraph n).Adj (toG u) (toG v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    cases u <;> cases v <;> simp_all [toG, Fin.ext_iff]
  · intro v
    refine ⟨fun hv => ?_, ?_⟩
    swap
    · rintro ⟨u, rfl⟩
      cases u with
      | rim k =>
        intro h; simp only [toG, FanSunVertex.rim.injEq] at h
        have := congrArg Fin.val h; simp at this
      | _ => intro h; cases h
    cases v with
    | hub => exact ⟨hub, rfl⟩
    | rim i =>
      have : i.val ≠ 0 := fun h0 => hv (by rw [show i = 0 from Fin.ext h0])
      refine ⟨rim ⟨i.val - 1, by omega⟩, ?_⟩
      simp only [toG, FanSunVertex.rim.injEq, Fin.ext_iff]
      omega
    | ear t => exact ⟨ear t, rfl⟩
    | apex => exact ⟨apex, rfl⟩
  · intro u v
    cases u <;> cases v <;>
      simp only [heightGraph, fanSunGraph, SimpleGraph.fromRel_adj, toG] <;>
      dsimp only [rel, FanSunVertex.rel] <;>
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, false_or, or_false,
        rim.injEq, FanSunVertex.rim.injEq, ear.injEq, FanSunVertex.ear.injEq, Fin.ext_iff,
        and_false, not_true_eq_false, iff_self, or_true, and_true] <;> omega

open HeightVertex in
/-- **Theorem H.** For every `j = n + 1 ≥ 1`, every semi-transitive orientation of `H_j`
has a directed path on `⌊j/2⌋ + 2` distinct vertices. -/
theorem heightGraph_path (n : ℕ) {D : HeightVertex n → HeightVertex n → Prop}
    (hD : IsOrientation (heightGraph n) D) (hst : IsSemiTransitive D) :
    ∃ p : List (HeightVertex n), p.length = (n + 1) / 2 + 2 ∧ p.IsChain D ∧ p.Nodup := by
  have hH : IsHeightConfig (heightGraph n) n hub apex (r n) (e n) := by
    constructor
    · intro i h1 h2; rw [r_eq h1 h2]; simp [heightGraph, rel]
    · intro i h1 h2; rw [r_eq h1 (by omega), r_eq (by omega) (by omega)]
      simp [heightGraph, rel]; omega
    · intro i h1 h2; rw [r_eq h1 (by omega), r_eq (by omega) (by omega)]
      simp [heightGraph, rel]; omega
    · intro t ht; rw [e_eq (by omega), r_eq (by omega) (by omega)]; simp [heightGraph, rel]
    · intro t ht; rw [e_eq (by omega), r_eq (by omega) (by omega)]; simp [heightGraph, rel]
    · intro t ht; rw [e_eq (by omega)]; simp [heightGraph, rel]
    · intro t ht; rw [e_eq (by omega), e_eq (by omega)]; simp [heightGraph, rel]
    · intro t ht; rw [e_eq (by omega), r_eq (by omega) (by omega)]
      simp [heightGraph, rel]
    · rw [r_eq (by omega) le_rfl]; simp [heightGraph, rel]
    · rw [e_eq (by omega)]; simp [heightGraph, rel]
    · simp [heightGraph, rel]
    · simp
    · rw [r_eq (by omega) (by omega)]; simp [heightGraph, rel]
    · rw [r_eq (by omega) (by omega)]; simp
  obtain ⟨p, h1, h2, h3, -⟩ := heightH_path hH hD hst
  exact ⟨p, h1, h2, h3⟩


end WRPlanar
