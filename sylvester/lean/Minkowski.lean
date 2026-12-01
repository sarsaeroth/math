import LemmaM

/-!
# Lemma M via Minkowski's convex body theorem

Write `h(a, b) = max(a⁺ log 2 + b⁺ log 3, a⁻ log 2 + b⁻ log 3) = log max(u_e, v_e)` for
`e = (a, b) ∈ ℤ²`, `u_e = 2^{a⁺}3^{b⁺}`, `v_e = 2^{a⁻}3^{b⁻}`. The body `{h ≤ R}` is the hexagon
`hexagon w₀ w₁ R` cut out by six half-planes (`w₀ = log 2`, `w₁ = log 3`); its area is
`V R²` with `V = 3/(log 2 · log 3)` (`volume_hexagon_ge` proves `≥`, which is what is needed).

* `exists_short_vector`: a lattice `L = ℤ(d₁, 0) + ℤ(c, d₂) ⊆ ℤ²` (`d₁, d₂ ≥ 1`; index `d = d₁d₂`)
  contains `e ≠ 0` with `h(e) ≤ 2√(d/V)` (Minkowski in dimension 2). Every sublattice of `ℤ²` of
  finite index has such a basis (Hermite normal form; not formalized).
* `lemmaM`: if `N ≠ 0` divides `u_e - v_e` for every `e ∈ L`, then `log |N| < c_M √d`,
  `c_M = 2/√V = 1.0076…`.
* `witness_log_lt_cM`: every witness `ℓ` of a prime `p` satisfies `log ℓ < c_M √p` (Lemma M).
* `E24_good_cM`, `E_good_cM`: the ladder `E ⊆ E₂₄ ⊆ good` with the paper's constant `c_M`
  (Corollary to rough Mersenne exponents / Theorem B3).
-/

namespace NonWieferich

open MeasureTheory Set

/-- The hexagon `{x : |x₀w₀| ≤ R, |x₁w₁| ≤ R, |x₀w₀ + x₁w₁| ≤ R}`; for `w = (log 2, log 3)` it is
`{h ≤ R}`. -/
def hexagon (w₀ w₁ R : ℝ) : Set (Fin 2 → ℝ) :=
  {x | x 0 * w₀ ≤ R ∧ x 1 * w₁ ≤ R ∧ x 0 * w₀ + x 1 * w₁ ≤ R ∧
    -(x 0 * w₀) ≤ R ∧ -(x 1 * w₁) ≤ R ∧ -(x 0 * w₀ + x 1 * w₁) ≤ R}

lemma volume_box (s t : Set ℝ) : volume (Set.univ.pi ![s, t]) = volume s * volume t := by
  rw [volume_pi, Measure.pi_pi, Fin.prod_univ_two]
  rfl

/-- **Area of the hexagon** (lower bound): `vol(hexagon) ≥ 3R²/(w₀w₁)`. -/
theorem volume_hexagon_ge {w₀ w₁ R : ℝ} (h0 : 0 < w₀) (h1 : 0 < w₁) (hR : 0 < R) :
    ENNReal.ofReal (3 * R ^ 2 / (w₀ * w₁)) ≤ volume (hexagon w₀ w₁ R) := by
  set α := R / w₀ with hαdef
  set β := R / w₁ with hβdef
  have hα : α * w₀ = R := by rw [hαdef]; field_simp
  have hβ : β * w₁ = R := by rw [hβdef]; field_simp
  have hα0 : 0 < α := div_pos hR h0
  have hβ0 : 0 < β := div_pos hR h1
  -- the four pieces
  set Q1 : Set (Fin 2 → ℝ) := Set.univ.pi ![Ioc 0 α, Ico (-β) 0]
  set Q2 : Set (Fin 2 → ℝ) := Set.univ.pi ![Ico (-α) 0, Ioc 0 β]
  set Tp : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1 ∧ x 0 * w₀ + x 1 * w₁ < R}
  set Tm : Set (Fin 2 → ℝ) := {x | x 0 < 0 ∧ x 1 < 0 ∧ -R ≤ x 0 * w₀ + x 1 * w₁}
  have mQ1 : MeasurableSet Q1 :=
    MeasurableSet.univ_pi (Fin.forall_fin_two.mpr ⟨measurableSet_Ioc, measurableSet_Ico⟩)
  have mQ2 : MeasurableSet Q2 :=
    MeasurableSet.univ_pi (Fin.forall_fin_two.mpr ⟨measurableSet_Ico, measurableSet_Ioc⟩)
  have m1 : ∀ i : Fin 2, MeasurableSet {x : Fin 2 → ℝ | 0 < x i} :=
    fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have m2 : ∀ i : Fin 2, MeasurableSet {x : Fin 2 → ℝ | x i < 0} :=
    fun i => measurableSet_lt (measurable_pi_apply i) measurable_const
  have m3 : MeasurableSet {x : Fin 2 → ℝ | x 0 * w₀ + x 1 * w₁ < R} :=
    measurableSet_lt (by fun_prop) measurable_const
  have m4 : MeasurableSet {x : Fin 2 → ℝ | -R ≤ x 0 * w₀ + x 1 * w₁} :=
    measurableSet_le measurable_const (by fun_prop)
  have mTp : MeasurableSet Tp := (m1 0).inter ((m1 1).inter m3)
  have mTm : MeasurableSet Tm := (m2 0).inter ((m2 1).inter m4)
  have vQ1 : volume Q1 = ENNReal.ofReal (α * β) := by
    rw [volume_box]
    rw [Real.volume_Ioc, Real.volume_Ico, ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  have vQ2 : volume Q2 = ENNReal.ofReal (α * β) := by
    rw [volume_box]
    rw [Real.volume_Ioc, Real.volume_Ico, ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  -- the two triangles fill a box
  set c : Fin 2 → ℝ := ![α, β]
  set S : Set (Fin 2 → ℝ) := (fun x => x + -c) ⁻¹' Tm
  have vS : volume S = volume Tm := measure_preimage_add_right volume (-c) Tm
  have mS : MeasurableSet S := mTm.preimage (by fun_prop)
  have hbox : Set.univ.pi ![Ioo 0 α, Ioo 0 β] = Tp ∪ S := by
    ext x
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_Ioo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, S, Tp,
      Tm, Pi.add_apply, Pi.neg_apply, c]
    constructor
    · rintro ⟨⟨a1, a2⟩, b1, b2⟩
      by_cases hs : x 0 * w₀ + x 1 * w₁ < R
      · exact Or.inl ⟨a1, b1, hs⟩
      · right; refine ⟨by linarith, by linarith, ?_⟩; nlinarith
    · rintro (⟨a1, b1, hs⟩ | ⟨a1, b1, hs⟩)
      · refine ⟨⟨a1, ?_⟩, b1, ?_⟩
        · by_contra hc; push Not at hc; nlinarith
        · by_contra hc; push Not at hc; nlinarith
      · refine ⟨⟨?_, by linarith⟩, ?_, by linarith⟩
        · by_contra hc; push Not at hc; nlinarith
        · by_contra hc; push Not at hc; nlinarith
  have hdisj : Disjoint Tp S := by
    rw [Set.disjoint_left]
    rintro x ⟨_, _, hs⟩ ⟨h1', h2', hs'⟩
    simp only [Pi.add_apply, Pi.neg_apply, c, Matrix.cons_val_zero, Matrix.cons_val_one] at h1' h2' hs'
    nlinarith
  have vT : volume Tp + volume Tm = ENNReal.ofReal (α * β) := by
    rw [← vS, ← measure_union hdisj mS, ← hbox, volume_box, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  -- the pieces are disjoint and lie in the hexagon
  have sub : Q1 ∪ Q2 ∪ Tp ∪ Tm ⊆ hexagon w₀ w₁ R := by
    rintro x ((((hx | hx) | hx) | hx))
    · simp only [Q1, Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ioc, Set.mem_Ico] at hx
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hx
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
    · simp only [Q2, Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ioc, Set.mem_Ico] at hx
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hx
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
    · obtain ⟨a1, b1, hs⟩ := hx
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
    · obtain ⟨a1, b1, hs⟩ := hx
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  have d12 : Disjoint Q1 Q2 := by
    rw [Set.disjoint_left]; intro x hx hx'
    simp only [Q1, Q2, Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ioc, Set.mem_Ico] at hx hx'
    linarith [hx.1.1, hx'.1.2]
  have d3 : Disjoint (Q1 ∪ Q2) Tp := by
    rw [Set.disjoint_union_left]; constructor <;> rw [Set.disjoint_left] <;> intro x hx hx' <;>
    simp only [Q1, Q2, Tp, Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ioc, Set.mem_Ico, Set.mem_ofPred_eq]
      at hx hx'
    · linarith [hx.2.2, hx'.2.1]
    · linarith [hx.1.2, hx'.1]
  have d4 : Disjoint (Q1 ∪ Q2 ∪ Tp) Tm := by
    rw [Set.disjoint_union_left, Set.disjoint_union_left]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rw [Set.disjoint_left] <;> intro x hx hx' <;>
    simp only [Q1, Q2, Tp, Tm, Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ioc, Set.mem_Ico, Set.mem_ofPred_eq]
      at hx hx'
    · linarith [hx.1.1, hx'.1]
    · linarith [hx.2.1, hx'.2.1]
    · linarith [hx.1, hx'.1]
  calc ENNReal.ofReal (3 * R ^ 2 / (w₀ * w₁))
      = ENNReal.ofReal (α * β) + ENNReal.ofReal (α * β) + ENNReal.ofReal (α * β) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; rw [hαdef, hβdef]; field_simp; ring
    _ = volume (Q1 ∪ Q2 ∪ Tp ∪ Tm) := by
        rw [measure_union d4 mTm, measure_union d3 mTp, measure_union d12 mQ2, vQ1, vQ2,
          add_assoc (ENNReal.ofReal _ + _), vT]
    _ ≤ volume (hexagon w₀ w₁ R) := measure_mono sub

/-- The paper's height `h(a, b) = max(a⁺ log 2 + b⁺ log 3, a⁻ log 2 + b⁻ log 3)`. -/
noncomputable def height (a b : ℤ) : ℝ :=
  max (max (a : ℝ) 0 * Real.log 2 + max (b : ℝ) 0 * Real.log 3)
    (max (-(a : ℝ)) 0 * Real.log 2 + max (-(b : ℝ)) 0 * Real.log 3)

/-- `V = 3/(log 2 · log 3)`, the area of `{h ≤ 1}`. -/
noncomputable def V : ℝ := 3 / (Real.log 2 * Real.log 3)

/-- `c_M = 2/√V = 1.0076…`. -/
noncomputable def cM : ℝ := 2 / Real.sqrt V

lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
lemma log3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
lemma V_pos : 0 < V := div_pos (by norm_num) (mul_pos log2_pos log3_pos)

lemma height_le_of_mem {a b : ℤ} {R : ℝ}
    (h : ![(a : ℝ), (b : ℝ)] ∈ hexagon (Real.log 2) (Real.log 3) R) : height a b ≤ R := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3 h4 h5 h6
  have l2 := log2_pos
  have l3 := log3_pos
  unfold height
  apply max_le
  · rcases le_total (a : ℝ) 0 with ha | ha <;> rcases le_total (b : ℝ) 0 with hb | hb <;>
      simp only [max_eq_right, max_eq_left, ha, hb] <;> nlinarith
  · rcases le_total (a : ℝ) 0 with ha | ha <;> rcases le_total (b : ℝ) 0 with hb | hb <;>
      simp only [max_eq_right, max_eq_left, neg_nonneg, neg_nonpos, ha, hb] <;> nlinarith

lemma hexagon_convex (w₀ w₁ R : ℝ) : Convex ℝ (hexagon w₀ w₁ R) := by
  intro x hx y hy a b ha hb hab
  have key : ∀ u v : ℝ, u ≤ R → v ≤ R → a * u + b * v ≤ R := by
    intro u v hu hv
    have e : a * R + b * R = R := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hx
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hy
  simp only [hexagon, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [key _ _ x1 y1]
  · linarith [key _ _ x2 y2]
  · linarith [key _ _ x3 y3]
  · linarith [key _ _ x4 y4]
  · linarith [key _ _ x5 y5]
  · linarith [key _ _ x6 y6]

lemma hexagon_symm (w₀ w₁ R : ℝ) : ∀ x ∈ hexagon w₀ w₁ R, -x ∈ hexagon w₀ w₁ R := by
  rintro x ⟨x1, x2, x3, x4, x5, x6⟩
  simp only [hexagon, Set.mem_ofPred_eq, Pi.neg_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma hexagon_compact {w₀ w₁ R : ℝ} (h0 : 0 < w₀) (h1 : 0 < w₁) :
    IsCompact (hexagon w₀ w₁ R) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have e : hexagon w₀ w₁ R =
        {x | x 0 * w₀ ≤ R} ∩ ({x | x 1 * w₁ ≤ R} ∩ ({x | x 0 * w₀ + x 1 * w₁ ≤ R} ∩
        ({x | -(x 0 * w₀) ≤ R} ∩ ({x | -(x 1 * w₁) ≤ R} ∩ {x | -(x 0 * w₀ + x 1 * w₁) ≤ R})))) :=
      rfl
    rw [e]
    refine (isClosed_le (by fun_prop) continuous_const).inter
      ((isClosed_le (by fun_prop) continuous_const).inter
      ((isClosed_le (by fun_prop) continuous_const).inter
      ((isClosed_le (by fun_prop) continuous_const).inter
      ((isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const)))))
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨|R| / w₀ + |R| / w₁, fun x hx => ?_⟩
    obtain ⟨x1, x2, _, x4, x5, _⟩ := hx
    have b0 : |x 0| ≤ |R| / w₀ := by
      rw [le_div_iff₀ h0, ← abs_of_pos h0, ← abs_mul]
      exact abs_le.mpr ⟨by linarith [le_abs_self R], by linarith [le_abs_self R]⟩
    have b1 : |x 1| ≤ |R| / w₁ := by
      rw [le_div_iff₀ h1, ← abs_of_pos h1, ← abs_mul]
      exact abs_le.mpr ⟨by linarith [le_abs_self R], by linarith [le_abs_self R]⟩
    have p0 : 0 ≤ |R| / w₀ := div_nonneg (abs_nonneg R) h0.le
    have p1 : 0 ≤ |R| / w₁ := div_nonneg (abs_nonneg R) h1.le
    rw [pi_norm_le_iff_of_nonneg (by positivity), Fin.forall_fin_two]
    simp only [Real.norm_eq_abs]
    constructor <;> linarith

/-- **Minkowski's theorem for `{h ≤ R}`.** Let `d₁, d₂ ≥ 1`, `c ∈ ℤ`, and
`L = ℤ(d₁, 0) + ℤ(c, d₂)`, a sublattice of `ℤ²` of index `d = d₁d₂`. Then `L` contains a vector
`e = (a, b) ≠ 0` with `h(e) ≤ 2√(d/V)`. -/
theorem exists_short_vector (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (c : ℤ) :
    ∃ m n : ℤ, (m * d₁ + n * c ≠ 0 ∨ n * d₂ ≠ 0) ∧
      height (m * d₁ + n * c) (n * d₂) ≤ 2 * Real.sqrt ((d₁ * d₂ : ℝ) / V) := by
  set R := 2 * Real.sqrt ((d₁ * d₂ : ℝ) / V) with hRdef
  have hd : (0 : ℝ) < d₁ * d₂ := by positivity
  have hV := V_pos
  have hR : 0 < R := by positivity
  set v : Fin 2 → (Fin 2 → ℝ) := ![![(d₁ : ℝ), 0], ![(c : ℝ), (d₂ : ℝ)]] with hv
  have hli : LinearIndependent ℝ v := by
    rw [hv, LinearIndependent.pair_iff]
    intro s t hst
    have e0 := congrFun hst 0
    have e1 := congrFun hst 1
    simp at e0 e1
    have ht : t = 0 := by
      rcases e1 with h | h
      · exact h
      · exact absurd h (by omega)
    subst ht
    simp at e0
    refine ⟨?_, rfl⟩
    rcases e0 with h | h
    · exact h
    · exact absurd h (by omega)
  set b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  have fund := ZSpan.isAddFundamentalDomain' b volume
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  have hvolF : volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal (d₁ * d₂) := by
    rw [ZSpan.volume_fundamentalDomain, hb, Matrix.det_fin_two]
    simp [hv, abs_of_pos hd]
  have hvolK := volume_hexagon_ge log2_pos log3_pos hR
  have hineq : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin 2 → ℝ) ≤
      volume (hexagon (Real.log 2) (Real.log 3) R) := by
    refine le_trans (le_of_eq ?_) hvolK
    rw [hvolF, Module.finrank_fin_fun]
    rw [show (2 : ENNReal) ^ 2 = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul hd.le]
    congr 1
    rw [hRdef, mul_pow, Real.sq_sqrt (by positivity)]
    unfold V; field_simp; ring
  obtain ⟨x, hx0, hxK⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    fund (hexagon_symm _ _ _) (hexagon_convex _ _ _) (hexagon_compact log2_pos log3_pos) hineq
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp x.2
  have hx : (x : Fin 2 → ℝ) = ![((f 0 * d₁ + f 1 * c : ℤ) : ℝ), ((f 1 * d₂ : ℤ) : ℝ)] := by
    rw [← hf, Fin.sum_univ_two, hb]
    ext i; fin_cases i <;> simp [hv]
  refine ⟨f 0, f 1, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    apply hx0
    ext1
    rw [hx]
    ext i; fin_cases i <;> simp [hcon.1, hcon.2]
  · apply height_le_of_mem
    rw [hx] at hxK
    exact hxK

/-- `u_e = 2^{a⁺} 3^{b⁺}`. -/
def uE (a b : ℤ) : ℤ := 2 ^ a.toNat * 3 ^ b.toNat

/-- `v_e = 2^{a⁻} 3^{b⁻}`. -/
def vE (a b : ℤ) : ℤ := 2 ^ (-a).toNat * 3 ^ (-b).toNat

lemma toNat_cast_real (a : ℤ) : ((a.toNat : ℕ) : ℝ) = max (a : ℝ) 0 := by
  have : ((a.toNat : ℕ) : ℤ) = max a 0 := Int.toNat_eq_max a
  rw [← Int.cast_natCast, this, Int.cast_max, Int.cast_zero]

lemma log_two_three (x y : ℕ) :
    Real.log (((2 : ℤ) ^ x * 3 ^ y : ℤ) : ℝ) = x * Real.log 2 + y * Real.log 3 := by
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]

/-- `log max(u_e, v_e) = h(e)`. -/
lemma log_max_uE_vE (a b : ℤ) :
    Real.log (max (uE a b : ℝ) (vE a b : ℝ)) = height a b := by
  have hu : Real.log (uE a b : ℝ) = max (a : ℝ) 0 * Real.log 2 + max (b : ℝ) 0 * Real.log 3 := by
    rw [uE, log_two_three, toNat_cast_real, toNat_cast_real]
  have hv : Real.log (vE a b : ℝ) =
      max (-(a : ℝ)) 0 * Real.log 2 + max (-(b : ℝ)) 0 * Real.log 3 := by
    rw [vE, log_two_three, toNat_cast_real, toNat_cast_real]; push_cast; ring
  have hu0 : (0 : ℝ) < uE a b := by unfold uE; positivity
  have hv0 : (0 : ℝ) < vE a b := by unfold vE; positivity
  unfold height
  rw [← hu, ← hv]
  rcases le_total (uE a b : ℝ) (vE a b) with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hu0 h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hv0 h)]

lemma uE_ne_vE {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) : uE a b ≠ vE a b := by
  intro e
  have e' : 2 ^ a.toNat * 3 ^ b.toNat = 2 ^ (-a).toNat * 3 ^ (-b).toNat := by
    have : ((2 ^ a.toNat * 3 ^ b.toNat : ℕ) : ℤ) = ((2 ^ (-a).toNat * 3 ^ (-b).toNat : ℕ) : ℤ) := by
      push_cast; exact e
    exact_mod_cast this
  obtain ⟨h1, h2⟩ := two_three_pow_inj e'
  omega

lemma two_sqrt_div (d : ℝ) : 2 * Real.sqrt (d / V) = cM * Real.sqrt d := by
  rw [Real.sqrt_div' _ V_pos.le, cM]; ring

/-- **Lemma M (the size of witnesses).** Let `L = ℤ(d₁, 0) + ℤ(c, d₂) ⊆ ℤ²` (index `d = d₁d₂`)
and `N ≠ 0` an integer dividing `u_e - v_e` for every `e ∈ L`. Then `log |N| < c_M √d`. -/
theorem lemmaM (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (c N : ℤ) (hN : N ≠ 0)
    (hdiv : ∀ m n : ℤ, N ∣ uE (m * d₁ + n * c) (n * d₂) - vE (m * d₁ + n * c) (n * d₂)) :
    Real.log |N| < cM * Real.sqrt (d₁ * d₂ : ℝ) := by
  obtain ⟨m, n, hne, hh⟩ := exists_short_vector d₁ d₂ hd₁ hd₂ c
  set a := m * d₁ + n * c
  set b := n * (d₂ : ℤ)
  have huv := uE_ne_vE hne
  have hu1 : 1 ≤ uE a b :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2))
      (one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 3))
  have hv1 : 1 ≤ vE a b :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2))
      (one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 3))
  have hle : |N| ≤ |uE a b - vE a b| :=
    Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr huv)) ((abs_dvd_abs _ _).mpr (hdiv m n))
  have hlt : |uE a b - vE a b| < max (uE a b) (vE a b) := by
    rw [abs_lt]; constructor
    · have := le_max_right (uE a b) (vE a b); linarith
    · have := le_max_left (uE a b) (vE a b); linarith
  have hNlt : (|N| : ℝ) < max (uE a b : ℝ) (vE a b : ℝ) := by
    have : ((|N| : ℤ) : ℝ) < ((max (uE a b) (vE a b) : ℤ) : ℝ) := by
      exact_mod_cast lt_of_le_of_lt hle hlt
    push_cast at this; exact this
  have hN0 : (0 : ℝ) < |(N : ℝ)| := abs_pos.mpr (by exact_mod_cast hN)
  have := Real.log_lt_log hN0 hNlt
  rw [log_max_uE_vE] at this
  rw [← two_sqrt_div]
  exact lt_of_lt_of_le this hh

/-- **Lemma M for witnesses.** Every witness `ℓ` of a prime `p` satisfies
`log ℓ < c_M √p`, `c_M = 2/√V = 2√(log 2 · log 3/3) = 1.0076…`. Here `Λ_ℓ = ℤ(p, 0) + ℤ(-γ, 1)`,
where `3 ≡ 2^γ (mod ℓ)`. -/
theorem witness_log_lt_cM {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (h : ℓ ∣ G p) :
    Real.log ℓ < cM * Real.sqrt p := by
  have := Fact.mk hℓ
  obtain ⟨o2, _⟩ := witness_orderOf hp hℓ h
  obtain ⟨_, h3p⟩ := dvd_G_iff.mp h
  obtain ⟨γ, _, hγ⟩ := exists_pow_eq_of_pow_eq_one o2 hp.pos h3p
  have key := lemmaM p 1 hp.pos one_pos (-(γ : ℤ)) ℓ (by exact_mod_cast hℓ.ne_zero) (by
    intro m n
    set a := m * (p : ℤ) + n * -(γ : ℤ)
    set b := n * ((1 : ℕ) : ℤ)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, uE, vE]
    push_cast
    rw [← hγ, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_mod_orderOf,
      ← pow_mod_orderOf (n := (-a).toNat + γ * (-b).toNat), o2]
    congr 1
    show _ ≡ _ [MOD p]
    rw [Nat.modEq_iff_dvd]
    refine ⟨-m, ?_⟩
    push_cast
    have ea := Int.toNat_sub_toNat_neg a
    have eb := Int.toNat_sub_toNat_neg b
    simp only [a, b] at ea eb
    push_cast at eb
    linear_combination (-1 : ℤ) * ea - (γ : ℤ) * eb)
  rw [show ((p : ℝ) * ((1 : ℕ) : ℝ)) = p by push_cast; ring] at key
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)] at key
  exact key

/-- **Corollary (the ladder `E ⊆ E₂₄ ⊆ good`, paper constant `c_M`).** For a prime `p`,
`p ∈ E₂₄(c_M)` implies `G(p) = 1`. -/
theorem E24_good_cM {p : ℕ} (hp : p.Prime) (hE : p ∈ E24 cM) : G p = 1 :=
  E24_good_of_bound hp (fun _ hℓ h => witness_log_lt_cM hp hℓ h) hE

/-- **Theorem (rough Mersenne exponents are good, paper constant).** If every prime factor `ℓ` of
`2^p - 1` has `log ℓ ≥ c_M √p`, then `G(p) = 1`; i.e. `E(c_M) ⊆ good`. -/
theorem E_good_cM {p : ℕ} (hp : p.Prime) (hE : p ∈ E cM) : G p = 1 :=
  E24_good_cM hp (E_subset_E24 cM hE)

end NonWieferich
