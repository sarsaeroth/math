import MathFormal.Subspace.BishopLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Lemma 5.1 of the Bishop paper

A closed subspace `M ⊆ L^p(𝕋)` (`1 ≤ p < ∞`) invariant under the Bishop operator `T_α`
(`α` irrational) and under multiplication by `e^{±2πit}` is `{0}` or `L^p`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace MathFormal.Subspace.Bishop

variable {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)]

/-- The representative of `x ∈ 𝕋` in `[0, 1)`. -/
noncomputable def rep (x : Circ) : ℝ := (AddCircle.equivIco 1 0 x : ℝ)

theorem measurable_rep : Measurable rep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

theorem rep_mem (x : Circ) : rep x ∈ Set.Ico (0 : ℝ) 1 := by
  have := (AddCircle.equivIco 1 0 x).2
  simpa [rep] using this

/-- The weight `t ↦ t` of the Bishop operator. -/
noncomputable def wgt (x : Circ) : ℂ := (rep x : ℂ)

theorem isBddMul_wgt : IsBddMul wgt := by
  refine ⟨(Complex.measurable_ofReal.comp measurable_rep).aestronglyMeasurable, 1, zero_le_one,
    fun x => ?_⟩
  have h := rep_mem x
  simp only [wgt, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2.le

/-- Rotation by `α`. -/
noncomputable def shiftLp (α : ℝ) (g : Lp ℂ p (volume : Measure Circ)) :
    Lp ℂ p (volume : Measure Circ) :=
  Lp.compMeasurePreserving (fun x : Circ => x + (α : Circ))
    (measurePreserving_add_right volume (α : Circ)) g

/-- The Bishop operator `T_α g (t) = t g(t + α)`. -/
noncomputable def bishopLp (α : ℝ) (g : Lp ℂ p (volume : Measure Circ)) :
    Lp ℂ p (volume : Measure Circ) :=
  mulLp wgt (shiftLp α g)

section Closure

variable (M : Submodule ℂ (Lp ℂ p (volume : Measure Circ))) (hM : IsClosed (M : Set (Lp ℂ p (volume : Measure Circ))))
  (he : ∀ g ∈ M, mulLp (fourier 1 : Circ → ℂ) g ∈ M)
  (he' : ∀ g ∈ M, mulLp (fourier (-1) : Circ → ℂ) g ∈ M)

include he he' in
theorem fourier_mem : ∀ n : ℤ, ∀ g ∈ M, mulLp (fourier n : Circ → ℂ) g ∈ M := by
  intro n
  induction n using Int.induction_on with
  | zero =>
    intro g hg
    have : (fourier 0 : Circ → ℂ) = fun _ => 1 := by funext x; exact fourier_zero
    rw [this, mulLp_one]; exact hg
  | succ n ih =>
    intro g hg
    have : (fourier ((n : ℤ) + 1) : Circ → ℂ) = fun x => fourier 1 x * fourier (n : ℤ) x := by
      funext x; rw [add_comm, fourier_add]
    rw [this, ← mulLp_mul (IsBddMul.of_continuous _) (IsBddMul.of_continuous _)]
    exact he _ (ih g hg)
  | pred n ih =>
    intro g hg
    have : (fourier (-(n : ℤ) - 1) : Circ → ℂ) =
        fun x => fourier (-1) x * fourier (-(n : ℤ)) x := by
      funext x; rw [← fourier_add]; congr 1; ring
    rw [this, ← mulLp_mul (IsBddMul.of_continuous _) (IsBddMul.of_continuous _)]
    exact he' _ (ih g hg)

include hM he he' in
/-- Continuous multipliers preserve `M`. -/
theorem continuous_mem : ∀ χ : C(Circ, ℂ), ∀ g ∈ M, mulLp (χ : Circ → ℂ) g ∈ M := by
  set S : Submodule ℂ C(Circ, ℂ) :=
    { carrier := {χ | ∀ g ∈ M, mulLp (χ : Circ → ℂ) g ∈ M}
      add_mem' := by
        intro a b ha hb g hg
        show mulLp (fun x => a x + b x) g ∈ M
        rw [mulLp_add_left (IsBddMul.of_continuous a) (IsBddMul.of_continuous b)]
        exact M.add_mem (ha g hg) (hb g hg)
      zero_mem' := by
        intro g _
        show mulLp (fun _ => (0 : ℂ)) g ∈ M
        rw [mulLp_const, zero_smul]; exact M.zero_mem
      smul_mem' := by
        intro c a ha g hg
        show mulLp (fun x => c * a x) g ∈ M
        rw [← mulLp_mul (IsBddMul.const c) (IsBddMul.of_continuous a), mulLp_const]
        exact M.smul_mem c (ha g hg) }
  have hspan : Submodule.span ℂ (Set.range (@fourier 1)) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact fourier_mem M he he' n
  -- `S` is closed
  have hSc : IsClosed (S : Set C(Circ, ℂ)) := by
    have : (S : Set C(Circ, ℂ)) = ⋂ g ∈ M, (fun χ : C(Circ, ℂ) => mulLp (χ : Circ → ℂ) g) ⁻¹'
        (M : Set _) := by
      ext χ; simp [S]
    rw [this]
    refine isClosed_biInter fun g _ => hM.preimage ?_
    refine LipschitzWith.continuous (K := ‖g‖₊) (LipschitzWith.of_dist_le_mul fun χ χ' => ?_)
    rw [dist_eq_norm, dist_eq_norm, ← mulLp_sub_left (IsBddMul.of_continuous χ)
      (IsBddMul.of_continuous χ')]
    have := norm_mulLp_le (IsBddMul.of_continuous (χ - χ')) ‖χ - χ'‖ (norm_nonneg _)
      (fun x => (χ - χ').norm_coe_le_norm x) g
    simp only [ContinuousMap.coe_sub, Pi.sub_apply] at this
    rw [coe_nnnorm, mul_comm]
    exact this
  intro χ
  have h1 : χ ∈ (Submodule.span ℂ (Set.range (@fourier 1))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  have h2 : (Submodule.span ℂ (Set.range (@fourier 1))).topologicalClosure ≤ S :=
    Submodule.topologicalClosure_minimal _ hspan hSc
  exact h2 h1

/-- Coordinatewise clipping to the square `[-C, C]²`. -/
noncomputable def clip (C : ℝ) (z : ℂ) : ℂ :=
  ⟨max (-C) (min C z.re), max (-C) (min C z.im)⟩

theorem continuous_clip (C : ℝ) : Continuous (clip C) := by
  have e : clip C = fun z => ((max (-C) (min C z.re) : ℝ) : ℂ) +
      ((max (-C) (min C z.im) : ℝ) : ℂ) * Complex.I := by
    funext z; apply Complex.ext <;> simp [clip]
  rw [e]
  have h1 : Continuous fun z : ℂ => max (-C) (min C z.re) :=
    continuous_const.max (continuous_const.min Complex.continuous_re)
  have h2 : Continuous fun z : ℂ => max (-C) (min C z.im) :=
    continuous_const.max (continuous_const.min Complex.continuous_im)
  exact (Complex.continuous_ofReal.comp h1).add
    ((Complex.continuous_ofReal.comp h2).mul continuous_const)

theorem clip_coord (C a b : ℝ) (hb : |b| ≤ C) : |max (-C) (min C a) - b| ≤ |a - b| := by
  rw [abs_le] at hb
  have hb' : max (-C) (min C b) = b := by
    rw [min_eq_right hb.2, max_eq_right hb.1]
  have h2 : |min C a - min C b| ≤ |a - b| := by
    have := abs_min_sub_min_le_max C a C b
    rwa [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at this
  have h1 : |max (-C) (min C a) - max (-C) (min C b)| ≤ |a - b| := by
    have := abs_max_sub_max_le_max (-C) (min C a) (-C) (min C b)
    have e : max |-C - -C| |min C a - min C b| = |min C a - min C b| := by
      rw [sub_self, abs_zero]; exact max_eq_right (abs_nonneg _)
    rw [e] at this
    exact this.trans h2
  rwa [hb'] at h1

theorem clip_re (C : ℝ) (z : ℂ) : (clip C z).re = max (-C) (min C z.re) := rfl
theorem clip_im (C : ℝ) (z : ℂ) : (clip C z).im = max (-C) (min C z.im) := rfl

theorem norm_clip_sub_le (C : ℝ) (z w : ℂ) (hw : ‖w‖ ≤ C) : ‖clip C z - w‖ ≤ ‖z - w‖ := by
  have hre : |w.re| ≤ C := (Complex.abs_re_le_norm w).trans hw
  have him : |w.im| ≤ C := (Complex.abs_im_le_norm w).trans hw
  have h1 := clip_coord C z.re w.re hre
  have h2 := clip_coord C z.im w.im him
  have key : Complex.normSq (clip C z - w) ≤ Complex.normSq (z - w) := by
    rw [Complex.normSq_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.sub_re, Complex.sub_im, clip_re, clip_im]
    have e1 := mul_self_le_mul_self (abs_nonneg _) h1
    have e2 := mul_self_le_mul_self (abs_nonneg _) h2
    rw [abs_mul_abs_self, abs_mul_abs_self] at e1 e2
    linarith
  rw [Complex.norm_def, Complex.norm_def]
  exact Real.sqrt_le_sqrt key

theorem norm_clip_le (C : ℝ) (hC : 0 ≤ C) (z : ℂ) : ‖clip C z‖ ≤ 2 * C := by
  calc ‖clip C z‖ ≤ |(clip C z).re| + |(clip C z).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ C + C := by
        apply add_le_add
        · rw [clip_re, abs_le]
          exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        · rw [clip_im, abs_le]
          exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    _ = 2 * C := by ring


include hM he he' in
/-- Bounded measurable multipliers preserve `M`. -/
theorem bdd_mem (hp : p ≠ ∞) : ∀ χ, IsBddMul χ → ∀ g ∈ M, mulLp χ g ∈ M := by
  intro χ hχ g hg
  obtain ⟨hm, C, hC0, hC⟩ := hχ
  have hχ1 : MemLp χ 1 (volume : Measure Circ) := MemLp.of_bound hm C (Eventually.of_forall hC)
  have hφ : ∀ n : ℕ, ∃ φ : Circ →ᵇ ℂ,
      eLpNorm (χ - (φ : Circ → ℂ)) 1 volume ≤ ((n : ℝ≥0∞) + 1)⁻¹ ∧ MemLp φ 1 volume :=
    fun n => hχ1.exists_boundedContinuous_eLpNorm_sub_le ENNReal.one_ne_top (by simp)
  choose φ hφ _ using hφ
  set ψ : ℕ → Circ → ℂ := fun n x => clip C (φ n x)
  have hψc : ∀ n, Continuous (ψ n) := fun n => (continuous_clip C).comp (φ n).continuous
  have hψb : ∀ n x, ‖ψ n x‖ ≤ 2 * C := fun n x => norm_clip_le C hC0 _
  have hψbdd : ∀ n, IsBddMul (ψ n) := fun n =>
    ⟨(hψc n).aestronglyMeasurable, 2 * C, by positivity, hψb n⟩
  have hle : ∀ n, eLpNorm (ψ n - χ) 1 volume ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro n
    refine le_trans (eLpNorm_mono_ae ((hψc n).aestronglyMeasurable.sub hm) ?_) (hφ n)
    refine Eventually.of_forall fun x => ?_
    simp only [Pi.sub_apply]
    rw [norm_sub_rev (χ x)]
    exact norm_clip_sub_le C _ _ (hC x)
  have hconv : Tendsto (fun n => eLpNorm (ψ n - χ) 1 volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => bot_le)
      hle
    have := ENNReal.tendsto_inv_nat_nhds_zero
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have := this.comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      simp
    exact h2
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hconv).exists_seq_tendsto_ae
  have hlim := tendsto_mulLp hp (χ := fun k => ψ (ns k)) (χ₀ := χ) (fun k => hψbdd _)
    ⟨hm, C, hC0, hC⟩ (2 * C) (fun k x => hψb _ x) hae g
  refine hM.mem_of_tendsto hlim (Eventually.of_forall fun k => ?_)
  exact continuous_mem M hM he he' ⟨ψ (ns k), hψc _⟩ g hg


include hM he he' in
/-- Invariance under `T_α` gives invariance under the rotation. -/
theorem shift_mem (hp : p ≠ ∞) (α : ℝ) (hT : ∀ g ∈ M, bishopLp α g ∈ M) :
    ∀ g ∈ M, shiftLp α g ∈ M := by
  intro g hg
  set χ : ℕ → Circ → ℂ := fun k x => if 1 / ((k : ℝ) + 1) ≤ rep x then ((rep x)⁻¹ : ℂ) else 0
  have hχm : ∀ k, Measurable (χ k) := fun k =>
    Measurable.ite (measurableSet_le measurable_const measurable_rep)
      (Complex.measurable_ofReal.comp measurable_rep).inv measurable_const
  have hχb : ∀ k, IsBddMul (χ k) := by
    intro k
    refine ⟨(hχm k).aestronglyMeasurable, (k : ℝ) + 1, by positivity, fun x => ?_⟩
    simp only [χ]
    split_ifs with h
    · have hpos : 0 < rep x := lt_of_lt_of_le (by positivity) h
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      have := (inv_le_inv₀ hpos (by positivity)).mpr h
      simpa using this
    · simp; positivity
  set ι : ℕ → Circ → ℂ := fun k x => χ k x * wgt x
  have hιb : ∀ k, IsBddMul (ι k) := fun k => (hχb k).mul isBddMul_wgt
  have hι1 : ∀ k x, ‖ι k x‖ ≤ 1 := by
    intro k x
    simp only [ι, χ, wgt]
    split_ifs with h
    · have hpos : 0 < rep x := lt_of_lt_of_le (by positivity) h
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne']; simp
    · simp
  have hmem : ∀ k, mulLp (ι k) (shiftLp α g) ∈ M := by
    intro k
    rw [← mulLp_mul (hχb k) isBddMul_wgt]
    exact bdd_mem M hM he he' hp _ (hχb k) _ (hT g hg)
  -- `ι k → 1` off the point `0`
  have hae : ∀ᵐ x ∂(volume : Measure Circ), Tendsto (fun k => ι k x) atTop (𝓝 1) := by
    have h0 : (volume : Measure Circ) {0} = 0 := measure_singleton 0
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with x hx
    have hpos : 0 < rep x := by
      rcases (rep_mem x).1.lt_or_eq with h | h
      · exact h
      · exfalso; apply hx
        have : (x : Circ) = ((rep x : ℝ) : Circ) := by
          simp [rep]
        rw [Set.mem_singleton_iff, this, ← h]; simp
    have hev : ∀ᶠ k : ℕ in atTop, ι k x = 1 := by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
      refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
      have hk' : 1 / ((k : ℝ) + 1) ≤ rep x := by
        refine le_trans ?_ hN.le
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hk 1
      simp only [ι, χ, wgt, if_pos hk']
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
    exact tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm)
  have hlim := tendsto_mulLp hp hιb (IsBddMul.const 1) 1 hι1 hae (shiftLp α g)
  rw [mulLp_one] at hlim
  exact hM.mem_of_tendsto hlim (Eventually.of_forall hmem)

include hM he he' in
/-- **Support lemma.** If `h ∈ M` then `1_{h ≠ 0} g ∈ M` for every `g`. -/
theorem support_mem (hp : p ≠ ∞) (h : Lp ℂ p (volume : Measure Circ)) (hh : h ∈ M)
    (g : Lp ℂ p (volume : Measure Circ)) :
    mulLp ({x | (h : Circ → ℂ) x ≠ 0}.indicator fun _ => (1 : ℂ)) g ∈ M := by
  set H : Circ → ℂ := ⇑h
  set G : Circ → ℂ := ⇑g
  have hHm : Measurable H := (Lp.stronglyMeasurable h).measurable
  have hGm : Measurable G := (Lp.stronglyMeasurable g).measurable
  set S := {x | H x ≠ 0}
  have hS : MeasurableSet S := (hHm (measurableSet_singleton 0)).compl
  set B : ℕ → Set Circ := fun k => {x | H x ≠ 0 ∧ ‖G x‖ ≤ k * ‖H x‖}
  have hB : ∀ k, MeasurableSet (B k) := fun k =>
    hS.inter (measurableSet_le hGm.norm (measurable_const.mul hHm.norm))
  set ψ : ℕ → Circ → ℂ := fun k x => if x ∈ B k then G x / H x else 0
  have hψb : ∀ k, IsBddMul (ψ k) := by
    intro k
    refine ⟨(Measurable.ite (hB k) (hGm.div hHm) measurable_const).aestronglyMeasurable,
      k, by positivity, fun x => ?_⟩
    simp only [ψ]
    split_ifs with hx
    · obtain ⟨h1, h2⟩ := hx
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr h1)]; exact h2
    · simp
  have heq : ∀ k, mulLp (ψ k) h = mulLp ((B k).indicator fun _ => (1 : ℂ)) g := by
    intro k
    apply Lp.ext
    filter_upwards [coeFn_mulLp (hψb k) h, coeFn_mulLp (IsBddMul.indicator (hB k)) g]
      with x e1 e2
    rw [e1, e2]
    simp only [ψ]
    by_cases hx : x ∈ B k
    · rw [if_pos hx, Set.indicator_of_mem hx]
      field_simp [hx.1]
      show (g : Circ → ℂ) x * (h : Circ → ℂ) x = (h : Circ → ℂ) x * (g : Circ → ℂ) x
      ring
    · rw [if_neg hx, Set.indicator_of_notMem hx]; ring
  have hmem : ∀ k, mulLp ((B k).indicator fun _ => (1 : ℂ)) g ∈ M := fun k => by
    rw [← heq]; exact bdd_mem M hM he he' hp _ (hψb k) h hh
  have hae : ∀ᵐ x ∂(volume : Measure Circ), Tendsto (fun k => (B k).indicator
      (fun _ => (1 : ℂ)) x) atTop (𝓝 (S.indicator (fun _ => (1 : ℂ)) x)) := by
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ S
    · have hpos : 0 < ‖H x‖ := norm_pos_iff.mpr hx
      obtain ⟨N, hN⟩ := exists_nat_ge (‖G x‖ / ‖H x‖)
      have hev : ∀ᶠ k : ℕ in atTop, (B k).indicator (fun _ => (1 : ℂ)) x = 1 := by
        refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
        have : x ∈ B k := by
          refine ⟨hx, ?_⟩
          rw [div_le_iff₀ hpos] at hN
          exact hN.trans (by gcongr)
        rw [Set.indicator_of_mem this]
      rw [Set.indicator_of_mem hx]
      exact tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm)
    · have : ∀ k, x ∉ B k := fun k hk => hx hk.1
      simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem (this _)]
      exact tendsto_const_nhds
  have hlim := tendsto_mulLp hp (fun k => IsBddMul.indicator (hB k)) (IsBddMul.indicator hS) 1
    (fun k x => by by_cases hx : x ∈ B k <;> simp [hx]) hae g
  exact hM.mem_of_tendsto hlim (Eventually.of_forall hmem)


end Closure

theorem addOrderOf_coe_irrational (α : ℝ) (hα : Irrational α) : addOrderOf (α : Circ) = 0 := by
  rw [addOrderOf_eq_zero_iff']
  intro n hn h
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  rw [zsmul_one, nsmul_eq_mul] at hm
  exact (Irrational.natCast_mul hα hn.ne').ne_int m hm.symm

/-- **Lemma 5.1.** A closed subspace of `L^p(𝕋)`, `1 ≤ p < ∞`, invariant under the Bishop operator
`T_α` (`α` irrational) and under multiplication by `e^{±2πit}`, is `{0}` or `L^p`. -/
theorem bishop_mul_invariant_trivial (hp : p ≠ ∞) (α : ℝ) (hα : Irrational α)
    (M : Submodule ℂ (Lp ℂ p (volume : Measure Circ)))
    (hM : IsClosed (M : Set (Lp ℂ p (volume : Measure Circ))))
    (he : ∀ g ∈ M, mulLp (fourier 1 : Circ → ℂ) g ∈ M)
    (he' : ∀ g ∈ M, mulLp (fourier (-1) : Circ → ℂ) g ∈ M)
    (hT : ∀ g ∈ M, bishopLp α g ∈ M) : M = ⊥ ∨ M = ⊤ := by
  classical
  by_cases hbot : M = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨f, hfM, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  set τ : Circ → Circ := fun x => x + (α : Circ)
  have mp : MeasurePreserving τ (volume : Measure Circ) volume :=
    measurePreserving_add_right volume (α : Circ)
  set fs : ℕ → Lp ℂ p (volume : Measure Circ) := fun n => (shiftLp α)^[n] f
  have hfs : ∀ n, fs n ∈ M := by
    intro n
    induction n with
    | zero => exact hfM
    | succ n ih =>
      show (shiftLp α)^[n + 1] f ∈ M
      rw [Function.iterate_succ_apply']
      exact shift_mem M hM he he' hp α hT _ ih
  set S : ℕ → Set Circ := fun n => {x | (fs n : Circ → ℂ) x ≠ 0}
  have hSm : ∀ n, MeasurableSet (S n) := fun n =>
    ((Lp.stronglyMeasurable (fs n)).measurable (measurableSet_singleton 0)).compl
  set A : ℕ → Set Circ := fun N => ⋃ n ∈ Finset.range N, S n
  have hAm : ∀ N, MeasurableSet (A N) := fun N =>
    Finset.measurableSet_biUnion _ fun n _ => hSm n
  have hA : ∀ N, ∀ g, mulLp ((A N).indicator fun _ => (1 : ℂ)) g ∈ M := by
    intro N
    induction N with
    | zero =>
      intro g
      have : (A 0).indicator (fun _ => (1 : ℂ)) = fun _ => 0 := by
        funext x; simp [A]
      rw [this, mulLp_const, zero_smul]; exact M.zero_mem
    | succ N ih =>
      intro g
      have hAs : A (N + 1) = A N ∪ S N := by
        simp only [A, Finset.range_add_one, Finset.set_biUnion_insert]
        exact Set.union_comm _ _
      have hpt : (A (N + 1)).indicator (fun _ => (1 : ℂ)) = fun x =>
          (A N).indicator (fun _ => (1 : ℂ)) x + (S N).indicator (fun _ => (1 : ℂ)) x *
            (1 - (A N).indicator (fun _ => (1 : ℂ)) x) := by
        funext x
        rw [hAs]
        by_cases h1 : x ∈ A N <;> by_cases h2 : x ∈ S N <;> simp [h1, h2]
      have hb1 := IsBddMul.indicator (hAm N)
      have hb2 := IsBddMul.indicator (hSm N)
      have hb3 : IsBddMul fun x => 1 - (A N).indicator (fun _ => (1 : ℂ)) x :=
        (IsBddMul.const 1).sub hb1
      rw [hpt, mulLp_add_left hb1 (hb2.mul hb3), ← mulLp_mul hb2 hb3]
      exact M.add_mem (ih g) (support_mem M hM he he' hp (fs N) (hfs N) _)
  -- the full union is conull, by ergodicity
  set F : Circ → ℂ := ⇑f
  have hiter : ∀ n, (fs n : Circ → ℂ) =ᵐ[volume] F ∘ τ^[n] := by
    intro n
    induction n with
    | zero => exact Eventually.of_forall fun x => rfl
    | succ n ih =>
      have e1 : (fs (n + 1) : Circ → ℂ) =ᵐ[volume] (fs n : Circ → ℂ) ∘ τ := by
        show ((shiftLp α)^[n + 1] f : Circ → ℂ) =ᵐ[volume] _
        rw [Function.iterate_succ_apply']
        exact Lp.coeFn_compMeasurePreserving _ mp
      refine e1.trans ((mp.quasiMeasurePreserving.ae_eq_comp ih).trans ?_)
      refine Eventually.of_forall fun x => ?_
      simp only [Function.comp_apply]
      rw [Function.iterate_succ_apply]
  set S₀ := {x | F x ≠ 0}
  have hS₀m : MeasurableSet S₀ := ((Lp.stronglyMeasurable f).measurable
    (measurableSet_singleton 0)).compl
  set U' := ⋃ n : ℕ, τ^[n] ⁻¹' S₀
  have hτm : Measurable τ := measurable_add_const _
  have hU'm : MeasurableSet U' :=
    MeasurableSet.iUnion fun n => (hτm.iterate n) hS₀m
  have hsub : τ ⁻¹' U' ⊆ U' := by
    intro x hx
    simp only [U', Set.mem_preimage, Set.mem_iUnion] at hx ⊢
    obtain ⟨n, hn⟩ := hx
    exact ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩
  have hinv : τ ⁻¹' U' =ᵐ[volume] U' :=
    ae_eq_of_subset_of_measure_ge hsub (by rw [mp.measure_preimage hU'm.nullMeasurableSet])
      (hτm hU'm).nullMeasurableSet (measure_ne_top _ _)
  have hE : Ergodic τ (volume : Measure Circ) :=
    AddCircle.ergodic_add_right.mpr (addOrderOf_coe_irrational α hα)
  have hpos : (volume : Measure Circ) S₀ ≠ 0 := by
    intro h0
    apply hf0
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with x hx
    simp only [S₀, Set.mem_setOf_eq, not_not] at hx
    exact hx
  have hU' : ∀ᵐ x ∂(volume : Measure Circ), x ∈ U' := by
    rcases hE.quasiErgodic.ae_empty_or_univ₀ hU'm.nullMeasurableSet hinv with h | h
    · exfalso
      apply hpos
      have : S₀ ⊆ U' := fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩
      exact measure_mono_null this (ae_eq_empty.mp h)
    · filter_upwards [h] with x hx
      exact hx.mpr trivial
  have hU : ∀ᵐ x ∂(volume : Measure Circ), ∃ n, x ∈ S n := by
    filter_upwards [hU', ae_all_iff.mpr hiter] with x hx hall
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    refine ⟨n, ?_⟩
    show (fs n : Circ → ℂ) x ≠ 0
    rw [hall n]; exact hn
  -- every `g` is a limit of elements of `M`
  rw [eq_top_iff]
  intro g _
  have hlim := tendsto_mulLp hp (fun N => IsBddMul.indicator (hAm N)) (IsBddMul.const 1) 1
    (fun N x => by by_cases hx : x ∈ A N <;> simp [hx]) ?_ g
  · rw [mulLp_one] at hlim
    exact hM.mem_of_tendsto hlim (Eventually.of_forall fun N => hA N g)
  filter_upwards [hU] with x hx
  obtain ⟨n, hn⟩ := hx
  have hev : ∀ᶠ N in atTop, (A N).indicator (fun _ => (1 : ℂ)) x = 1 := by
    refine eventually_atTop.mpr ⟨n + 1, fun N hN => ?_⟩
    have : x ∈ A N := Set.mem_biUnion (Finset.mem_range.mpr (by omega)) hn
    rw [Set.indicator_of_mem this]
  exact tendsto_const_nhds.congr' (hev.mono fun N h => h.symm)

theorem norm_fourier_apply (n : ℤ) (x : Circ) : ‖(fourier n : Circ → ℂ) x‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

/-- **Lemma 5.1, solid form.** A closed `T_α`-invariant subspace that is solid (membership depends
only on `|f|`) is trivial. -/
theorem bishop_solid_trivial (hp : p ≠ ∞) (α : ℝ) (hα : Irrational α)
    (M : Submodule ℂ (Lp ℂ p (volume : Measure Circ)))
    (hM : IsClosed (M : Set (Lp ℂ p (volume : Measure Circ))))
    (hsolid : ∀ f ∈ M, ∀ g : Lp ℂ p (volume : Measure Circ),
      (∀ᵐ x ∂(volume : Measure Circ), ‖(g : Circ → ℂ) x‖ = ‖(f : Circ → ℂ) x‖) → g ∈ M)
    (hT : ∀ g ∈ M, bishopLp α g ∈ M) : M = ⊥ ∨ M = ⊤ := by
  have hmul : ∀ n : ℤ, ∀ g ∈ M, mulLp (fourier n : Circ → ℂ) g ∈ M := by
    intro n g hg
    refine hsolid g hg _ ?_
    filter_upwards [coeFn_mulLp (IsBddMul.of_continuous (fourier n)) g] with x e
    rw [e, norm_mul, norm_fourier_apply, one_mul]
  exact bishop_mul_invariant_trivial hp α hα M hM (hmul 1) (hmul (-1)) hT

end MathFormal.Subspace.Bishop
