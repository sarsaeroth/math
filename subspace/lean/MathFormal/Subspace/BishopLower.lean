import MathFormal.Subspace.BishopSolid
import MathFormal.Subspace.BishopWindow
import MathFormal.Subspace.BishopDiverge
import Mathlib.Dynamics.Ergodic.AddCircle

/-!
# Theorem 1.1(ii) of the Bishop paper

The exceptional set of [CGMU] Lemma 4.2 has measure `≤ 20ε`; identity (4.1); and the divergence
of `∑ log(1 + ‖T̃ⁿ f‖)/(1 + n²)` when `σ(α) = ∞`.
-/

open MeasureTheory Filter Topology Finset Real
open scoped ENNReal

namespace MathFormal.Subspace.Bishop

theorem rep_coe (x : ℝ) : rep (x : Circ) = Int.fract x := by
  have := AddCircle.coe_equivIco_mk_apply (p := (1 : ℝ)) x
  simp only [div_one, mul_one] at this
  exact this

/-- Slope bound: `L` increases at rate at least `log q` on `(0, 1)`. -/
theorem Lq_slope (q : ℕ) (hq : 1 ≤ q) {y y' : ℝ} (hy : 0 < y) (hyy' : y ≤ y') (hy' : y' ≤ 1) :
    (y' - y) * log q ≤ Lq q y' - Lq q y := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  unfold Lq
  rw [← sum_sub_distrib]
  have hterm : ∀ ℓ ∈ range q, (y' - y) / ((ℓ : ℝ) + 1) ≤
      (1 + log ((y' + ℓ) / q)) - (1 + log ((y + ℓ) / q)) := by
    intro ℓ _
    have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    have h1 : 0 < y + ℓ := by linarith
    have h2 : 0 < y' + ℓ := by linarith
    have e : (1 + log ((y' + ℓ) / q)) - (1 + log ((y + ℓ) / q)) = log ((y' + ℓ) / (y + ℓ)) := by
      rw [log_div h2.ne' hq'.ne', log_div h1.ne' hq'.ne', log_div h2.ne' h1.ne']; ring
    rw [e]
    have h3 := one_sub_inv_le_log_of_pos (div_pos h2 h1)
    have h4 : 1 - ((y' + ℓ) / (y + ℓ))⁻¹ = (y' - y) / (y' + ℓ) := by field_simp; ring
    rw [h4] at h3
    refine le_trans ?_ h3
    exact div_le_div_of_nonneg_left (by linarith) h2 (by linarith)
  refine le_trans ?_ (sum_le_sum hterm)
  have hH : log (q : ℝ) ≤ ∑ ℓ ∈ range q, 1 / ((ℓ : ℝ) + 1) := by
    have h := log_add_one_le_harmonic q
    have e : ((harmonic q : ℚ) : ℝ) = ∑ ℓ ∈ range q, 1 / ((ℓ : ℝ) + 1) := by
      simp [harmonic]
    rw [e] at h
    have h5 : log (q : ℝ) ≤ log (((q + 1 : ℕ)) : ℝ) := log_le_log hq' (by push_cast; linarith)
    exact le_trans h5 h
  have e2 : ∑ ℓ ∈ range q, (y' - y) / ((ℓ : ℝ) + 1) =
      (y' - y) * ∑ ℓ ∈ range q, 1 / ((ℓ : ℝ) + 1) := by
    rw [mul_sum]; refine sum_congr rfl fun ℓ _ => by ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left hH (by linarith)

/-- The exceptional set on `[0, 1)`. -/
def Sbad (q : ℕ) (ε : ℝ) : Set ℝ :=
  {x | ¬ (2 * ε < x ∧ x < 1 - 2 * ε) ∨ |Lq q x| ≤ 8 * ε * log q}

theorem measurable_Lq (q : ℕ) : Measurable (Lq q) := by
  unfold Lq
  refine Finset.measurable_sum _ fun ℓ _ => ?_
  exact measurable_const.add (measurable_log.comp ((measurable_id.add_const _).div_const _))

theorem measurableSet_Sbad (q : ℕ) (ε : ℝ) : MeasurableSet (Sbad q ε) := by
  unfold Sbad
  rw [Set.setOf_or]
  refine MeasurableSet.union ?_ ?_
  · have e : {x : ℝ | ¬(2 * ε < x ∧ x < 1 - 2 * ε)} =
        ({x | 2 * ε < x} ∩ {x | x < 1 - 2 * ε})ᶜ := by ext x; rfl
    rw [e]
    exact ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)).compl
  · exact measurableSet_le (continuous_abs.measurable.comp (measurable_Lq q)) measurable_const

theorem volume_Sbad (q : ℕ) (hq : 2 ≤ q) (ε : ℝ) (hε : 0 < ε) :
    volume (Sbad q ε ∩ Set.Icc 0 1) ≤ ENNReal.ofReal (20 * ε) := by
  have hq1 : 1 ≤ q := by omega
  have hlogq : 0 < log (q : ℝ) := log_pos (by exact_mod_cast (show 1 < q by omega))
  have hsub : Sbad q ε ∩ Set.Icc 0 1 ⊆
      (Set.Icc 0 (2 * ε) ∪ Set.Icc (1 - 2 * ε) 1) ∪
        ({x | |Lq q x| ≤ 8 * ε * log q} ∩ Set.Ioc 0 1) ∪ {0} := by
    rintro x ⟨hx, hx0, hx1⟩
    rcases hx with h | h
    · left; left
      by_cases h1 : 2 * ε < x
      · right; exact ⟨by by_contra h2; exact h ⟨h1, not_le.mp h2⟩, hx1⟩
      · left; exact ⟨hx0, not_lt.mp h1⟩
    · rcases hx0.lt_or_eq with h0 | h0
      · left; right; exact ⟨h, h0, hx1⟩
      · right; exact h0.symm
  have hB : volume ({x | |Lq q x| ≤ 8 * ε * log q} ∩ Set.Ioc 0 1) ≤ ENNReal.ofReal (16 * ε) := by
    refine (Real.volume_le_diam _).trans (Metric.ediam_le fun x hx y hy => ?_)
    rw [edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨hxL, hx0, hx1⟩ := hx
    obtain ⟨hyL, hy0, hy1⟩ := hy
    simp only [Set.mem_setOf_eq] at hxL hyL
    have key : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 → |Lq q u| ≤ 8 * ε * log q →
        |Lq q v| ≤ 8 * ε * log q → v - u ≤ 16 * ε := by
      intro u v hu huv hv hLu hLv
      have hs := Lq_slope q hq1 hu huv hv
      have : (v - u) * log q ≤ 16 * ε * log q := by
        have := abs_le.mp hLu; have := abs_le.mp hLv; linarith
      exact le_of_mul_le_mul_right this hlogq
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact key x y hx0 h hy1 hxL hyL
    · rw [abs_of_nonneg (by linarith)]; exact key y x hy0 h hx1 hyL hxL
  calc volume (Sbad q ε ∩ Set.Icc 0 1)
      ≤ volume ((Set.Icc 0 (2 * ε) ∪ Set.Icc (1 - 2 * ε) 1) ∪
          ({x | |Lq q x| ≤ 8 * ε * log q} ∩ Set.Ioc 0 1) ∪ {0}) := measure_mono hsub
    _ ≤ (volume (Set.Icc (0 : ℝ) (2 * ε)) + volume (Set.Icc (1 - 2 * ε) (1 : ℝ))) +
          ENNReal.ofReal (16 * ε) + volume ({0} : Set ℝ) := by
        refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) hB)) le_rfl)
    _ = ENNReal.ofReal (20 * ε) := by
        rw [Real.volume_Icc, Real.volume_Icc, measure_singleton, add_zero,
          ← ENNReal.ofReal_add (by linarith) (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring

/-- The exceptional set `S_{q,ε} ⊆ 𝕋`, defined through `{q t}`. -/
def Sexc (q : ℕ) (ε : ℝ) : Set Circ := {y | rep (q • y) ∈ Sbad q ε}

theorem measurableSet_Sexc (q : ℕ) (ε : ℝ) : MeasurableSet (Sexc q ε) :=
  (measurable_rep.comp (measurable_const_smul (M := ℕ) q)) (measurableSet_Sbad q ε)

/-- **The exceptional set has measure `≤ 20ε`.** -/
theorem volume_Sexc (q : ℕ) (hq : 2 ≤ q) (ε : ℝ) (hε : 0 < ε) :
    volume (Sexc q ε) ≤ ENNReal.ofReal (20 * ε) := by
  have mp : MeasurePreserving (fun y : Circ => q • y) volume volume :=
    (AddCircle.ergodic_nsmul (T := (1 : ℝ)) (by omega : 1 < q)).toMeasurePreserving
  have hm : MeasurableSet {y : Circ | rep y ∈ Sbad q ε} :=
    measurable_rep (measurableSet_Sbad q ε)
  have e0 : Sexc q ε = (fun y : Circ => q • y) ⁻¹' {y : Circ | rep y ∈ Sbad q ε} := rfl
  have e1 : volume (Sexc q ε) = volume {y : Circ | rep y ∈ Sbad q ε} := by
    rw [e0]; exact mp.measure_preimage hm.nullMeasurableSet
  rw [e1]
  have mk := AddCircle.measurePreserving_mk (T := (1 : ℝ)) 0
  have hpre : MeasurableSet (((↑) : ℝ → Circ) ⁻¹' {y : Circ | rep y ∈ Sbad q ε}) :=
    (AddCircle.continuous_mk' (p := (1 : ℝ))).measurable hm
  rw [← mk.measure_preimage hm.nullMeasurableSet, Measure.restrict_apply hpre]
  refine le_trans (measure_mono ?_) (volume_Sbad q hq ε hε)
  rintro x ⟨hx, hx0, hx1⟩
  simp only [zero_add] at hx1
  simp only [Set.mem_preimage, Set.mem_setOf_eq, rep_coe] at hx
  rcases hx1.lt_or_eq with h | h
  · rw [Int.fract_eq_self.mpr ⟨hx0.le, h⟩] at hx
    exact ⟨hx, hx0.le, hx1⟩
  · subst h
    refine ⟨Or.inl fun h => by linarith [h.2], by norm_num, le_rfl⟩

section Operator

variable {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)]

/-- `T̃ = e · T_α`. -/
noncomputable def tBish (α : ℝ) (g : Lp ℂ p (volume : Measure Circ)) :
    Lp ℂ p (volume : Measure Circ) :=
  (Real.exp 1 : ℂ) • bishopLp α g

/-- The weight of `T̃ⁿ`: `Wₙ(x) = ∏_{j<n} e · rep(x + jα)`. -/
noncomputable def Wt (α : ℝ) (n : ℕ) (x : Circ) : ℝ :=
  ∏ j ∈ range n, (Real.exp 1 * rep (x + j • (α : Circ)))

theorem Wt_nonneg (α : ℝ) (n : ℕ) (x : Circ) : 0 ≤ Wt α n x :=
  prod_nonneg fun j _ => mul_nonneg (Real.exp_pos 1).le (rep_mem _).1

theorem measurable_Wt (α : ℝ) (n : ℕ) : Measurable (Wt α n) := by
  unfold Wt
  refine Finset.measurable_prod _ fun j _ => measurable_const.mul ?_
  exact measurable_rep.comp (measurable_add_const _)

theorem coeFn_tBish (α : ℝ) (g : Lp ℂ p (volume : Measure Circ)) :
    tBish α g =ᵐ[volume] fun x => (Real.exp 1 * rep x : ℝ) * g (x + (α : Circ)) := by
  have mp := measurePreserving_add_right (volume : Measure Circ) (α : Circ)
  filter_upwards [Lp.coeFn_smul (Real.exp 1 : ℂ) (bishopLp α g),
    coeFn_mulLp isBddMul_wgt (shiftLp α g), Lp.coeFn_compMeasurePreserving g mp] with x e1 e2 e3
  unfold tBish
  rw [e1, Pi.smul_apply, bishopLp, e2, shiftLp, e3]
  simp only [wgt, Function.comp_apply, smul_eq_mul]
  push_cast; ring

theorem Wt_succ (α : ℝ) (n : ℕ) (x : Circ) :
    Wt α (n + 1) x = Real.exp 1 * rep x * Wt α n (x + (α : Circ)) := by
  unfold Wt
  rw [prod_range_succ', zero_smul, add_zero, mul_comm]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rw [succ_nsmul']
  congr 2; abel

/-- `T̃ⁿ f (x) = Wₙ(x) f(x + nα)` a.e. -/
theorem coeFn_tBish_iter (α : ℝ) (n : ℕ) (f : Lp ℂ p (volume : Measure Circ)) :
    ((tBish α)^[n] f : Circ → ℂ) =ᵐ[volume] fun x => (Wt α n x : ℂ) * f (x + n • (α : Circ)) := by
  have mp := measurePreserving_add_right (volume : Measure Circ) (α : Circ)
  induction n with
  | zero => exact Eventually.of_forall fun x => by simp [Wt]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h2 := mp.quasiMeasurePreserving.ae_eq_comp ih
    filter_upwards [coeFn_tBish α ((tBish α)^[n] f), h2] with x e1 e2
    rw [e1]
    simp only [Function.comp_apply] at e2
    rw [e2, Wt_succ, show x + (α : Circ) + n • (α : Circ) = x + (n + 1) • (α : Circ) by
      rw [succ_nsmul']; abel]
    push_cast; ring

/-- The `n`-th backward iterate (as a function; it lies in `L^p` iff its norm is finite). -/
noncomputable def bwd (α : ℝ) (n : ℕ) (f : Lp ℂ p (volume : Measure Circ)) (t : Circ) : ℂ :=
  f (t - n • (α : Circ)) / (Wt α n (t - n • (α : Circ)) : ℂ)

/-- The norm of the backward iterate, `∞` if it is not in `L^p`. -/
noncomputable def bwdNorm (α : ℝ) (n : ℕ) (f : Lp ℂ p (volume : Measure Circ)) : ℝ≥0∞ :=
  eLpNorm (bwd α n f) p volume

theorem Wt_pos_ae (α : ℝ) (n : ℕ) : ∀ᵐ x ∂(volume : Measure Circ), 0 < Wt α n x := by
  have h : ∀ j : ℕ, ∀ᵐ x ∂(volume : Measure Circ), x + j • (α : Circ) ≠ 0 := by
    intro j
    have : (volume : Measure Circ) {-(j • (α : Circ))} = 0 := measure_singleton _
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with x hx h0
    apply hx
    rw [Set.mem_singleton_iff, eq_neg_iff_add_eq_zero, h0]
  filter_upwards [ae_all_iff.mpr h] with x hx
  refine prod_pos fun j _ => mul_pos (Real.exp_pos 1) ?_
  rcases (rep_mem (x + j • (α : Circ))).1.lt_or_eq with h | h
  · exact h
  · exfalso; apply hx j
    have : (x + j • (α : Circ) : Circ) = ((rep (x + j • (α : Circ)) : ℝ) : Circ) := by
      simp [rep]
    rw [this, ← h]; simp

/-- **Uniqueness of backward iterates.** If `T̃ⁿ h = f` then `h = bwd n f` a.e. -/
theorem bwd_unique (α : ℝ) (n : ℕ) (f h : Lp ℂ p (volume : Measure Circ))
    (hh : (tBish α)^[n] h = f) : (h : Circ → ℂ) =ᵐ[volume] bwd α n f := by
  set σ : Circ → Circ := fun x => x + n • (α : Circ)
  have mpσ : MeasurePreserving σ (volume : Measure Circ) volume :=
    measurePreserving_add_right volume _
  have e1 := coeFn_tBish_iter α n h
  rw [hh] at e1
  -- `h(x + nα) = f(x) / Wₙ(x)` a.e.
  have e2 : ∀ᵐ x ∂(volume : Measure Circ), h (σ x) = f x / (Wt α n x : ℂ) := by
    filter_upwards [e1, Wt_pos_ae α n] with x hx hW
    rw [hx]
    have : (Wt α n x : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
    show h (x + n • (α : Circ)) = _
    field_simp
  -- transport along `σ⁻¹`
  set τ : Circ → Circ := fun t => t - n • (α : Circ)
  have mpτ : MeasurePreserving τ (volume : Measure Circ) volume :=
    measurePreserving_sub_right volume _
  have e3 := mpτ.quasiMeasurePreserving.ae_eq_comp
    (show (fun x => h (σ x)) =ᵐ[volume] (fun x => f x / (Wt α n x : ℂ)) from e2)
  filter_upwards [e3] with t ht
  simp only [Function.comp_apply, σ, τ, sub_add_cancel] at ht
  rw [ht]; rfl


theorem eLpNorm_rpow_eq (hp : p ≠ ∞) (g : Circ → ℂ) (hg : AEStronglyMeasurable g volume) :
    eLpNorm g p volume ^ p.toReal = ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂(volume : Measure Circ) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1.out).ne'
  have hpr : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hg, one_div, ENNReal.rpow_inv_rpow hpr]

theorem enorm_ofReal_cast {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

theorem fwd_identity (hp : p ≠ ∞) (α : ℝ) (n : ℕ) (f : Lp ℂ p (volume : Measure Circ)) :
    eLpNorm ((tBish α)^[n] f) p volume ^ p.toReal =
      ∫⁻ t, ENNReal.ofReal (Wt α n (t - n • (α : Circ)) ^ p.toReal) * ‖f t‖ₑ ^ p.toReal := by
  set pr := p.toReal
  have hpr0 : 0 ≤ pr := ENNReal.toReal_nonneg
  set e : Circ → Circ := fun x => x + n • (α : Circ)
  have mpσ : MeasurePreserving e (volume : Measure Circ) volume :=
    measurePreserving_add_right volume _
  set e' : Circ → Circ := fun x => x - n • (α : Circ)
  have mpτ : MeasurePreserving e' (volume : Measure Circ) volume :=
    measurePreserving_sub_right volume _
  have hfm := (Lp.stronglyMeasurable f).measurable
  rw [eLpNorm_rpow_eq hp _ (Lp.aestronglyMeasurable _)]
  have h1 : (∫⁻ x, ‖((tBish α)^[n] f : Circ → ℂ) x‖ₑ ^ pr) =
      ∫⁻ x, (fun t => ENNReal.ofReal (Wt α n (t - n • (α : Circ)) ^ pr) * ‖f t‖ₑ ^ pr) (e x) := by
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_tBish_iter α n f] with x hx
    rw [hx, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hpr0, enorm_ofReal_cast (Wt_nonneg α n x),
      ENNReal.ofReal_rpow_of_nonneg (Wt_nonneg α n x) hpr0]
    simp [e]
  rw [h1]
  exact mpσ.lintegral_comp
    (f := fun t => ENNReal.ofReal (Wt α n (t - n • (α : Circ)) ^ pr) * ‖f t‖ₑ ^ pr)
    ((((measurable_Wt α n).comp (measurable_sub_const _)).pow_const pr).ennreal_ofReal.mul
      (hfm.eNorm.pow_const pr))

theorem bwd_identity (hp : p ≠ ∞) (α : ℝ) (n : ℕ) (f : Lp ℂ p (volume : Measure Circ)) :
    bwdNorm α n f ^ p.toReal =
      ∫⁻ t, (ENNReal.ofReal (Wt α n t ^ p.toReal))⁻¹ * ‖f t‖ₑ ^ p.toReal := by
  set pr := p.toReal
  have hpr0 : 0 ≤ pr := ENNReal.toReal_nonneg
  set e : Circ → Circ := fun x => x + n • (α : Circ)
  have mpσ : MeasurePreserving e (volume : Measure Circ) volume :=
    measurePreserving_add_right volume _
  set e' : Circ → Circ := fun x => x - n • (α : Circ)
  have mpτ : MeasurePreserving e' (volume : Measure Circ) volume :=
    measurePreserving_sub_right volume _
  have hfm := (Lp.stronglyMeasurable f).measurable
  have hbm : AEStronglyMeasurable (bwd α n f) volume := by
    unfold bwd
    exact ((hfm.comp (measurable_sub_const _)).div (Complex.measurable_ofReal.comp
      ((measurable_Wt α n).comp (measurable_sub_const _)))).aestronglyMeasurable
  rw [bwdNorm, eLpNorm_rpow_eq hp _ hbm]
  have hpos := mpτ.quasiMeasurePreserving.ae (Wt_pos_ae α n)
  have h1 : (∫⁻ x, ‖bwd α n f x‖ₑ ^ pr) =
      ∫⁻ x, (fun t => (ENNReal.ofReal (Wt α n t ^ pr))⁻¹ * ‖f t‖ₑ ^ pr) (e' x) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hpos] with x hx
    have hx' : 0 < Wt α n (x - n • (α : Circ)) := hx
    show ‖bwd α n f x‖ₑ ^ pr = (ENNReal.ofReal (Wt α n (x - n • (α : Circ)) ^ pr))⁻¹ *
      ‖f (x - n • (α : Circ))‖ₑ ^ pr
    rw [bwd, ← ofReal_norm, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx', ENNReal.ofReal_div_of_pos hx', ENNReal.div_rpow_of_nonneg _ _ hpr0,
      ENNReal.ofReal_rpow_of_nonneg hx'.le hpr0, ofReal_norm, div_eq_mul_inv, mul_comm]
  rw [h1]
  exact mpτ.lintegral_comp
    (f := fun t => (ENNReal.ofReal (Wt α n t ^ pr))⁻¹ * ‖f t‖ₑ ^ pr)
    ((((measurable_Wt α n).pow_const pr).ennreal_ofReal.inv).mul (hfm.eNorm.pow_const pr))

/-- **Identity (4.1).** -/
theorem identity_41 (hp : p ≠ ∞) (α : ℝ) (n : ℕ) (f : Lp ℂ p (volume : Measure Circ)) :
    eLpNorm ((tBish α)^[n] f) p volume ^ p.toReal + bwdNorm α n f ^ p.toReal =
      ∫⁻ t, (ENNReal.ofReal (Wt α n (t - n • (α : Circ)) ^ p.toReal) +
        (ENNReal.ofReal (Wt α n t ^ p.toReal))⁻¹) * ‖f t‖ₑ ^ p.toReal := by
  set pr := p.toReal
  have hF := fwd_identity hp α n f
  have hB := bwd_identity hp α n f
  have hfm := (Lp.stronglyMeasurable f).measurable
  rw [hF, hB, ← lintegral_add_left']
  · refine lintegral_congr fun t => ?_
    ring
  · have hW : Measurable fun t : Circ => Wt α n (t - n • (α : Circ)) :=
      (measurable_Wt α n).comp (measurable_sub_const _)
    exact ((hW.pow_const pr).ennreal_ofReal.mul
      ((Lp.stronglyMeasurable f).measurable.eNorm.pow_const pr)).aemeasurable


end Operator

theorem coe_rep (x : Circ) : ((rep x : ℝ) : Circ) = x := by simp [rep]

/-- `Wₙ = exp Lₙ` where all the fractional parts are positive. -/
theorem Wt_eq_exp (α t₀ : ℝ) (j₀ : ℤ) (n : ℕ)
    (hpos : ∀ i < n, 0 < Int.fract (t₀ + ((j₀ + i : ℤ) : ℝ) * α)) :
    Wt α n ((t₀ : Circ) + j₀ • (α : Circ)) = Real.exp (Lsum α t₀ j₀ n) := by
  unfold Wt Lsum
  rw [Real.exp_sum]
  refine prod_congr rfl fun i hi => ?_
  have e : (t₀ : Circ) + j₀ • (α : Circ) + i • (α : Circ) =
      ((t₀ + ((j₀ + i : ℤ) : ℝ) * α : ℝ) : Circ) := by
    rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, add_zsmul, natCast_zsmul,
      add_assoc]
  rw [e, rep_coe, Real.exp_add, Real.exp_log (hpos i (mem_range.mp hi))]

section Window

variable (α : ℝ) (a : ℤ) (q Q : ℕ) (hcop : Int.gcd a q = 1) (hq : 2 ≤ q) (hQ : 0 < Q)
  (happ : |(q : ℝ) * α - a| < 1 / Q)
  (ε : ℝ) (hε : 0 < ε) (hε4 : ε < 1 / 4) (n : ℕ) (hnQ : (n : ℝ) ≤ ε ^ 2 * Q / q)
  (hn1 : (q : ℝ) ^ 2 * log q / ε ^ 2 ≤ n)

include hcop hq hQ happ hε hε4 hnQ hn1 in
/-- **Pointwise lower bound off the exceptional set.** -/
theorem pointwise_bound (r : ℝ) (hr : 0 ≤ r) (t : Circ) (ht : t ∉ Sexc q ε) :
    ENNReal.ofReal (Real.exp (r * (ε * n * log q / q))) ≤
      ENNReal.ofReal (Wt α n (t - n • (α : Circ)) ^ r) + (ENNReal.ofReal (Wt α n t ^ r))⁻¹ := by
  set t₀ := rep t
  have htt : (t₀ : Circ) = t := coe_rep t
  have hrq : rep (q • t) = Int.fract ((q : ℝ) * t₀) := by
    rw [← htt, ← AddCircle.coe_nsmul, nsmul_eq_mul, rep_coe]
  simp only [Sexc, Set.mem_setOf_eq, Sbad, hrq, not_or, not_not, not_le] at ht
  obtain ⟨⟨ht1, ht2⟩, hL⟩ := ht
  obtain ⟨s, hs, h0, hn⟩ := cgmu_lemma42_sign α a q Q hcop hq hQ happ ε hε hε4 n hnQ hn1 t₀
    ht1 ht2 hL
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hpos : ∀ j₀ : ℤ, (∀ i < n, |((j₀ + i : ℤ) : ℝ)| ≤ n) →
      ∀ i < n, 0 < Int.fract (t₀ + ((j₀ + i : ℤ) : ℝ) * α) := fun j₀ hj i hi =>
    lt_of_lt_of_le (div_pos hε hq')
      (pert α a q Q hq hQ happ ε hε n hnQ t₀ ht1 ht2 _ (hj i hi)).1
  have hj0 : ∀ i < n, |(((0 : ℤ) + i : ℤ) : ℝ)| ≤ n := fun i hi => by
    push_cast; rw [zero_add, abs_of_nonneg (by positivity)]; exact_mod_cast hi.le
  have hjn : ∀ i < n, |(((-(n : ℤ)) + i : ℤ) : ℝ)| ≤ n := fun i hi => by
    push_cast
    rw [abs_le]; constructor
    · linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    · have : (i : ℝ) < n := by exact_mod_cast hi
      linarith
  have hW0 : Wt α n t = Real.exp (Lsum α t₀ 0 n) := by
    have := Wt_eq_exp α t₀ 0 n (hpos 0 hj0)
    rw [zero_smul, add_zero, htt] at this
    exact this
  have hWn : Wt α n (t - n • (α : Circ)) = Real.exp (Lsum α t₀ (-n) n) := by
    have := Wt_eq_exp α t₀ (-n) n (hpos (-n) hjn)
    rw [neg_zsmul, natCast_zsmul, ← sub_eq_add_neg, htt] at this
    exact this
  set c := ε * n * log q / q
  rcases hs with rfl | rfl
  · -- `Lₙ(t - nα) > c`
    rw [one_mul] at hn
    refine le_trans ?_ le_self_add
    rw [hWn, ← Real.exp_mul]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp, mul_comm (Lsum α t₀ (-n) n)]
    exact mul_le_mul_of_nonneg_left hn.le hr
  · -- `Lₙ(t) < -c`
    refine le_trans ?_ le_add_self
    rw [hW0, ← Real.exp_mul, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp]
    nlinarith

include hcop hq hQ happ hε hε4 hnQ hn1 in
/-- **Lower bound on a window.** -/
theorem window_bound {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (f : Lp ℂ p (volume : Measure Circ)) :
    ENNReal.ofReal (Real.exp (p.toReal * (ε * n * log q / q))) *
        ∫⁻ t in (Sexc q ε)ᶜ, ‖f t‖ₑ ^ p.toReal ≤
      eLpNorm ((tBish α)^[n] f) p volume ^ p.toReal + bwdNorm α n f ^ p.toReal := by
  set pr := p.toReal
  have hpr0 : 0 ≤ pr := ENNReal.toReal_nonneg
  have hfm := (Lp.stronglyMeasurable f).measurable
  rw [identity_41 hp α n f, ← lintegral_const_mul _ (hfm.eNorm.pow_const pr)]
  refine le_trans (setLIntegral_mono ?_ fun t ht => ?_) (setLIntegral_le_lintegral _ _)
  · exact (((((measurable_Wt α n).comp (measurable_sub_const _)).pow_const pr).ennreal_ofReal).add
      (((measurable_Wt α n).pow_const pr).ennreal_ofReal.inv)).mul (hfm.eNorm.pow_const pr)
  · gcongr
    exact pointwise_bound α a q Q hcop hq hQ happ ε hε hε4 n hnQ hn1 pr hpr0 t ht

include hcop hq hQ happ hε hε4 hnQ hn1 in
/-- **Signed pointwise bound.** The sign is that of `L({q t})`, independent of `n`. -/
theorem pointwise_bound_signed (r : ℝ) (hr : 0 ≤ r) (t : Circ) (ht : t ∉ Sexc q ε) :
    (0 ≤ Lq q (rep (q • t)) →
      Real.exp (r * (ε * n * log q / q)) ≤ Wt α n (t - n • (α : Circ)) ^ r) ∧
    (Lq q (rep (q • t)) < 0 →
      Real.exp (r * (ε * n * log q / q)) ≤ (Wt α n t ^ r)⁻¹) := by
  set t₀ := rep t
  have htt : (t₀ : Circ) = t := coe_rep t
  have hrq : rep (q • t) = Int.fract ((q : ℝ) * t₀) := by
    rw [← htt, ← AddCircle.coe_nsmul, nsmul_eq_mul, rep_coe]
  rw [hrq]
  simp only [Sexc, Set.mem_setOf_eq, Sbad, hrq, not_or, not_not, not_le] at ht
  obtain ⟨⟨ht1, ht2⟩, hL⟩ := ht
  obtain ⟨h0, hn⟩ := cgmu_lemma42_sign_explicit α a q Q hcop hq hQ happ ε hε hε4 n hnQ hn1 t₀
    ht1 ht2 hL
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hpos : ∀ j₀ : ℤ, (∀ i < n, |((j₀ + i : ℤ) : ℝ)| ≤ n) →
      ∀ i < n, 0 < Int.fract (t₀ + ((j₀ + i : ℤ) : ℝ) * α) := fun j₀ hj i hi =>
    lt_of_lt_of_le (div_pos hε hq')
      (pert α a q Q hq hQ happ ε hε n hnQ t₀ ht1 ht2 _ (hj i hi)).1
  have hj0 : ∀ i < n, |(((0 : ℤ) + i : ℤ) : ℝ)| ≤ n := fun i hi => by
    push_cast; rw [zero_add, abs_of_nonneg (by positivity)]; exact_mod_cast hi.le
  have hjn : ∀ i < n, |(((-(n : ℤ)) + i : ℤ) : ℝ)| ≤ n := fun i hi => by
    push_cast
    rw [abs_le]; constructor
    · linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    · have : (i : ℝ) < n := by exact_mod_cast hi
      linarith
  have hW0 : Wt α n t = Real.exp (Lsum α t₀ 0 n) := by
    have := Wt_eq_exp α t₀ 0 n (hpos 0 hj0)
    rw [zero_smul, add_zero, htt] at this
    exact this
  have hWn : Wt α n (t - n • (α : Circ)) = Real.exp (Lsum α t₀ (-n) n) := by
    have := Wt_eq_exp α t₀ (-n) n (hpos (-n) hjn)
    rw [neg_zsmul, natCast_zsmul, ← sub_eq_add_neg, htt] at this
    exact this
  constructor
  · intro hΛ
    rw [if_pos hΛ, one_mul] at hn
    rw [hWn, ← Real.exp_mul, Real.exp_le_exp, mul_comm (Lsum α t₀ (-n) n)]
    exact mul_le_mul_of_nonneg_left hn.le hr
  · intro hΛ
    rw [if_neg (not_le.mpr hΛ)] at h0
    rw [hW0, ← Real.exp_mul, ← Real.exp_neg, Real.exp_le_exp]
    nlinarith

end Window

/-- **Sign split** (equation (eq:sign) of the paper). On one of the two halves of `Sᶜ`, cut by the
sign of `L({qt})`, the function `f` keeps a quarter of its `p`-th power mass. Hence one of
`‖T̃ⁿ f‖^p`, `‖T̃⁻ⁿ f‖^p` is `≥ e^{p c_n} N/4` for every `n` in the window, with the same sign
for all `n`. -/
theorem sign_split (α : ℝ) (a : ℤ) (q Q : ℕ) (hcop : Int.gcd a q = 1) (hq : 2 ≤ q) (hQ : 0 < Q)
    (happ : |(q : ℝ) * α - a| < 1 / Q) (ε : ℝ) (hε : 0 < ε) (hε4 : ε < 1 / 4)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (f : Lp ℂ p (volume : Measure Circ)) (N : ℝ≥0∞)
    (hN : N / 2 ≤ ∫⁻ t in (Sexc q ε)ᶜ, ‖f t‖ₑ ^ p.toReal) :
    ∃ σ : Bool, ∀ n : ℕ, (n : ℝ) ≤ ε ^ 2 * Q / q → (q : ℝ) ^ 2 * log q / ε ^ 2 ≤ n →
      ENNReal.ofReal (Real.exp (p.toReal * (ε * n * log q / q))) * (N / 2 / 2) ≤
        (if σ then eLpNorm ((tBish α)^[n] f) p volume ^ p.toReal else bwdNorm α n f ^ p.toReal) := by
  set pr := p.toReal
  have hpr0 : 0 ≤ pr := ENNReal.toReal_nonneg
  set S := Sexc q ε
  have hSm : MeasurableSet S := measurableSet_Sexc q ε
  have hLm : Measurable fun t : Circ => Lq q (rep (q • t)) :=
    (measurable_Lq q).comp (measurable_rep.comp (measurable_const_smul (M := ℕ) q))
  set Pp := Sᶜ ∩ {t | 0 ≤ Lq q (rep (q • t))}
  set Pm := Sᶜ ∩ {t | Lq q (rep (q • t)) < 0}
  have hPpm : MeasurableSet Pp := hSm.compl.inter (measurableSet_le measurable_const hLm)
  have hPmm : MeasurableSet Pm := hSm.compl.inter (measurableSet_lt hLm measurable_const)
  have hunion : Sᶜ = Pp ∪ Pm := by
    ext t; simp only [Pp, Pm, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro h; rcases le_or_gt 0 (Lq q (rep (q • t))) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  have hdisj : Disjoint Pp Pm := by
    rw [Set.disjoint_left]; rintro t ⟨-, h1⟩ ⟨-, h2⟩
    simp only [Set.mem_setOf_eq] at h1 h2; linarith
  have hfm := (Lp.stronglyMeasurable f).measurable
  set g : Circ → ℝ≥0∞ := fun t => ‖f t‖ₑ ^ pr
  have hsplit : ∫⁻ t in Sᶜ, g t = (∫⁻ t in Pp, g t) + ∫⁻ t in Pm, g t := by
    rw [hunion, lintegral_union hPmm hdisj]
  by_cases hbig : N / 2 / 2 ≤ ∫⁻ t in Pp, g t
  · refine ⟨true, fun n hnQ hn1 => ?_⟩
    simp only [if_true]
    rw [fwd_identity hp α n f]
    calc ENNReal.ofReal (Real.exp (pr * (ε * n * log q / q))) * (N / 2 / 2)
        ≤ ENNReal.ofReal (Real.exp (pr * (ε * n * log q / q))) * ∫⁻ t in Pp, g t := by gcongr
      _ = ∫⁻ t in Pp, ENNReal.ofReal (Real.exp (pr * (ε * n * log q / q))) * g t :=
          (lintegral_const_mul _ (hfm.eNorm.pow_const pr)).symm
      _ ≤ ∫⁻ t in Pp, ENNReal.ofReal (Wt α n (t - n • (α : Circ)) ^ pr) * g t := by
          refine setLIntegral_mono' hPpm fun t ht => ?_
          gcongr
          exact (pointwise_bound_signed α a q Q hcop hq hQ happ ε hε hε4 n hnQ hn1 pr hpr0 t
            ht.1).1 ht.2
      _ ≤ ∫⁻ t, ENNReal.ofReal (Wt α n (t - n • (α : Circ)) ^ pr) * g t :=
          setLIntegral_le_lintegral _ _
  · refine ⟨false, fun n hnQ hn1 => ?_⟩
    simp only [Bool.false_eq_true, if_false]
    have hsm : N / 2 / 2 ≤ ∫⁻ t in Pm, g t := by
      by_contra h
      push Not at hbig h
      have : ∫⁻ t in Sᶜ, g t < N / 2 := by
        rw [hsplit]
        calc _ < N / 2 / 2 + N / 2 / 2 := ENNReal.add_lt_add hbig h
          _ = N / 2 := ENNReal.add_halves _
      exact absurd hN (not_le.mpr this)
    rw [bwd_identity hp α n f]
    calc ENNReal.ofReal (Real.exp (pr * (ε * n * log q / q))) * (N / 2 / 2)
        ≤ ENNReal.ofReal (Real.exp (pr * (ε * n * log q / q))) * ∫⁻ t in Pm, g t := by gcongr
      _ = ∫⁻ t in Pm, ENNReal.ofReal (Real.exp (pr * (ε * n * log q / q))) * g t :=
          (lintegral_const_mul _ (hfm.eNorm.pow_const pr)).symm
      _ ≤ ∫⁻ t in Pm, (ENNReal.ofReal (Wt α n t ^ pr))⁻¹ * g t := by
          refine setLIntegral_mono' hPmm fun t ht => ?_
          gcongr
          have h := (pointwise_bound_signed α a q Q hcop hq hQ happ ε hε hε4 n hnQ hn1 pr hpr0 t
            ht.1).2 ht.2
          have hW : 0 < Wt α n t ^ pr := by
            have : 0 < (Wt α n t ^ pr)⁻¹ := lt_of_lt_of_le (Real.exp_pos _) h
            exact inv_pos.mp this
          rw [← ENNReal.ofReal_inv_of_pos hW]
          exact ENNReal.ofReal_le_ofReal h
      _ ≤ ∫⁻ t, (ENNReal.ofReal (Wt α n t ^ pr))⁻¹ * g t := setLIntegral_le_lintegral _ _

/-- From `A^p + B^p ≥ e^{pc} N/2` to `log(1 + A) + log(1 + B) ≥ c + log(N/4)/p`. -/
theorem log_pair_lower (A B pr c Nr : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hpr : 0 < pr) (hN : 0 < Nr)
    (h : Real.exp (pr * c) * (Nr / 2) ≤ A ^ pr + B ^ pr) :
    c + log (Nr / 4) / pr ≤ log (1 + A) + log (1 + B) := by
  set M := max A B
  have hM0 : 0 ≤ M := le_max_of_le_left hA
  have hAM : A ^ pr ≤ M ^ pr := rpow_le_rpow hA (le_max_left _ _) hpr.le
  have hBM : B ^ pr ≤ M ^ pr := rpow_le_rpow hB (le_max_right _ _) hpr.le
  have hpos : 0 < Real.exp (pr * c) * (Nr / 4) := by positivity
  have hle : Real.exp (pr * c) * (Nr / 4) ≤ M ^ pr := by nlinarith
  have hMpos : 0 < M := by
    rcases hM0.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_rpow hpr.ne'] at hle; linarith
  have hlog := log_le_log hpos hle
  rw [log_mul (Real.exp_pos _).ne' (by positivity), log_exp, log_rpow hMpos] at hlog
  have h1 : c + log (Nr / 4) / pr ≤ log M := by
    have : (c + log (Nr / 4) / pr) * pr ≤ log M * pr := by
      rw [add_mul, div_mul_cancel₀ _ hpr.ne']; linarith
    exact le_of_mul_le_mul_right this hpr
  have h2 : log M ≤ log (1 + M) := log_le_log hMpos (by linarith)
  have hA0 : 0 ≤ log (1 + A) := log_nonneg (by linarith)
  have hB0 : 0 ≤ log (1 + B) := log_nonneg (by linarith)
  rcases le_total A B with hab | hab
  · have : M = B := max_eq_right hab
    rw [this] at h2 h1; linarith
  · have : M = A := max_eq_left hab
    rw [this] at h2 h1; linarith

/-- **Theorem 1.1(ii).** If `σ(α) = ∞`, then for every nonzero `f ∈ L^p` either some backward
iterate fails to exist in `L^p`, or `∑ₙ [log(1 + ‖T̃ⁿ f‖) + log(1 + ‖T̃⁻ⁿ f‖)]/(1 + n²) = ∞`.
Here `qₖ` are the convergent denominators of `α` (any sequence with the listed properties). -/
theorem bishop_atzmon_divergence {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (α : ℝ)
    (q : ℕ → ℕ) (a : ℕ → ℤ) (hq2 : ∀ k, 2 ≤ q k) (hmono : ∀ k, q k ≤ q (k + 1))
    (hgrow : ∀ k, 2 * q k ≤ q (k + 2)) (hcop : ∀ k, Int.gcd (a k) (q k) = 1)
    (happ : ∀ k, |(q k : ℝ) * α - a k| < 1 / q (k + 1))
    (hσ : ¬ Summable fun k => log (q k) * log (q (k + 1)) / q k)
    (f : Lp ℂ p (volume : Measure Circ)) (hf : f ≠ 0) :
    (∃ n, bwdNorm α n f = ∞) ∨
      ¬ Summable (fun n : ℕ => (log (1 + ‖(tBish α)^[n] f‖) + log (1 + (bwdNorm α n f).toReal)) /
        (1 + (n : ℝ) ^ 2)) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hfin, hsum⟩ := hcon
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  set pr := p.toReal
  have hpr : 0 < pr := ENNReal.toReal_pos hp0 hp
  set N := ∫⁻ x, ‖f x‖ₑ ^ pr ∂(volume : Measure Circ)
  have hN : eLpNorm f p volume ^ pr = N := eLpNorm_rpow_eq hp _ (Lp.aestronglyMeasurable f)
  have hNtop : N ≠ ∞ := by
    rw [← hN]; exact ENNReal.rpow_ne_top_of_nonneg hpr.le (Lp.eLpNorm_ne_top f)
  have hN0 : N ≠ 0 := by
    rw [← hN]
    intro h
    rw [ENNReal.rpow_eq_zero_iff] at h
    rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
    · apply hf
      rw [← Lp.norm_eq_zero_iff (zero_lt_one.trans_le (Fact.out : 1 ≤ p)), Lp.norm_def, h1]; rfl
    · linarith
  -- choice of `ε`
  obtain ⟨δ, hδ, hδs⟩ := exists_pos_setLIntegral_lt_of_measure_lt (μ := (volume : Measure Circ))
    hNtop (ε := N / 2) (by simp [hN0])
  obtain ⟨r, hr0, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  have hr : 0 < r := by simpa using hr1
  set ε := min (1 / 8) (r / 20)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε4 : ε < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε20 : 20 * ε ≤ r := by have := min_le_right (1 / 8 : ℝ) (r / 20); linarith
  have hfm := (Lp.stronglyMeasurable f).measurable
  have hSc : ∀ k, N / 2 ≤ ∫⁻ t in (Sexc (q k) ε)ᶜ, ‖f t‖ₑ ^ pr := by
    intro k
    have hvol : (volume : Measure Circ) (Sexc (q k) ε) < δ :=
      lt_of_le_of_lt ((volume_Sexc (q k) (hq2 k) ε hε).trans
        (ENNReal.ofReal_le_ofReal hε20)) hr2
    have h1 := hδs _ hvol
    have h2 := lintegral_add_compl (μ := (volume : Measure Circ)) (fun t => ‖f t‖ₑ ^ pr)
      (measurableSet_Sexc (q k) ε)
    by_contra hlt
    push Not at hlt
    have : N < N / 2 + N / 2 := by
      calc N = _ := h2.symm
        _ < N / 2 + N / 2 := ENNReal.add_lt_add h1 hlt
    rw [ENNReal.add_halves] at this
    exact lt_irrefl _ this
  set Nr := N.toReal
  have hNr : 0 < Nr := ENNReal.toReal_pos hN0 hNtop
  set K := |log (Nr / 4) / pr|
  set b : ℕ → ℝ := fun n => (log (1 + ‖(tBish α)^[n] f‖) + log (1 + (bwdNorm α n f).toReal)) /
    (1 + (n : ℝ) ^ 2)
  have hb0 : ∀ n, 0 ≤ b n := fun n => by
    simp only [b]
    have := log_nonneg (show (1 : ℝ) ≤ 1 + ‖(tBish α)^[n] f‖ by linarith [norm_nonneg ((tBish α)^[n] f)])
    have := log_nonneg (show (1 : ℝ) ≤ 1 + (bwdNorm α n f).toReal by linarith [ENNReal.toReal_nonneg (a := bwdNorm α n f)])
    positivity
  refine divergence_core q hq2 hmono hgrow hσ ε hε (by linarith) b hb0 K (abs_nonneg _) ?_ hsum
  intro k n hn1 hnQ
  have hQ : 0 < q (k + 1) := by linarith [hq2 (k + 1)]
  have hw := window_bound α (a k) (q k) (q (k + 1)) (hcop k) (hq2 k) hQ (happ k) ε hε hε4 n hnQ hn1
    hp f
  set c := ε * n * log (q k) / q k
  set A := ‖(tBish α)^[n] f‖
  set B := (bwdNorm α n f).toReal
  have hAe : eLpNorm ((tBish α)^[n] f) p volume ^ pr = ENNReal.ofReal (A ^ pr) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr.le, Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have hBe : bwdNorm α n f ^ pr = ENNReal.ofReal (B ^ pr) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hpr.le, ENNReal.ofReal_toReal (hfin n)]
  have hL : ENNReal.ofReal (Real.exp (pr * c) * (Nr / 2)) ≤
      ENNReal.ofReal (Real.exp (pr * c)) * ∫⁻ t in (Sexc (q k) ε)ᶜ, ‖f t‖ₑ ^ pr := by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    gcongr
    refine le_trans (le_of_eq ?_) (hSc k)
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_toReal hNtop]; simp
  have hineq := hL.trans hw
  rw [hAe, hBe, ← ENNReal.ofReal_add (by positivity) (by positivity)] at hineq
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hineq
  have hlog := log_pair_lower A B pr c Nr (norm_nonneg _) ENNReal.toReal_nonneg hpr hNr hreal
  show (c - K) / (1 + (n : ℝ) ^ 2) ≤ b n
  simp only [b]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := neg_abs_le (log (Nr / 4) / pr)
  linarith

end MathFormal.Subspace.Bishop
