import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Fourier.Inversion

/-!
# A sampling inequality with aliasing error

For `f : ℝ → ℂ` continuous and integrable, with `𝓕 f` integrable and `O(|ξ|⁻²)`, and with
summable samples,

  `‖f x‖ ≤ ∑ₙ ‖f n‖ + 2 ∫_{(-1/2, 1/2]ᶜ} ‖𝓕 f‖`.

Poisson summation applied to `𝓕 f` gives `∑ₘ 𝓕 f (η + m) = ∑ₙ f(-n) e^{2πinη}`. Inversion then
gives `f(x) = ∫ 𝓕 f (η) e^{2πiηx} dη`, and the aliased terms `m ≠ 0` are bounded by the tail of
`‖𝓕 f‖` outside `(-1/2, 1/2]`.
-/

open MeasureTheory Filter Topology Real Complex FourierTransform
open scoped ENNReal

namespace MathFormal.Subspace.Windowed

theorem continuous_fourier_of_integrable (f : ℝ → ℂ) (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf

/-- Unit intervals centred at integers. -/
noncomputable def cell (m : ℤ) : Set ℝ := Set.Ioc ((m : ℝ) - 1 / 2) (m + 1 / 2)

theorem cell_disjoint : Pairwise fun m m' : ℤ => Disjoint (cell m) (cell m') := by
  intro m m' hne
  rw [Set.disjoint_left]
  rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
  apply hne
  have a : (m : ℝ) - m' < 1 := by linarith
  have b : (m' : ℝ) - m < 1 := by linarith
  have a' : m - m' < 1 := by exact_mod_cast a
  have b' : m' - m < 1 := by exact_mod_cast b
  omega

theorem lintegral_cell_shift (G : ℝ → ℝ≥0∞) (hG : Measurable G) (m : ℤ) :
    ∫⁻ η in cell 0, G (η + m) = ∫⁻ η in cell m, G η := by
  have hs : MeasurableSet (cell m) := measurableSet_Ioc
  have h0 : MeasurableSet (cell 0) := measurableSet_Ioc
  rw [← lintegral_indicator h0, ← lintegral_indicator hs]
  rw [← lintegral_add_right_eq_self (fun η => (cell m).indicator G η) (m : ℝ)]
  congr 1; funext η
  by_cases h : η ∈ cell 0
  · have h' : η + m ∈ cell m := by
      simp only [cell, Set.mem_Ioc, Int.cast_zero, zero_sub, zero_add] at h ⊢
      constructor <;> linarith [h.1, h.2]
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
  · have h' : η + m ∉ cell m := by
      intro hm; apply h
      simp only [cell, Set.mem_Ioc, Int.cast_zero, zero_sub, zero_add] at hm ⊢
      constructor <;> linarith [hm.1, hm.2]
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']

/-- **Sampling inequality.** -/
theorem sampling_bound (f : ℝ → ℂ) (hfc : Continuous f) (hfi : Integrable f)
    (hFi : Integrable (𝓕 f)) (hfs : Summable fun n : ℤ => ‖f n‖)
    (hFo : (𝓕 f) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ))) (x : ℝ) :
    ‖f x‖ ≤ ∑' n : ℤ, ‖f n‖ + 2 * (∫⁻ η in (cell 0)ᶜ, ‖𝓕 f η‖ₑ).toReal := by
  set F := 𝓕 f
  have hFc : Continuous F := continuous_fourier_of_integrable f hfi
  set Fc : C(ℝ, ℂ) := ⟨F, hFc⟩
  have h_norm : ∀ K : TopologicalSpace.Compacts ℝ,
      Summable fun n : ℤ => ‖(Fc.comp (ContinuousMap.addRight (n : ℝ))).restrict K‖ :=
    fun K => summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
      ((isBigO_norm_restrict_cocompact Fc (by norm_num : (0 : ℝ) < 2) hFo K).comp_tendsto
        Int.tendsto_coe_cofinite)
  have hsumF : ∀ η : ℝ, Summable fun m : ℤ => ‖F (η + m)‖ := by
    intro η
    set K : TopologicalSpace.Compacts ℝ := ⟨{η}, isCompact_singleton⟩
    refine (h_norm K).of_nonneg_of_le (fun m => norm_nonneg _) fun m => ?_
    have := ContinuousMap.norm_coe_le_norm ((Fc.comp (ContinuousMap.addRight (m : ℝ))).restrict K)
      ⟨η, rfl⟩
    have e : ((Fc.comp (ContinuousMap.addRight (m : ℝ))).restrict K) ⟨η, rfl⟩ = F (η + m) := rfl
    rw [e] at this
    exact this
  have hinv : 𝓕⁻ F = f := hfc.fourierInv_fourier_eq hfi hFi
  have hFF : ∀ n : ℤ, 𝓕 F n = f (-n) := by
    intro n
    have := congrFun hinv (-(n : ℝ))
    rw [fourierInv_eq_fourier_neg, neg_neg] at this
    exact this
  have hsum𝓕 : Summable fun n : ℤ => 𝓕 F n := by
    simp_rw [hFF]
    have h1 : Summable fun n : ℤ => f n := hfs.of_norm
    exact (h1.comp_injective neg_injective).congr fun n => by simp
  have hP : ∀ η : ℝ, ∑' m : ℤ, F (η + m) = ∑' n : ℤ, 𝓕 F n * fourier n (η : UnitAddCircle) :=
    fun η => Real.tsum_eq_tsum_fourier (f := Fc) h_norm hsum𝓕 η
  set Sf := ∑' n : ℤ, ‖f n‖
  have hS : ∀ η : ℝ, ‖∑' n : ℤ, 𝓕 F n * fourier n (η : UnitAddCircle)‖ ≤ Sf := by
    intro η
    have hs : Summable fun n : ℤ => ‖𝓕 F n * fourier n (η : UnitAddCircle)‖ := by
      simp_rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one, hFF]
      exact (hfs.comp_injective neg_injective).congr fun n => by simp
    refine (norm_tsum_le_tsum_norm hs).trans (le_of_eq ?_)
    simp_rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one, hFF]
    exact (Equiv.neg ℤ).tsum_eq (fun n => ‖f n‖) |>.trans rfl |> fun h => by
      simpa using (Equiv.neg ℤ).tsum_eq (fun n : ℤ => ‖f n‖)
  -- `‖F η‖ ≤ Sf + ∑_{m ≠ 0} ‖F (η + m)‖`
  set T : ℝ → ℝ≥0∞ := fun η => ∑' m : ℤ, if m = 0 then 0 else ‖F (η + m)‖ₑ
  have hpt : ∀ η : ℝ, ‖F η‖ₑ ≤ ENNReal.ofReal Sf + T η := by
    intro η
    have hsplit := (hsumF η).of_norm.tsum_eq_add_tsum_ite 0
    rw [hP η] at hsplit
    simp only [Int.cast_zero, add_zero] at hsplit
    have e : F η = ∑' n : ℤ, 𝓕 F n * fourier n (η : UnitAddCircle) -
        ∑' m : ℤ, (if m = 0 then 0 else F (η + m)) := by rw [hsplit]; ring
    have hQ : ‖∑' m : ℤ, (if m = 0 then 0 else F (η + m))‖ₑ ≤ T η := by
      refine (eNorm_tsum_le_tsum_eNorm).trans (le_of_eq ?_)
      congr 1; funext m; split_ifs <;> simp
    calc ‖F η‖ₑ ≤ ‖∑' n : ℤ, 𝓕 F n * fourier n (η : UnitAddCircle)‖ₑ +
          ‖∑' m : ℤ, (if m = 0 then 0 else F (η + m))‖ₑ := by rw [e]; exact eNorm_sub_le
      _ ≤ ENNReal.ofReal Sf + T η := by
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hS η)
  -- the aliased mass
  have hFm : Measurable fun η => ‖F η‖ₑ := hFc.measurable.enorm
  have hT : ∫⁻ η in cell 0, T η ≤ ∫⁻ η in (cell 0)ᶜ, ‖F η‖ₑ := by
    rw [lintegral_tsum fun m => by
      split_ifs
      · exact aemeasurable_const
      · exact (hFm.comp (measurable_add_const _)).aemeasurable]
    have e : ∀ m : ℤ, ∫⁻ η in cell 0, (if m = 0 then 0 else ‖F (η + m)‖ₑ) =
        ∫⁻ η in (if m = 0 then ∅ else cell m), ‖F η‖ₑ := by
      intro m
      split_ifs
      · simp
      · exact lintegral_cell_shift (fun η => ‖F η‖ₑ) hFm m
    simp_rw [e]
    rw [← lintegral_iUnion (fun m => by split_ifs <;> simp [measurableSet_Ioc, cell])
      (fun m m' hne => by
        simp only [Function.onFun]
        split_ifs
        · exact Set.disjoint_empty _
        · exact Set.empty_disjoint _
        · exact Set.disjoint_empty _
        · exact cell_disjoint hne)]
    refine lintegral_mono_set ?_
    intro η hη
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hη
    split_ifs at hm with h0
    · exact absurd hm (Set.notMem_empty _)
    · intro h; exact Set.disjoint_left.mp (cell_disjoint h0) hm h
  have hTail : (∫⁻ η in (cell 0)ᶜ, ‖F η‖ₑ) < ∞ :=
    lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hFi.hasFiniteIntegral
  -- inversion
  have hx : f x = ∫ η, 𝐞 (η * x) • F η := by
    rw [← hinv, fourierInv_eq]; simp [inner, mul_comm]
  have hint : Integrable fun η => 𝐞 (η * x) • F η := by
    refine Integrable.mono' hFi.norm ?_ (Eventually.of_forall fun η => ?_)
    · exact ((Real.continuous_fourierChar.comp (continuous_id.mul continuous_const)).smul
        hFc).aestronglyMeasurable
    · rw [Circle.norm_smul]
  rw [hx, ← integral_add_compl (s := cell 0) measurableSet_Ioc hint]
  have hA : ‖∫ η in cell 0, 𝐞 (η * x) • F η‖ ≤ Sf + (∫⁻ η in (cell 0)ᶜ, ‖F η‖ₑ).toReal := by
    refine (norm_integral_le_lintegral_norm _).trans ?_
    simp_rw [ofReal_norm]
    have hle : ∫⁻ η in cell 0, ‖𝐞 (η * x) • F η‖ₑ ≤
        ENNReal.ofReal Sf + ∫⁻ η in (cell 0)ᶜ, ‖F η‖ₑ := by
      calc ∫⁻ η in cell 0, ‖𝐞 (η * x) • F η‖ₑ ≤ ∫⁻ η in cell 0, (ENNReal.ofReal Sf + T η) := by
            refine lintegral_mono fun η => ?_
            rw [← ofReal_norm, Circle.norm_smul, ofReal_norm]
            exact hpt η
        _ = ENNReal.ofReal Sf * volume (cell 0) + ∫⁻ η in cell 0, T η := by
            rw [lintegral_add_left measurable_const, setLIntegral_const]
        _ ≤ ENNReal.ofReal Sf + ∫⁻ η in (cell 0)ᶜ, ‖F η‖ₑ := by
            have hv : volume (cell 0) = 1 := by simp [cell, Real.volume_Ioc]; norm_num
            rw [hv, mul_one]
            gcongr
    have hSf0 : 0 ≤ Sf := tsum_nonneg fun n => norm_nonneg _
    calc (∫⁻ η in cell 0, ‖𝐞 (η * x) • F η‖ₑ).toReal
        ≤ (ENNReal.ofReal Sf + ∫⁻ η in (cell 0)ᶜ, ‖F η‖ₑ).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hTail.ne⟩) hle
      _ = Sf + (∫⁻ η in (cell 0)ᶜ, ‖F η‖ₑ).toReal := by
          rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hTail.ne, ENNReal.toReal_ofReal hSf0]
  have hB : ‖∫ η in (cell 0)ᶜ, 𝐞 (η * x) • F η‖ ≤ (∫⁻ η in (cell 0)ᶜ, ‖F η‖ₑ).toReal := by
    refine (norm_integral_le_lintegral_norm _).trans (le_of_eq ?_)
    congr 1
    refine lintegral_congr fun η => ?_
    simp
  calc ‖(∫ η in cell 0, 𝐞 (η * x) • F η) + ∫ η in (cell 0)ᶜ, 𝐞 (η * x) • F η‖
      ≤ ‖∫ η in cell 0, 𝐞 (η * x) • F η‖ + ‖∫ η in (cell 0)ᶜ, 𝐞 (η * x) • F η‖ := norm_add_le _ _
    _ ≤ _ := by linarith

end MathFormal.Subspace.Windowed
