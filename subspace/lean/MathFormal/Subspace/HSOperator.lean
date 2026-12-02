import MathFormal.Subspace.Pearcy

/-!
# Compact operators from Hilbert–Schmidt-type matrices

`hs_operator`: if `|c i j| ≤ A i * B j` with `A, B` square-summable and nonnegative, then there is
a compact operator `K` on `H` with `⟪b i, K (b j)⟫ = c i j` for a Hilbert basis `b`.
-/

open Filter Topology ContinuousLinearMap Finset
open scoped InnerProduct

namespace MathFormal.Subspace.Pearcy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" a ", " b "⟫" => @inner ℂ _ _ a b

/-- Parseval: `∑ |⟪b j, w⟫|² = ‖w‖²`. -/
theorem parseval (b : HilbertBasis ℕ ℂ H) (w : H) :
    HasSum (fun j => ‖⟪b j, w⟫‖ ^ 2) (‖w‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner w w
  have e : ∀ j, ⟪w, b j⟫ * ⟪b j, w⟫ = ((‖⟪b j, w⟫‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    rw [← inner_conj_symm, Complex.conj_mul']
    push_cast; ring
  simp_rw [e] at h
  rw [inner_self_eq_norm_sq_to_K] at h
  have h' : HasSum (fun j => ((‖⟪b j, w⟫‖ ^ 2 : ℝ) : ℂ)) ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]; exact h
  exact Complex.hasSum_ofReal.mp h'

/-- Cauchy–Schwarz for nonnegative square-summable sequences (via AM–GM with a parameter). -/
theorem cs_tsum (f g : ℕ → ℝ) (hf0 : ∀ j, 0 ≤ f j) (hg0 : ∀ j, 0 ≤ g j)
    (hf : Summable fun j => f j ^ 2) (hg : Summable fun j => g j ^ 2) :
    Summable (fun j => f j * g j) ∧
      ∑' j, f j * g j ≤ Real.sqrt (∑' j, f j ^ 2) * Real.sqrt (∑' j, g j ^ 2) := by
  have hsum : Summable (fun j => f j * g j) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hf0 j) (hg0 j)) (fun j => ?_)
      ((hf.add hg).mul_left (1 / 2))
    nlinarith [sq_nonneg (f j - g j)]
  refine ⟨hsum, ?_⟩
  set F := ∑' j, f j ^ 2
  set G := ∑' j, g j ^ 2
  have hF0 : 0 ≤ F := tsum_nonneg fun j => sq_nonneg _
  have hG0 : 0 ≤ G := tsum_nonneg fun j => sq_nonneg _
  -- for every `t > 0`: `∑ f g ≤ (t F + G / t) / 2`
  have key : ∀ t > 0, ∑' j, f j * g j ≤ (t * F + G / t) / 2 := by
    intro t ht
    have hle : ∀ j, f j * g j ≤ (t * f j ^ 2 + g j ^ 2 / t) / 2 := by
      intro j
      have : 0 ≤ (Real.sqrt t * f j - g j / Real.sqrt t) ^ 2 := sq_nonneg _
      have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      have hst0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      have e : (Real.sqrt t * f j - g j / Real.sqrt t) ^ 2 =
          t * f j ^ 2 + g j ^ 2 / t - 2 * (f j * g j) := by
        field_simp
        rw [hst]; ring
      linarith
    calc ∑' j, f j * g j ≤ ∑' j, (t * f j ^ 2 + g j ^ 2 / t) / 2 :=
          hsum.tsum_le_tsum hle (((hf.mul_left t).add (hg.div_const t)).div_const 2)
      _ = (t * F + G / t) / 2 := by
          rw [tsum_div_const, (hf.mul_left t).tsum_add (hg.div_const t), tsum_mul_left,
            tsum_div_const]
  by_cases hF : F = 0
  · -- then every `f j = 0`
    have hz := (hasSum_zero_iff_of_nonneg (fun j => sq_nonneg (f j))).mp
      (by rw [← hF]; exact hf.hasSum)
    have hfg : ∀ j, f j * g j = 0 := fun j => by
      rw [pow_eq_zero_iff two_ne_zero |>.mp (congrFun hz j), zero_mul]
    rw [tsum_congr hfg, tsum_zero]; positivity
  · by_cases hG : G = 0
    · have hz := (hasSum_zero_iff_of_nonneg (fun j => sq_nonneg (g j))).mp
        (by rw [← hG]; exact hg.hasSum)
      have hfg : ∀ j, f j * g j = 0 := fun j => by
        rw [pow_eq_zero_iff two_ne_zero |>.mp (congrFun hz j), mul_zero]
      rw [tsum_congr hfg, tsum_zero]; positivity
    · have hFp : 0 < F := lt_of_le_of_ne hF0 (Ne.symm hF)
      have hGp : 0 < G := lt_of_le_of_ne hG0 (Ne.symm hG)
      have ht : 0 < Real.sqrt G / Real.sqrt F := by positivity
      have := key _ ht
      have hsF := Real.sq_sqrt hF0
      have hsG := Real.sq_sqrt hG0
      have hsF0 : 0 < Real.sqrt F := Real.sqrt_pos.mpr hFp
      have hsG0 : 0 < Real.sqrt G := Real.sqrt_pos.mpr hGp
      calc ∑' j, f j * g j ≤ (Real.sqrt G / Real.sqrt F * F + G / (Real.sqrt G / Real.sqrt F)) / 2 :=
            this
        _ = Real.sqrt F * Real.sqrt G := by
            field_simp
            nlinarith [hsF, hsG]

/-- A rank-one operator `w ↦ φ w • e` is compact. -/
theorem isCompactOperator_rankOne (φ : H →L[ℂ] ℂ) (e : H) :
    IsCompactOperator (fun w => φ w • e) := by
  refine ⟨(fun t : ℂ => t • e) '' Metric.closedBall 0 ‖φ‖,
    (isCompact_closedBall _ _).image (continuous_id.smul continuous_const), ?_⟩
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : H) one_pos) ?_
  intro w hw
  refine ⟨φ w, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖φ w‖ ≤ ‖φ‖ * ‖w‖ := φ.le_opNorm w
    _ ≤ ‖φ‖ * 1 := by
        gcongr; have := Metric.mem_ball.mp hw; rw [dist_zero_right] at this; exact this.le
    _ = ‖φ‖ := mul_one _

section HS

variable (b : HilbertBasis ℕ ℂ H) (c : ℕ → ℕ → ℂ) (A B : ℕ → ℝ)
  (hA0 : ∀ i, 0 ≤ A i) (hB0 : ∀ j, 0 ≤ B j)
  (hA : Summable fun i => A i ^ 2) (hB : Summable fun j => B j ^ 2)
  (hc : ∀ i j, ‖c i j‖ ≤ A i * B j)

include hA0 hB0 hA hB hc

/-- The `i`-th row functional, with its bound. -/
theorem row_summable (i : ℕ) (w : H) : Summable fun j => c i j * ⟪b j, w⟫ := by
  have hw : Summable fun j => ‖⟪b j, w⟫‖ ^ 2 := (parseval b w).summable
  obtain ⟨hs, -⟩ := cs_tsum B (fun j => ‖⟪b j, w⟫‖) hB0 (fun _ => norm_nonneg _) hB hw
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) (hs.mul_left (A i))
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc i j) (norm_nonneg _)

theorem row_bound (i : ℕ) (w : H) :
    ‖∑' j, c i j * ⟪b j, w⟫‖ ≤ A i * Real.sqrt (∑' j, B j ^ 2) * ‖w‖ := by
  have hw : Summable fun j => ‖⟪b j, w⟫‖ ^ 2 := (parseval b w).summable
  obtain ⟨hs, hle⟩ := cs_tsum B (fun j => ‖⟪b j, w⟫‖) hB0 (fun _ => norm_nonneg _) hB hw
  have hpar : ∑' j, ‖⟪b j, w⟫‖ ^ 2 = ‖w‖ ^ 2 := (parseval b w).tsum_eq
  rw [hpar, Real.sqrt_sq (norm_nonneg _)] at hle
  calc ‖∑' j, c i j * ⟪b j, w⟫‖ ≤ ∑' j, ‖c i j * ⟪b j, w⟫‖ :=
        norm_tsum_le_tsum_norm (row_summable b c A B hA0 hB0 hA hB hc i w).norm
    _ ≤ ∑' j, A i * (B j * ‖⟪b j, w⟫‖) := by
        refine (row_summable b c A B hA0 hB0 hA hB hc i w).norm.tsum_le_tsum (fun j => ?_)
          (hs.mul_left (A i))
        rw [norm_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hc i j) (norm_nonneg _)
    _ = A i * ∑' j, B j * ‖⟪b j, w⟫‖ := tsum_mul_left
    _ ≤ A i * (Real.sqrt (∑' j, B j ^ 2) * ‖w‖) := mul_le_mul_of_nonneg_left hle (hA0 i)
    _ = A i * Real.sqrt (∑' j, B j ^ 2) * ‖w‖ := by ring

/-- The row functional as a continuous linear functional. -/
noncomputable def rowCLM (i : ℕ) : H →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun w => ∑' j, c i j * ⟪b j, w⟫
      map_add' := fun w w' => by
        simp only [inner_add_right, mul_add]
        exact (row_summable b c A B hA0 hB0 hA hB hc i w).tsum_add
          (row_summable b c A B hA0 hB0 hA hB hc i w')
      map_smul' := fun a w => by
        simp only [inner_smul_right, RingHom.id_apply, smul_eq_mul]
        rw [← tsum_mul_left]; congr 1; funext j; ring }
    (A i * Real.sqrt (∑' j, B j ^ 2)) (row_bound b c A B hA0 hB0 hA hB hc i)

theorem rowCLM_apply (i : ℕ) (w : H) :
    rowCLM b c A B hA0 hB0 hA hB hc i w = ∑' j, c i j * ⟪b j, w⟫ := rfl

/-- The squared row values are summable, with the Hilbert–Schmidt bound. -/
theorem rows_sq_summable (w : H) :
    Summable fun i => ‖rowCLM b c A B hA0 hB0 hA hB hc i w‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
    (hA.mul_right ((Real.sqrt (∑' j, B j ^ 2) * ‖w‖) ^ 2))
  rw [rowCLM_apply]
  have h := row_bound b c A B hA0 hB0 hA hB hc i w
  have h0 : 0 ≤ ‖∑' j, c i j * ⟪b j, w⟫‖ := norm_nonneg _
  calc ‖∑' j, c i j * ⟪b j, w⟫‖ ^ 2 ≤ (A i * Real.sqrt (∑' j, B j ^ 2) * ‖w‖) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
    _ = A i ^ 2 * (Real.sqrt (∑' j, B j ^ 2) * ‖w‖) ^ 2 := by ring

end HS

/-- Norm of an orthonormal series. -/
theorem norm_sq_tsum_orthonormal (b : HilbertBasis ℕ ℂ H) (f : ℕ → ℂ)
    (hf : Summable fun i => ‖f i‖ ^ 2) :
    Summable (fun i => f i • b i) ∧ ‖∑' i, f i • b i‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  have hV := b.orthonormal.orthogonalFamily
  have hsum : Summable (fun i => f i • b i) := by
    have := (hV.summable_iff_norm_sq_summable f).mpr hf
    simpa using this
  refine ⟨hsum, ?_⟩
  -- limit of the finite identities
  have hfin : ∀ s : Finset ℕ, ‖∑ i ∈ s, f i • b i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
    intro s
    have := hV.norm_sum f s
    simpa using this
  have h1 : Tendsto (fun s : Finset ℕ => ‖∑ i ∈ s, f i • b i‖ ^ 2) atTop
      (𝓝 (‖∑' i, f i • b i‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto _).comp hsum.hasSum
  have h2 : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, ‖f i‖ ^ 2) atTop (𝓝 (∑' i, ‖f i‖ ^ 2)) :=
    hf.hasSum
  exact tendsto_nhds_unique (h1.congr (fun s => hfin s)) h2

/-- **Hilbert–Schmidt-type construction.** -/
theorem hs_operator (b : HilbertBasis ℕ ℂ H) (c : ℕ → ℕ → ℂ) (A B : ℕ → ℝ)
    (hA0 : ∀ i, 0 ≤ A i) (hB0 : ∀ j, 0 ≤ B j)
    (hA : Summable fun i => A i ^ 2) (hB : Summable fun j => B j ^ 2)
    (hc : ∀ i j, ‖c i j‖ ≤ A i * B j) :
    ∃ K : H →L[ℂ] H, IsCompactOperator K ∧ ∀ i j, ⟪b i, K (b j)⟫ = c i j := by
  set φ := rowCLM b c A B hA0 hB0 hA hB hc
  set β := Real.sqrt (∑' j, B j ^ 2)
  set α := Real.sqrt (∑' i, A i ^ 2)
  have hrow := rows_sq_summable b c A B hA0 hB0 hA hB hc
  -- the operator
  let Kl : H →ₗ[ℂ] H :=
    { toFun := fun w => ∑' i, φ i w • b i
      map_add' := fun w w' => by
        simp only [map_add, add_smul]
        exact ((norm_sq_tsum_orthonormal b _ (hrow w)).1).tsum_add
          ((norm_sq_tsum_orthonormal b _ (hrow w')).1)
      map_smul' := fun a w => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_smul]
        exact ((norm_sq_tsum_orthonormal b _ (hrow w)).1).tsum_const_smul a }
  have hKbound : ∀ w, ‖Kl w‖ ≤ α * β * ‖w‖ := by
    intro w
    have h := (norm_sq_tsum_orthonormal b _ (hrow w)).2
    have hle : ∑' i, ‖φ i w‖ ^ 2 ≤ ∑' i, A i ^ 2 * (β * ‖w‖) ^ 2 := by
      refine (hrow w).tsum_le_tsum (fun i => ?_) (hA.mul_right _)
      have := row_bound b c A B hA0 hB0 hA hB hc i w
      calc ‖φ i w‖ ^ 2 ≤ (A i * β * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
        _ = A i ^ 2 * (β * ‖w‖) ^ 2 := by ring
    rw [tsum_mul_right] at hle
    have hsq : ‖Kl w‖ ^ 2 ≤ (α * β * ‖w‖) ^ 2 := by
      show ‖∑' i, φ i w • b i‖ ^ 2 ≤ _
      rw [h]
      calc ∑' i, ‖φ i w‖ ^ 2 ≤ (∑' i, A i ^ 2) * (β * ‖w‖) ^ 2 := hle
        _ = (α * β * ‖w‖) ^ 2 := by
            have hα2 : α ^ 2 = ∑' i, A i ^ 2 := Real.sq_sqrt (tsum_nonneg fun i => sq_nonneg _)
            rw [mul_pow, mul_pow, mul_pow, hα2]; ring
    have hpos : 0 ≤ α * β * ‖w‖ := by positivity
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hpos two_ne_zero).mp hsq
  let K : H →L[ℂ] H := Kl.mkContinuous (α * β) hKbound
  have hKapply : ∀ w, K w = ∑' i, φ i w • b i := fun w => rfl
  refine ⟨K, ?_, ?_⟩
  · -- compactness via row truncations
    let KN : ℕ → H →L[ℂ] H := fun N =>
      ∑ i ∈ range N, (φ i).smulRight (b i)
    have hfunc : ∀ N, IsCompactOperator (fun w => ∑ i ∈ range N, φ i w • b i) := by
      intro N
      induction N with
      | zero =>
        simp only [range_zero, sum_empty]
        exact isCompactOperator_zero
      | succ N ih =>
        have e : (fun w => ∑ i ∈ range (N + 1), φ i w • b i) =
            (fun w => ∑ i ∈ range N, φ i w • b i) + (fun w => φ N w • b N) := by
          funext w; simp [sum_range_succ]
        rw [e]
        exact ih.add (isCompactOperator_rankOne (φ N) (b N))
    have hKNc : ∀ N, IsCompactOperator (KN N) := by
      intro N
      have : ⇑(KN N) = fun w => ∑ i ∈ range N, φ i w • b i := by
        funext w; simp [KN]
      rw [this]; exact hfunc N
    have htend : Tendsto KN atTop (𝓝 K) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      -- `‖K_N - K‖ ≤ √(∑_{i ≥ N} A_i²) β`
      have htail : Tendsto (fun N => Real.sqrt (∑' i, A (i + N) ^ 2) * β) atTop (𝓝 0) := by
        have := (tendsto_sum_nat_add fun i => A i ^ 2).sqrt.mul_const β
        simpa using this
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) htail
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
      -- `(K_N - K) w = - ∑_{i ≥ N} φ_i w b_i`
      have hs := (norm_sq_tsum_orthonormal b _ (hrow w)).1
      have hsplit : K w - KN N w = ∑' i, φ (i + N) w • b (i + N) := by
        rw [hKapply, ← hs.sum_add_tsum_nat_add N]
        simp only [KN, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
        abel
      have hrowN : Summable fun i => ‖φ (i + N) w‖ ^ 2 :=
        (summable_nat_add_iff N).mpr (hrow w)
      have hnorm : ‖∑' i, φ (i + N) w • b (i + N)‖ ^ 2 = ∑' i, ‖φ (i + N) w‖ ^ 2 := by
        -- the shifted family is still orthonormal
        have hV := (b.orthonormal.comp (fun i => i + N) (add_left_injective N)).orthogonalFamily
        have hsN : Summable (fun i => φ (i + N) w • b (i + N)) := by
          have := (hV.summable_iff_norm_sq_summable (fun i => φ (i + N) w)).mpr hrowN
          first | exact this | simpa using this
        have hfin : ∀ s : Finset ℕ,
            ‖∑ i ∈ s, φ (i + N) w • b (i + N)‖ ^ 2 = ∑ i ∈ s, ‖φ (i + N) w‖ ^ 2 := by
          intro s; have := hV.norm_sum (fun i => φ (i + N) w) s
          first | exact this | simpa using this
        have h1 := ((continuous_norm.pow 2).tendsto _).comp hsN.hasSum
        have h1' := h1.congr (fun s => hfin s)
        exact tendsto_nhds_unique h1' hrowN.hasSum
      have hle : ∑' i, ‖φ (i + N) w‖ ^ 2 ≤ (∑' i, A (i + N) ^ 2) * (β * ‖w‖) ^ 2 := by
        rw [← tsum_mul_right]
        refine hrowN.tsum_le_tsum (fun i => ?_) (((summable_nat_add_iff N).mpr hA).mul_right _)
        have := row_bound b c A B hA0 hB0 hA hB hc (i + N) w
        calc ‖φ (i + N) w‖ ^ 2 ≤ (A (i + N) * β * ‖w‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) this 2
          _ = A (i + N) ^ 2 * (β * ‖w‖) ^ 2 := by ring
      have hsq : ‖(KN N - K) w‖ ^ 2 ≤ (Real.sqrt (∑' i, A (i + N) ^ 2) * β * ‖w‖) ^ 2 := by
        rw [ContinuousLinearMap.sub_apply, norm_sub_rev, hsplit, hnorm]
        calc ∑' i, ‖φ (i + N) w‖ ^ 2 ≤ (∑' i, A (i + N) ^ 2) * (β * ‖w‖) ^ 2 := hle
          _ = (Real.sqrt (∑' i, A (i + N) ^ 2) * β * ‖w‖) ^ 2 := by
              have e : Real.sqrt (∑' i, A (i + N) ^ 2) ^ 2 = ∑' i, A (i + N) ^ 2 :=
                Real.sq_sqrt (tsum_nonneg fun i => sq_nonneg _)
              rw [mul_pow, mul_pow, mul_pow, e]; ring
      have hpos : 0 ≤ Real.sqrt (∑' i, A (i + N) ^ 2) * β * ‖w‖ := by positivity
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hpos two_ne_zero).mp hsq
    exact isCompactOperator_of_tendsto htend (Eventually.of_forall hKNc)
  · -- entries
    intro i j
    have hs := (norm_sq_tsum_orthonormal b _ (hrow (b j))).1
    have hmap := (innerSL ℂ (b i)).map_tsum hs
    simp only [innerSL_apply_apply] at hmap
    rw [hKapply, hmap]
    simp only [inner_smul_right, b_inner]
    rw [tsum_eq_single i (fun k hk => by simp [Ne.symm hk])]
    simp only [if_true, mul_one]
    rw [rowCLM_apply]
    rw [tsum_eq_single j (fun k hk => by rw [b_inner]; simp [hk])]
    rw [b_inner]; simp

end MathFormal.Subspace.Pearcy
