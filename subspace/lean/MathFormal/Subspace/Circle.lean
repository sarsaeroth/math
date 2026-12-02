import MathFormal.Subspace.Pearcy

/-!
# Circle spectra are in the cyclic regime (Corollary 4.4)

* `atomic_moments_eq_zero`: if `a ∈ ℓ¹(ℕ)`, the points `ζ j` lie on the unit circle and are
  distinct, and `∑ a_j ζ_j^m = 0` for every `m ≥ 0`, then `a = 0`. (A discrete measure on the circle
  that annihilates the polynomials is zero; proved by a radial limit of its Cauchy transform, without
  the Szegő or F. and M. Riesz theorems.)
* `isCyclicVec_of_circle`: for `T = D + u ⊗ v` with `|λ_i| = 1`, `u` is cyclic for `T`.
* `no_witness_on_circle` (Corollary 4.4): with spectrum on the circle there is no compact witness
  with `rank [D, K] ≤ 1`.
-/

open Filter Topology ContinuousLinearMap
open scoped InnerProduct

namespace MathFormal.Subspace.Pearcy

/-- The Cauchy transform of an atomic measure with vanishing moments vanishes outside the disc. -/
theorem cauchy_eq_zero_outside (a : ℕ → ℂ) (ha : Summable fun j => ‖a j‖) (ζ : ℕ → ℂ)
    (hζ : ∀ j, ‖ζ j‖ = 1) (hmom : ∀ m : ℕ, ∑' j, a j * ζ j ^ m = 0) (w : ℂ) (hw : 1 < ‖w‖) :
    ∑' j, a j / (w - ζ j) = 0 := by
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; linarith
  have hq : ∀ j, ‖ζ j / w‖ < 1 := by
    intro j; rw [norm_div, hζ j, div_lt_one (by linarith)]; exact hw
  have hne : ∀ j, w - ζ j ≠ 0 := by
    intro j h
    have : ‖ζ j / w‖ = 1 := by rw [← sub_eq_zero.mp h, div_self hw0, norm_one]
    linarith [hq j]
  -- each term is a geometric series
  have hterm : ∀ j, HasSum (fun m : ℕ => a j * ζ j ^ m / w ^ (m + 1)) (a j / (w - ζ j)) := by
    intro j
    have hg := (hasSum_geometric_of_norm_lt_one (hq j)).mul_left (a j / w)
    have e1 : (fun m : ℕ => a j / w * (ζ j / w) ^ m) =
        fun m : ℕ => a j * ζ j ^ m / w ^ (m + 1) := by
      funext m; rw [div_pow, pow_succ]; field_simp
    have e2 : a j / w * (1 - ζ j / w)⁻¹ = a j / (w - ζ j) := by
      have : (1 : ℂ) - ζ j / w = (w - ζ j) / w := by field_simp
      rw [this, inv_div]; field_simp
    rw [e1, e2] at hg
    exact hg
  -- absolute summability of the double series
  set r : ℝ := ‖w‖⁻¹ with hr
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hw
  have hr0 : 0 ≤ r := inv_nonneg.mpr (norm_nonneg _)
  have hnorm : ∀ j m, ‖a j * ζ j ^ m / w ^ (m + 1)‖ = ‖a j‖ * r ^ (m + 1) := by
    intro j m
    rw [norm_div, norm_mul, norm_pow, hζ j, one_pow, mul_one, norm_pow, hr, inv_pow,
      div_eq_mul_inv]
  have hgeo : Summable (fun m : ℕ => r ^ (m + 1)) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left r |>.congr (fun m => by ring)
  have hprod : Summable (fun p : ℕ × ℕ => ‖a p.1‖ * r ^ (p.2 + 1)) :=
    Summable.mul_of_nonneg (f := fun j => ‖a j‖) (g := fun m => r ^ (m + 1)) ha hgeo
      (fun _ => norm_nonneg _) (fun _ => by positivity)
  have hsum2 : Summable (fun p : ℕ × ℕ => a p.1 * ζ p.1 ^ p.2 / w ^ (p.2 + 1)) :=
    Summable.of_norm (hprod.congr fun p => (hnorm p.1 p.2).symm)
  have hcol : ∀ m : ℕ, Summable (fun j => a j * ζ j ^ m / w ^ (m + 1)) := by
    intro m
    refine Summable.of_norm ?_
    refine (ha.mul_right (r ^ (m + 1))).congr fun j => ?_
    rw [hnorm]
  have hcomm : ∑' (m : ℕ) (j : ℕ), a j * ζ j ^ m / w ^ (m + 1) =
      ∑' (j : ℕ) (m : ℕ), a j * ζ j ^ m / w ^ (m + 1) :=
    hsum2.tsum_comm' (fun j => (hterm j).summable) hcol
  calc ∑' j, a j / (w - ζ j) = ∑' j, ∑' m, a j * ζ j ^ m / w ^ (m + 1) :=
        tsum_congr fun j => (hterm j).tsum_eq.symm
    _ = ∑' m, ∑' j, a j * ζ j ^ m / w ^ (m + 1) := hcomm.symm
    _ = ∑' m, (∑' j, a j * ζ j ^ m) / w ^ (m + 1) := by
        congr 1; funext m; rw [tsum_div_const]
    _ = 0 := by simp [hmom]

/-- The radial factor is bounded by one. -/
lemma radial_bound (ζk ζj : ℂ) (hk : ‖ζk‖ = 1) (hj : ‖ζj‖ = 1) (r : ℝ) (hr : 1 < r) :
    ‖((r : ℂ) * ζk - ζk) / ((r : ℂ) * ζk - ζj)‖ ≤ 1 := by
  rw [norm_div]
  by_cases hden : (r : ℂ) * ζk - ζj = 0
  · simp [hden]
  · rw [div_le_one (norm_pos_iff.mpr hden)]
    have h1 : ‖(r : ℂ) * ζk - ζk‖ = r - 1 := by
      have : (r : ℂ) * ζk - ζk = ((r - 1 : ℝ) : ℂ) * ζk := by push_cast; ring
      rw [this, norm_mul, hk, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    have h2 : r - 1 ≤ ‖(r : ℂ) * ζk - ζj‖ := by
      have := norm_sub_norm_le ((r : ℂ) * ζk) ζj
      rw [norm_mul, hk, hj, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)] at this
      exact this
    linarith

set_option maxHeartbeats 800000 in
/-- **Atomic measures on the circle annihilating polynomials vanish.** -/
theorem atomic_moments_eq_zero (a : ℕ → ℂ) (ha : Summable fun j => ‖a j‖) (ζ : ℕ → ℂ)
    (hζ : ∀ j, ‖ζ j‖ = 1) (hinj : Function.Injective ζ)
    (hmom : ∀ m : ℕ, ∑' j, a j * ζ j ^ m = 0) : ∀ k, a k = 0 := by
  intro k
  let F : ℝ → ℕ → ℂ := fun r j => a j * (((r : ℂ) * ζ k - ζ k) / ((r : ℂ) * ζ k - ζ j))
  let G : ℕ → ℂ := fun j => if j = k then a j else 0
  have hpt : ∀ j, Tendsto (fun r => F r j) (𝓝[>] 1) (𝓝 (G j)) := by
    intro j
    by_cases hjk : j = k
    · subst hjk
      have hG : G j = a j := if_pos rfl
      rw [hG]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : (1 : ℝ) < r := hr
      have hne : (r : ℂ) * ζ j - ζ j ≠ 0 := by
        have : (r : ℂ) * ζ j - ζ j = ((r - 1 : ℝ) : ℂ) * ζ j := by push_cast; ring
        rw [this]
        refine mul_ne_zero ?_ ?_
        · exact_mod_cast (sub_pos.mpr hr').ne'
        · intro h; have := hζ j; rw [h, norm_zero] at this; norm_num at this
      show a j = a j * (((r : ℂ) * ζ j - ζ j) / ((r : ℂ) * ζ j - ζ j))
      rw [div_self hne, mul_one]
    · have hG : G j = 0 := if_neg hjk
      rw [hG]
      have hden : ζ k - ζ j ≠ 0 := sub_ne_zero.mpr (fun h => hjk (hinj h).symm)
      have hcont : ContinuousAt (fun r : ℝ => F r j) 1 := by
        show ContinuousAt (fun r : ℝ => a j * (((r : ℂ) * ζ k - ζ k) / ((r : ℂ) * ζ k - ζ j))) 1
        refine continuousAt_const.mul (ContinuousAt.div ?_ ?_ ?_)
        · exact ((Complex.continuous_ofReal.mul continuous_const).sub continuous_const).continuousAt
        · exact ((Complex.continuous_ofReal.mul continuous_const).sub continuous_const).continuousAt
        · simpa using hden
      have h1 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
      have hF1 : F 1 j = 0 := by
        show a j * ((((1 : ℝ) : ℂ) * ζ k - ζ k) / (((1 : ℝ) : ℂ) * ζ k - ζ j)) = 0
        simp
      rw [hF1] at h1
      exact h1
  have hbound : ∀ᶠ r in 𝓝[>] (1 : ℝ), ∀ j, ‖F r j‖ ≤ ‖a j‖ := by
    filter_upwards [self_mem_nhdsWithin] with r hr j
    show ‖a j * (((r : ℂ) * ζ k - ζ k) / ((r : ℂ) * ζ k - ζ j))‖ ≤ ‖a j‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (radial_bound _ _ (hζ k) (hζ j) r hr)
  have hlim : Tendsto (fun r => ∑' j, F r j) (𝓝[>] 1) (𝓝 (∑' j, G j)) :=
    tendsto_tsum_of_dominated_convergence ha hpt hbound
  -- the sums vanish for `r > 1`
  have hzero : ∀ᶠ r in 𝓝[>] (1 : ℝ), ∑' j, F r j = 0 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : (1 : ℝ) < r := hr
    have hw : 1 < ‖(r : ℂ) * ζ k‖ := by
      rw [norm_mul, hζ k, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact hr'
    have hc := cauchy_eq_zero_outside a ha ζ hζ hmom _ hw
    have : ∀ j, F r j = ((r : ℂ) * ζ k - ζ k) * (a j / ((r : ℂ) * ζ k - ζ j)) := by
      intro j; show a j * (((r : ℂ) * ζ k - ζ k) / ((r : ℂ) * ζ k - ζ j)) = _; ring
    rw [tsum_congr this, tsum_mul_left, hc, mul_zero]
  have hlim0 : Tendsto (fun r => ∑' j, F r j) (𝓝[>] 1) (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero.mono fun r h => h.symm)
  have := tendsto_nhds_unique hlim hlim0
  rw [show ∑' j, G j = a k from by
    simp only [G]; rw [tsum_ite_eq]] at this
  exact this

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" a ", " b "⟫" => @inner ℂ _ _ a b

/-- With spectrum on the circle, any vector with nonzero coordinates is cyclic for `D`. -/
theorem isCyclicVec_diag_of_circle (b : HilbertBasis ℕ ℂ H) (lam : ℕ → ℂ)
    (hlam : Function.Injective lam) (hcirc : ∀ i, ‖lam i‖ = 1)
    (D : H →L[ℂ] H) (hD : ∀ i, D (b i) = lam i • b i) (u : H) (hu : ∀ i, ⟪b i, u⟫ ≠ 0)
    (z : H) (hz : ∀ m : ℕ, ⟪z, (D ^ m) u⟫ = 0) : z = 0 := by
  -- coordinates of `D^m u`
  have hDm : ∀ (m : ℕ) (i : ℕ), ⟪b i, (D ^ m) u⟫ = lam i ^ m * ⟪b i, u⟫ := by
    intro m
    induction m with
    | zero => intro i; simp
    | succ m ih =>
      intro i
      rw [pow_succ', ContinuousLinearMap.mul_apply, inner_D b lam D hD, ih, pow_succ']; ring
  set a : ℕ → ℂ := fun j => ⟪z, b j⟫ * ⟪b j, u⟫
  have ha : Summable fun j => ‖a j‖ := by
    have h1 := b.orthonormal.inner_products_summable z
    have h2 := b.orthonormal.inner_products_summable u
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      ((h1.add h2).mul_left (1 / 2))
    simp only [a, norm_mul]
    rw [norm_inner_symm z (b j)]
    nlinarith [sq_nonneg (‖⟪b j, z⟫‖ - ‖⟪b j, u⟫‖), norm_nonneg ⟪b j, z⟫, norm_nonneg ⟪b j, u⟫]
  have hmom : ∀ m : ℕ, ∑' j, a j * lam j ^ m = 0 := by
    intro m
    rw [← hz m, ← (hasSum_coord b z ((D ^ m) u)).tsum_eq]
    congr 1; funext j; rw [hDm]; simp only [a]; ring
  have h0 := atomic_moments_eq_zero a ha lam hcirc hlam hmom
  apply b_ext b; intro j
  have := h0 j
  simp only [a] at this
  have hz' : ⟪z, b j⟫ = 0 := (mul_eq_zero.mp this).resolve_right (hu j)
  rw [inner_zero_right, ← inner_conj_symm, hz', map_zero]

/-- **Corollary 4.4.** If the spectrum of `D` lies on the unit circle, no compact `K ≠ 0` has both
`rank [D, K] ≤ 1` and `rank [T, K] ≤ 1` (when `T` and `T*` have no eigenvalues). -/
theorem no_witness_on_circle (b : HilbertBasis ℕ ℂ H) (lam : ℕ → ℂ)
    (hlam : Function.Injective lam) (hcirc : ∀ i, ‖lam i‖ = 1)
    (D : H →L[ℂ] H) (hD : ∀ i, D (b i) = lam i • b i)
    (u v : H) (hu : ∀ i, ⟪b i, u⟫ ≠ 0) (hv : ∀ i, ⟪v, b i⟫ ≠ 0)
    (T : H →L[ℂ] H) (hT : ∀ z, T z = D z + ⟪v, z⟫ • u) (hTn : NoEigen T) (hTsn : NoEigen (T†))
    (K : H →L[ℂ] H) (hK : IsCompactOperator K) (hK0 : K ≠ 0) (x y : H)
    (hDK : ∀ w, D (K w) - K (D w) = ⟪y, w⟫ • x) (f g : H)
    (hcomm : ∀ w, T (K w) - K (T w) = ⟪g, w⟫ • f) : False := by
  have hobs := pearcy_moment_obstruction b lam hlam D hD u v hu hv T hT hTn hTsn K hK hK0 x y
    hDK f g hcomm
  -- `u` is cyclic for `T`
  have hcu : IsCyclicVec T u := by
    intro z hz
    apply isCyclicVec_diag_of_circle b lam hlam hcirc D hD u hu z
    intro m
    -- `T^m u` and `D^m u` span the same subspace; use the reverse inclusion
    -- direct argument: `D z = T z - ⟪v,z⟫ u`, so `D^m u ∈ span {T^k u}`
    set S := Submodule.span ℂ (Set.range fun k : ℕ => (T ^ k) u)
    have hTS : ∀ w ∈ S, T w ∈ S := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨k, rfl⟩ := hw
        exact Submodule.subset_span ⟨k + 1, by
          show (T ^ (k + 1)) u = T ((T ^ k) u)
          rw [pow_succ', ContinuousLinearMap.mul_apply]⟩
      | zero => simp
      | add a c _ _ ha hc => rw [map_add]; exact S.add_mem ha hc
      | smul r a _ ha => rw [map_smul]; exact S.smul_mem r ha
    have huS : u ∈ S := Submodule.subset_span ⟨0, by simp⟩
    have hDS : ∀ w ∈ S, D w ∈ S := by
      intro w hw
      have : D w = T w - ⟪v, w⟫ • u := by rw [hT]; abel
      rw [this]; exact S.sub_mem (hTS w hw) (S.smul_mem _ huS)
    have hDmS : (D ^ m) u ∈ S := by
      induction m with
      | zero => simpa using huS
      | succ m ih => rw [pow_succ', ContinuousLinearMap.mul_apply]; exact hDS _ ih
    have hzS : ∀ w ∈ S, ⟪z, w⟫ = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw => obtain ⟨k, rfl⟩ := hw; exact hz k
      | zero => simp
      | add a c _ _ ha hc => rw [inner_add_right, ha, hc, add_zero]
      | smul r a _ ha => rw [inner_smul_right, ha, mul_zero]
    exact hzS _ hDmS
  -- `v` is cyclic for `T*`
  have hcv : IsCyclicVec (T†) v := by
    intro z hz
    have hTs : ∀ w, (T†) w = (D†) w + ⟪u, w⟫ • v := by
      intro w
      apply ext_inner_left ℂ; intro w'
      rw [adjoint_inner_right, hT, inner_add_right, adjoint_inner_right, inner_add_left,
        inner_smul_left, inner_smul_right, inner_conj_symm]
      ring
    have hD' : ∀ i, (D†) (b i) = (starRingEnd ℂ) (lam i) • b i := adjoint_D_basis b lam D hD
    have hlam' : Function.Injective fun i => (starRingEnd ℂ) (lam i) :=
      fun i j h => hlam ((starRingEnd ℂ).injective h)
    have hcirc' : ∀ i, ‖(starRingEnd ℂ) (lam i)‖ = 1 := fun i => by simpa using hcirc i
    have hv' : ∀ i, ⟪b i, v⟫ ≠ 0 := fun i h => hv i (by rw [← inner_conj_symm, h, map_zero])
    apply isCyclicVec_diag_of_circle b _ hlam' hcirc' (D†) hD' v hv' z
    intro m
    set S := Submodule.span ℂ (Set.range fun k : ℕ => ((T†) ^ k) v)
    have hTS : ∀ w ∈ S, (T†) w ∈ S := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨k, rfl⟩ := hw
        exact Submodule.subset_span ⟨k + 1, by
          show ((T†) ^ (k + 1)) v = (T†) (((T†) ^ k) v)
          rw [pow_succ', ContinuousLinearMap.mul_apply]⟩
      | zero => simp
      | add a c _ _ ha hc => rw [map_add]; exact S.add_mem ha hc
      | smul r a _ ha => rw [map_smul]; exact S.smul_mem r ha
    have hvS : v ∈ S := Submodule.subset_span ⟨0, by simp⟩
    have hDS : ∀ w ∈ S, (D†) w ∈ S := by
      intro w hw
      have : (D†) w = (T†) w - ⟪u, w⟫ • v := by rw [hTs]; abel
      rw [this]; exact S.sub_mem (hTS w hw) (S.smul_mem _ hvS)
    have hDmS : ((D†) ^ m) v ∈ S := by
      induction m with
      | zero => simpa using hvS
      | succ m ih => rw [pow_succ', ContinuousLinearMap.mul_apply]; exact hDS _ ih
    have hzS : ∀ w ∈ S, ⟪z, w⟫ = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw => obtain ⟨k, rfl⟩ := hw; exact hz k
      | zero => simp
      | add a c _ _ ha hc => rw [inner_add_right, ha, hc, add_zero]
      | smul r a _ ha => rw [inner_smul_right, ha, mul_zero]
    exact hzS _ hDmS
  rcases hobs with h | h
  · exact h hcu
  · exact h hcv

end MathFormal.Subspace.Pearcy
