import MathFormal.Subspace.TwoHole

/-!
# Theorem 6.3: dual statements and `rank [D, K] = 3` (disc version)
-/

open Filter Topology ContinuousLinearMap Metric Function
open scoped InnerProduct

set_option synthInstance.maxHeartbeats 400000

namespace MathFormal.Subspace.Pearcy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" a ", " b "⟫" => @inner ℂ _ _ a b

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- A uniform bound for a local resolvent near `∞`. -/
theorem local_resolvent_bound (S : X →L[ℂ] X) (c : ℂ) (ρ : ℝ) (x₀ : X) (xh : ℂ → X)
    (hxr : ∀ z, ρ < ‖z - c‖ → S (xh z) - z • xh z = x₀) :
    ∀ z : ℂ, ‖c‖ + |ρ| + ‖S‖ < ‖z‖ → ‖xh z‖ ≤ ‖x₀‖ / (‖z‖ - (‖c‖ + |ρ| + ‖S‖)) := by
  intro z hz
  have hzU : ρ < ‖z - c‖ := by
    have := norm_sub_norm_le z c
    linarith [le_abs_self ρ, norm_nonneg S]
  have hzT : ‖S‖ < ‖z‖ := by linarith [norm_nonneg c, abs_nonneg ρ]
  calc ‖xh z‖ ≤ ‖x₀‖ / (‖z‖ - ‖S‖) := norm_local_resolvent_le S x₀ (xh z) z (hxr z hzU) hzT
    _ ≤ ‖x₀‖ / (‖z‖ - (‖c‖ + |ρ| + ‖S‖)) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by linarith)
          (by linarith [norm_nonneg c, abs_nonneg ρ])

/-- Evaluation of the dual calculus at a vector. -/
theorem fcalc_dual_apply (c : ℂ) (R : ℝ) (γ : ℂ → H →L[ℂ] ℂ) (φ : ℂ → ℂ)
    (hφ : ContinuousOn φ (sphere c |R|)) (hγ : ContinuousOn γ (sphere c |R|)) (h : H) :
    fcalc c R γ φ h = -(2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(c, R), φ z * γ z h := by
  have i0 : CircleIntegrable (fun z => φ z • γ z) c R := (hφ.smul hγ).circleIntegrable'
  have e := clm_circleIntegral (ContinuousLinearMap.apply ℂ ℂ h) _ c R i0
  simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul] at e
  unfold fcalc
  rw [smul_apply, e, smul_eq_mul]

/-- Precomposition with `T` has no eigenvalues when `T*` has none. -/
theorem precomp_injective (T : H →L[ℂ] H) (hinjA : ∀ (a : ℂ) (y : H), (T†) y = a • y → y = 0) :
    ∀ (a : ℂ) (Λ : H →L[ℂ] ℂ), precomp T Λ = a • Λ → Λ = 0 := by
  intro a Λ hΛ
  set y := (InnerProductSpace.toDual ℂ H).symm Λ
  have hy : ∀ x, Λ x = ⟪y, x⟫ := fun x => InnerProductSpace.toDual_symm_apply.symm
  have h1 : (T†) y = (starRingEnd ℂ a) • y := by
    apply ext_inner_right ℂ
    intro x
    rw [adjoint_inner_left, inner_smul_left, ← hy, ← hy, ← precomp_apply, hΛ, smul_apply,
      smul_eq_mul, Complex.conj_conj]
  have hy0 := hinjA _ y h1
  ext x
  rw [hy, hy0, inner_zero_left, zero_apply]

theorem innerSL_ne_zero (g : H) (hg0 : g ≠ 0) : innerSL ℂ g ≠ 0 := by
  intro h
  apply hg0
  have := congrArg (fun Λ : H →L[ℂ] ℂ => Λ g) h
  simp only [innerSL_apply_apply, zero_apply] at this
  exact inner_self_eq_zero.mp this

section Main

variable (T : H →L[ℂ] H) (c₁ c₂ : ℂ) (ρ₁ ρ₂ R : ℝ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hR : ρ₁ < R)
  (hsep : R + ρ₂ < ‖c₁ - c₂‖)
  (f g : H) (fh : ℂ → H) (hfd : DifferentiableOn ℂ fh {z | ρ₁ < ‖z - c₁‖})
  (hfr : ∀ z, ρ₁ < ‖z - c₁‖ → T (fh z) - z • fh z = f)
  (γ : ℂ → H →L[ℂ] ℂ) (hγd : DifferentiableOn ℂ γ {z | ρ₂ < ‖z - c₂‖})
  (hγr : ∀ z, ρ₂ < ‖z - c₂‖ → ∀ h, γ z (T h) - z * γ z h = ⟪g, h⟫)

include hR hsep hfd hfr hγd hγr in
theorem gamma_fh_zero : ∀ z w : ℂ, ρ₂ < ‖z - c₂‖ → ρ₁ < ‖w - c₁‖ → z ≠ w → γ z (fh w) = 0 := by
  obtain ⟨hg1, hg2⟩ := glue_zero T c₁ c₂ ρ₁ ρ₂ (by linarith) f g fh hfd hfr γ hγd hγr
  intro z w hz hw hzw
  have e1 := hγr z hz (fh w)
  rw [show T (fh w) = f + w • fh w by rw [← hfr w hw]; abel, map_add, map_smul, hg2 z hz,
    hg1 w hw, smul_eq_mul, zero_add] at e1
  have e2 : (w - z) * γ z (fh w) = 0 := by rw [sub_mul]; exact e1
  exact (mul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr (Ne.symm hzw))

include hρ₁ hR hsep hfd hfr hγd hγr in
/-- The witness kills the local resolvent of `f`. -/
theorem K_fh_zero : ∀ w : ℂ, ρ₁ < ‖w - c₁‖ → ‖w - c₁‖ ≠ R →
    contourK c₁ R fh γ (fh w) = 0 := by
  intro w hw hwR
  have hR0 : 0 < R := hρ₁.trans hR
  set r₂ := ‖c₁ - c₂‖ - ρ₂
  have hRr₂ : R < r₂ := by simp only [r₂]; linarith
  have hball := ball_sub_U₂ c₁ c₂ ρ₂ R hsep
  have hγc : ContinuousOn γ (sphere c₁ |R|) := by
    refine hγd.continuousOn.mono fun z hz => hball z ?_
    rw [mem_sphere, dist_eq_norm, abs_of_pos hR0] at hz
    rw [mem_ball, dist_eq_norm, hz]; exact hRr₂
  rw [contourK_apply c₁ ρ₁ R hρ₁ hR fh hfd γ hγc (fh w)]
  have e : fcalc c₁ R fh (fun z => γ z (fh w)) = fcalc c₁ R fh (fun _ => 0) := by
    refine fcalc_congr c₁ R fh _ _ hR0.le fun z hz => ?_
    rw [mem_sphere, dist_eq_norm] at hz
    have hzU : ρ₂ < ‖z - c₂‖ := hball z (by rw [mem_ball, dist_eq_norm, hz]; exact hRr₂)
    have hzw : z ≠ w := by rintro rfl; exact hwR hz
    exact gamma_fh_zero T c₁ c₂ ρ₁ ρ₂ R hR hsep f g fh hfd hfr γ hγd hγr z w hzU hw hzw
  rw [e]
  simp [fcalc, circleIntegral]

include hfr in
/-- Cyclicity of `v` for `T*` forces `f = 0` once `⟪v, f̂⟫` is constant near `∞`. -/
theorem f_zero_of_inner (v : H) (hcv : ∀ x : H, (∀ m : ℕ, ⟪x, ((T†) ^ m) v⟫ = 0) → x = 0)
    (κ : ℂ) (M : ℝ) (h : ∀ w : ℂ, M < ‖w‖ → ⟪v, fh w⟫ = κ) : f = 0 := by
  obtain ⟨-, hm⟩ := resolvent_decay T c₁ ρ₁ f fh hfr (innerSL ℂ v) κ M
    (fun w hw => by rw [innerSL_apply_apply]; exact h w hw)
  apply hcv
  intro m
  rw [← star_eq_adjoint, ← star_pow, star_eq_adjoint, adjoint_inner_right, inner_eq_zero_symm]
  have := hm m
  rwa [innerSL_apply_apply] at this

include hρ₁ hR hsep hfd hfr hγd hγr in
/-- **Dual Step 1.** `v ∉ span {g, K* v}`. -/
theorem dual_step1 (v : H) (hcv : ∀ x : H, (∀ m : ℕ, ⟪x, ((T†) ^ m) v⟫ = 0) → x = 0)
    (hf0 : f ≠ 0) :
    v ∉ Submodule.span ℂ ({g, ((contourK c₁ R fh γ)†) v} : Set H) := by
  intro hmem
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
  obtain ⟨hg1, -⟩ := glue_zero T c₁ c₂ ρ₁ ρ₂ (by linarith) f g fh hfd hfr γ hγd hγr
  apply hf0
  refine f_zero_of_inner T c₁ ρ₁ f fh hfr v hcv 0 (‖c₁‖ + ρ₁ + R + 1) fun w hw => ?_
  have hw1 : ρ₁ + R + 1 < ‖w - c₁‖ := by
    have := norm_sub_norm_le w c₁
    linarith
  have hwU : ρ₁ < ‖w - c₁‖ := by linarith [hρ₁.trans hR]
  have hwR : ‖w - c₁‖ ≠ R := by linarith [hρ₁.trans hR]
  rw [← hab, inner_add_left, inner_smul_left, inner_smul_left, hg1 w hwU, adjoint_inner_left,
    K_fh_zero T c₁ c₂ ρ₁ ρ₂ R hρ₁ hR hsep f g fh hfd hfr γ hγd hγr w hwU hwR, inner_zero_right]
  simp

include hρ₁ hρ₂ hR hsep hfd hfr hγd hγr in
/-- **Dual Step 2.** `K* v ∉ ℂ g`. -/
theorem dual_step2 (v : H) (hinjA : ∀ (a : ℂ) (y : H), (T†) y = a • y → y = 0)
    (hcv : ∀ x : H, (∀ m : ℕ, ⟪x, ((T†) ^ m) v⟫ = 0) → x = 0) (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (α : ℂ) : ((contourK c₁ R fh γ)†) v ≠ α • g := by
  intro hp
  have hR0 : 0 < R := hρ₁.trans hR
  set r₂ := ‖c₁ - c₂‖ - ρ₂
  have hRr₂ : R < r₂ := by simp only [r₂]; linarith
  have hball := ball_sub_U₂ c₁ c₂ ρ₂ R hsep
  have hγc : ContinuousOn γ (sphere c₁ |R|) := by
    refine hγd.continuousOn.mono fun z hz => hball z ?_
    rw [mem_sphere, dist_eq_norm, abs_of_pos hR0] at hz
    rw [mem_ball, dist_eq_norm, hz]; exact hRr₂
  -- the second circle
  set R₂ := (ρ₂ + (‖c₁ - c₂‖ - R)) / 2
  have h2 : ρ₂ < R₂ := by simp only [R₂]; linarith
  have hsep2 : R + R₂ < ‖c₁ - c₂‖ := by simp only [R₂]; linarith
  have hR₂0 : 0 < R₂ := hρ₂.trans h2
  set r₁ := ‖c₂ - c₁‖ - ρ₁
  have hR₂r₁ : R₂ < r₁ := by simp only [r₁]; rw [norm_sub_rev]; linarith
  have hball1 := ball_sub_U₂ c₂ c₁ ρ₁ R₂ (by rw [norm_sub_rev]; linarith)
  set U₁ := {z : ℂ | ρ₁ < ‖z - c₁‖}
  have hU₁o : IsOpen U₁ := isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  set U₂ := {z : ℂ | ρ₂ < ‖z - c₂‖}
  have hγc2 : ContinuousOn γ (sphere c₂ |R₂|) := by
    refine hγd.continuousOn.mono fun z hz => ?_
    rw [mem_sphere, dist_eq_norm, abs_of_pos hR₂0] at hz
    show ρ₂ < ‖z - c₂‖; rw [hz]; exact h2
  -- `b = ⟪v, f̂⟫`
  set b : ℂ → ℂ := fun z => ⟪v, fh z⟫
  have hb : DifferentiableOn ℂ b U₁ := (innerSL ℂ v).differentiable.comp_differentiableOn hfd
  have hbc2 : ContinuousOn b (sphere c₂ |R₂|) := hb.continuousOn.mono fun z hz => by
    apply hball1
    rw [mem_sphere, dist_eq_norm, abs_of_pos hR₂0] at hz
    rw [mem_ball, dist_eq_norm, hz]; exact hR₂r₁
  set Ab := ‖c₁‖ + |ρ₁| + ‖T‖
  have hbd : ∀ z, Ab < ‖z‖ → ‖b z‖ ≤ ‖v‖ * ‖f‖ / (‖z‖ - Ab) := by
    intro z hz
    have := local_resolvent_bound T c₁ ρ₁ f fh hfr z hz
    calc ‖b z‖ ≤ ‖v‖ * ‖fh z‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖f‖ / (‖z‖ - Ab)) := by gcongr
      _ = ‖v‖ * ‖f‖ / (‖z‖ - Ab) := by ring
  set A₂ := ‖c₂‖ + |ρ₂| + ‖precomp T‖
  have hres := gamma_resolvent T c₂ ρ₂ g γ hγr
  -- `⟪v, K h⟫` is the dual calculus of `b`
  have hKh : ∀ h, ⟪v, contourK c₁ R fh γ h⟫ = fcalc c₂ R₂ γ b h := by
    intro h
    have hγh : DifferentiableOn ℂ (fun z => γ z h) U₂ :=
      (ContinuousLinearMap.apply ℂ ℂ h).differentiable.comp_differentiableOn hγd
    have had : ∀ z, A₂ < ‖z‖ → ‖γ z h‖ ≤ ‖innerSL ℂ g‖ * ‖h‖ / (‖z‖ - A₂) := by
      intro z hz
      have := local_resolvent_bound (precomp T) c₂ ρ₂ (innerSL ℂ g) γ hres z hz
      calc ‖γ z h‖ ≤ ‖γ z‖ * ‖h‖ := (γ z).le_opNorm h
        _ ≤ ‖innerSL ℂ g‖ / (‖z‖ - A₂) * ‖h‖ := by gcongr
        _ = ‖innerSL ℂ g‖ * ‖h‖ / (‖z‖ - A₂) := by ring
    have h2h := two_hole c₁ c₂ ρ₁ ρ₂ R R₂ hρ₁ hρ₂ hR h2 hsep2 (fun z => γ z h) b hγh hb
      (‖innerSL ℂ g‖ * ‖h‖) A₂ (by positivity) (by positivity) had
      (‖v‖ * ‖f‖) Ab (by positivity) (by positivity) hbd
    have hfc := fh_continuousOn_sphere c₁ ρ₁ R hρ₁ hR fh hfd
    have i1 : CircleIntegrable (fun z => γ z h • fh z) c₁ R :=
      (((ContinuousLinearMap.apply ℂ ℂ h).continuous.comp_continuousOn hγc).smul
        hfc).circleIntegrable'
    have e1 := clm_circleIntegral (innerSL ℂ v) (fun z => γ z h • fh z) c₁ R i1
    simp only [innerSL_apply_apply, inner_smul_right] at e1
    rw [contourK_apply c₁ ρ₁ R hρ₁ hR fh hfd γ hγc h, fcalc_dual_apply c₂ R₂ γ b hbc2 hγc2 h]
    unfold fcalc
    rw [inner_neg_right, inner_smul_right, e1]
    have e2 : (∮ z in C(c₂, R₂), b z * γ z h) = ∮ z in C(c₂, R₂), γ z h * b z := by
      congr 1; funext z; ring
    rw [e2, show (∮ z in C(c₂, R₂), γ z h * b z) = -(∮ z in C(c₁, R), γ z h * b z) by
      linear_combination h2h]
    simp only [b]
    ring
  -- `K* v = α g` turns into `(b - ᾱ)[innerSL g] = 0`
  have hconst : fcalc c₂ R₂ γ (fun _ => starRingEnd ℂ α * 1) = starRingEnd ℂ α • innerSL ℂ g := by
    rw [fcalc_smul, fcalc_one (precomp T) c₂ ρ₂ R₂ hρ₂ h2 (innerSL ℂ g) γ hγd hres]
  have heq : fcalc c₂ R₂ γ b = fcalc c₂ R₂ γ (fun _ => starRingEnd ℂ α * 1) := by
    rw [hconst]
    ext h
    rw [← hKh h, ← adjoint_inner_left, hp, inner_smul_left, smul_apply, innerSL_apply_apply,
      smul_eq_mul]
  set ψ : ℂ → ℂ := fun z => b z - starRingEnd ℂ α * 1
  have hψ0 : fcalc c₂ R₂ γ ψ = 0 := by
    rw [fcalc_sub c₂ ρ₂ R₂ hρ₂ h2 γ hγd b _ hbc2 continuousOn_const, heq, sub_self]
  have hψd : DifferentiableOn ℂ ψ (ball c₂ r₁) :=
    (hb.mono fun z hz => hball1 z hz).sub (differentiableOn_const _)
  have hz := fcalc_eq_zero (precomp T) c₂ ρ₂ R₂ r₁ hρ₂ h2 hR₂r₁ (innerSL ℂ g) γ hγd hres
    (innerSL_ne_zero g hg0) (precomp_injective T hinjA) ψ hψd hψ0
  -- identity theorem on `U₁`
  have hψa : AnalyticOnNhd ℂ ψ U₁ := (hb.sub (differentiableOn_const _)).analyticOnNhd hU₁o
  have hr₁0 : 0 < r₁ := hR₂0.trans hR₂r₁
  have hc₂ : c₂ ∈ U₁ := hball1 c₂ (mem_ball_self hr₁0)
  have hev : ψ =ᶠ[𝓝 c₂] 0 :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr₁0)) hz
  have hall := hψa.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_exterior c₁ ρ₁) hc₂ hev
  apply hf0
  refine f_zero_of_inner T c₁ ρ₁ f fh hfr v hcv (starRingEnd ℂ α) (‖c₁‖ + ρ₁) fun w hw => ?_
  have hwU : w ∈ U₁ := by
    show ρ₁ < ‖w - c₁‖
    have := norm_sub_norm_le w c₁
    linarith
  have := hall hwU
  simp only [ψ, b, Pi.zero_apply, mul_one] at this
  exact sub_eq_zero.mp this


include hρ₁ hρ₂ hR hsep hfd hfr hγd hγr in
/-- **Theorem 6.3** (disc version). Let `T = D + u ⊗ v` with `T` and `T*` eigenvalue-free, `u`
cyclic for `T` and `v` cyclic for `T*`. If the local spectra of `f` and `g` are separated by
disjoint discs, the contour witness `K` satisfies `rank [D, K] = 3`. -/
theorem rank_commutator_eq_three (D : H →L[ℂ] H) (u v : H) (hT : ∀ x, T x = D x + ⟪v, x⟫ • u)
    (hinj : ∀ (a : ℂ) (y : H), T y = a • y → y = 0)
    (hinjA : ∀ (a : ℂ) (y : H), (T†) y = a • y → y = 0)
    (hcu : ∀ z : H, (∀ m : ℕ, ⟪z, (T ^ m) u⟫ = 0) → z = 0)
    (hcv : ∀ x : H, (∀ m : ℕ, ⟪x, ((T†) ^ m) v⟫ = 0) → x = 0)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) :
    Module.finrank ℂ (LinearMap.range ((D * contourK c₁ R fh γ - contourK c₁ R fh γ * D :
      H →L[ℂ] H) : H →ₗ[ℂ] H)) = 3 := by
  classical
  set K := contourK c₁ R fh γ with hKdef
  set r₂ := ‖c₁ - c₂‖ - ρ₂
  have hRr₂ : R < r₂ := by simp only [r₂]; linarith
  have hball := ball_sub_U₂ c₁ c₂ ρ₂ R hsep
  have hcomm : ∀ h, T (K h) - K (T h) = ⟪g, h⟫ • f :=
    (contour_witness_explicit T c₁ ρ₁ R r₂ hρ₁ hR hRr₂ f g hf0 hg0 fh hfd hfr γ
      (hγd.mono fun z hz => hball z hz) (fun z hz h => hγr z (hball z hz) h)).2.2
  set q := K u with hq
  set p := (K†) v with hp
  have hD : ∀ y, D y = T y - ⟪v, y⟫ • u := fun y => by rw [hT]; abel
  have hform : ∀ x, (D * K - K * D) x = ⟪-p, x⟫ • u + ⟪v, x⟫ • q + ⟪g, x⟫ • f := by
    intro x
    have e1 : ⟪v, K x⟫ = ⟪p, x⟫ := (adjoint_inner_left K x v).symm
    rw [sub_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hD (K x), hD x,
      map_sub, map_smul, inner_neg_left, e1]
    have := hcomm x
    linear_combination (norm := module) this
  -- independence of `u, q, f`
  have hi1 : LinearIndependent ℂ ![u, q, f] := by
    rw [show ![u, q, f] = Fin.cons u ![q, f] from rfl, linearIndependent_finCons]
    refine ⟨?_, ?_⟩
    · rw [linearIndependent_fin2]
      refine ⟨by simpa using hf0, fun a h => ?_⟩
      apply step2 T c₁ c₂ ρ₁ ρ₂ R hρ₁ hR hsep f g fh hfd hfr γ hγd hγr hinj u hcu hg0 hf0 a
      simpa using h.symm
    · have hr : Set.range ![q, f] = {f, q} := by
        rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
          Set.singleton_union, Set.pair_comm]
      rw [hr]
      exact step1 T c₁ c₂ ρ₁ ρ₂ R hρ₁ hR hsep f g fh hfd hfr γ hγd hγr u hcu hg0
  -- independence of `v, -p, g`
  have hi2 : LinearIndependent ℂ ![v, -p, g] := by
    rw [show ![v, -p, g] = Fin.cons v ![-p, g] from rfl, linearIndependent_finCons]
    refine ⟨?_, ?_⟩
    · rw [linearIndependent_fin2]
      refine ⟨by simpa using hg0, fun a h => ?_⟩
      apply dual_step2 T c₁ c₂ ρ₁ ρ₂ R hρ₁ hρ₂ hR hsep f g fh hfd hfr γ hγd hγr v hinjA hcv hf0
        hg0 (-a)
      have h' : a • g = -p := by simpa using h
      show p = (-a) • g
      rw [neg_smul, h', neg_neg]
    · have hr : Set.range ![-p, g] = {-p, g} := by
        rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
          Set.singleton_union]
      rw [hr]
      intro hmem
      apply dual_step1 T c₁ c₂ ρ₁ ρ₂ R hρ₁ hR hsep f g fh hfd hfr γ hγd hγr v hcv hf0
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
      rw [Submodule.mem_span_pair]
      refine ⟨b, -a, ?_⟩
      show b • g + (-a) • p = v
      rw [← hab]
      module
  set w : Fin 3 → H := ![-p, v, g]
  have hw : LinearIndependent ℂ w := by
    have := hi2.comp (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (0 : Fin 3) 1).injective
    convert this using 1
    funext i
    fin_cases i <;> rfl
  -- factor the commutator through `ℂ³`
  set A : (Fin 3 → ℂ) →ₗ[ℂ] H := Fintype.linearCombination ℂ ![u, q, f]
  set B : H →ₗ[ℂ] (Fin 3 → ℂ) :=
    LinearMap.pi fun i => ((innerSL ℂ (w i) : H →L[ℂ] ℂ) : H →ₗ[ℂ] ℂ)
  have hBapp : ∀ x i, B x i = ⟪w i, x⟫ := fun x i => rfl
  have hcompeq : (((D * K - K * D) : H →L[ℂ] H) : H →ₗ[ℂ] H) = A ∘ₗ B := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hform x,
      Fintype.linearCombination_apply, Fin.sum_univ_three, hBapp, hBapp, hBapp]
    rfl
  have hA : Injective A := linearIndependent_iff_injective_fintypeLinearCombination.mp hi1
  have hB : Surjective B := by
    set V := Submodule.span ℂ (Set.range w)
    haveI : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range w)
    have hV : Module.finrank ℂ V = 3 := by rw [finrank_span_eq_card hw, Fintype.card_fin]
    set B' := B ∘ₗ V.subtype
    have hB'i : Injective B' := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have hx0 : ∀ i, ⟪w i, (x : H)⟫ = 0 := fun i => by
        have := congrFun hx i
        rw [LinearMap.comp_apply, Submodule.subtype_apply, hBapp] at this
        exact this
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp x.2
      have hxx : ⟪(x : H), (x : H)⟫ = 0 := by
        calc ⟪(x : H), (x : H)⟫ = ⟪∑ i, c i • w i, (x : H)⟫ := by rw [hc]
          _ = 0 := by
            rw [sum_inner]
            simp [inner_smul_left, hx0]
      exact Subtype.ext (inner_self_eq_zero.mp hxx)
    have hB's : Surjective B' :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [hV, Module.finrank_fin_fun])).mp hB'i
    intro y
    obtain ⟨x, hx⟩ := hB's y
    exact ⟨x, hx⟩
  rw [hcompeq, LinearMap.range_comp_of_range_eq_top A (LinearMap.range_eq_top.mpr hB),
    LinearMap.finrank_range_of_inj hA, Module.finrank_fin_fun]

end Main

end MathFormal.Subspace.Pearcy
