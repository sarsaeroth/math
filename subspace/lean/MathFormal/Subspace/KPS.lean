import MathFormal.Subspace.Lomonosov

/-!
# The Kim–Pearcy–Shields theorem

* `exists_hyperinvariant_of_finiteDimensional_invariant`: a nonscalar operator with a nonzero
  finite-dimensional invariant subspace has a nontrivial closed hyperinvariant subspace.
* `transitive_of_no_hyperinvariant`: without nontrivial hyperinvariant subspaces the commutant is
  transitive (this is the first step of Lomonosov's proof, extracted).
* `isCompactOperator_adjoint`: on a Hilbert space the adjoint of a compact operator is compact.
* `kim_pearcy_shields`: **Kim–Pearcy–Shields (1975).** If `T` is not scalar and there is a
  nonzero compact `K` with `TK - KT = f ⊗ g` (rank at most one), then `T` has a nontrivial closed
  hyperinvariant subspace.

The proof: by Lomonosov's lemma the commutant contains `A` with `AKx = x`, `x ≠ 0`. Put `C = AK`, so
`[T, C] = (Af) ⊗ g`. Either `g ⊥ ker(C - 1)`, and then `ker(C - 1)` is a finite-dimensional
`T`-invariant subspace, or `Af ∈ ran(1 - C)`, and then `ker(C* - 1)` (nonzero by the Fredholm
alternative applied to the compact `C*`) is `T*`-invariant; an eigenvector `w` of `T*` gives the
hyperinvariant subspace `closure ran(T - μ)` orthogonal to `w`.
-/

open Filter Topology Metric Module End
open scoped InnerProduct

namespace MathFormal.Subspace

section Banach

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- A nonzero finite-dimensional invariant subspace of a nonscalar operator yields a nontrivial
closed hyperinvariant subspace (an eigenspace). -/
theorem exists_hyperinvariant_of_finiteDimensional_invariant (T : X →L[ℂ] X)
    (hns : ∀ c : ℂ, T ≠ c • 1) (E : Submodule ℂ X) [FiniteDimensional ℂ E] (hE : E ≠ ⊥)
    (hTE : ∀ v ∈ E, T v ∈ E) :
    ∃ M : Submodule ℂ X, M ≠ ⊥ ∧ M ≠ ⊤ ∧ IsHyperinvariant T M := by
  haveI : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE
  have hTE' : ∀ v ∈ E, (T : End ℂ X) v ∈ E := hTE
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((T : End ℂ X).restrict hTE')
  obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
  have hTv : T v = μ • (v : X) := by
    have := congrArg Subtype.val (mem_eigenspace_iff.mp hv)
    simpa using this
  refine ⟨eigenspace (T : End ℂ X) μ, ?_, ?_, isHyperinvariant_eigenspace T μ⟩
  · exact (Submodule.ne_bot_iff _).mpr ⟨v, mem_eigenspace_iff.mpr hTv,
      fun h => hv0 (Subtype.ext h)⟩
  · intro htop
    apply hns μ
    ext y
    have hy : y ∈ eigenspace (T : End ℂ X) μ := htop ▸ Submodule.mem_top
    rw [mem_eigenspace_iff] at hy
    simpa using hy

/-- If `T` has no nontrivial hyperinvariant subspace, its commutant is transitive. -/
theorem transitive_of_no_hyperinvariant (T : X →L[ℂ] X)
    (hcon : ∀ M : Submodule ℂ X, M ≠ ⊥ → M ≠ ⊤ → ¬ IsHyperinvariant T M) :
    ∀ y : X, y ≠ 0 → ∀ x : X, ∀ ε > 0, ∃ A ∈ commutant T, dist (A y) x < ε := by
  intro y hy x ε hε
  have hne : (commutantOrbit T y).topologicalClosure ≠ ⊥ := by
    intro h
    have : y ∈ (commutantOrbit T y).topologicalClosure :=
      Submodule.le_topologicalClosure _ ⟨1, Commute.one_left T, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact hy this
  have htop := by_contra fun h => hcon _ hne h (isHyperinvariant_closure_orbit T y)
  have hx : x ∈ closure (commutantOrbit T y : Set X) := by
    rw [← Submodule.topologicalClosure_coe, htop]
    trivial
  obtain ⟨_, ⟨A, hA, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hx ε hε
  exact ⟨A, hA, by rw [dist_comm]; exact hd⟩

end Banach

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" a ", " b "⟫" => @inner ℂ _ _ a b

open ContinuousLinearMap in
/-- On a Hilbert space the adjoint of a compact operator is compact. -/
theorem isCompactOperator_adjoint {C : H →L[ℂ] H} (hC : IsCompactOperator C) :
    IsCompactOperator (C†) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall ((C†) : H →ₗ[ℂ] H) one_pos).mpr ?_
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  -- `C C†` is compact, so the image of the ball under it is totally bounded
  have hCC : IsCompactOperator (C ∘L C†) := hC.comp_clm (C†)
  have htb : TotallyBounded ((C ∘L C†) '' closedBall (0 : H) 1) :=
    ((isCompactOperator_iff_isCompact_closure_image_closedBall ((C ∘L C†) : H →ₗ[ℂ] H) one_pos).mp hCC).totallyBounded
      |>.subset subset_closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨t, hts, htfin, hcov⟩ := finite_approx_of_totallyBounded htb (ε ^ 2 / 4) (by positivity)
  -- choose preimages in the ball
  have hpre : ∀ z ∈ t, ∃ x ∈ closedBall (0 : H) 1, (C ∘L C†) x = z := fun z hz => hts hz
  choose! xs hxsB hxs using hpre
  refine ⟨(fun z => (C†) (xs z)) '' t, htfin.image _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp (hcov ⟨x, hx, rfl⟩)
  refine Set.mem_iUnion₂.mpr ⟨(C†) (xs z), ⟨z, hz, rfl⟩, ?_⟩
  -- `‖C†(x - x_z)‖² = Re ⟪C C†(x - x_z), x - x_z⟫ ≤ ‖C C†(x - x_z)‖ · 2`
  set w := x - xs z with hw
  have hwn : ‖w‖ ≤ 2 := by
    have h1 : ‖x‖ ≤ 1 := by simpa using hx
    have h2 : ‖xs z‖ ≤ 1 := by simpa using hxsB z hz
    calc ‖w‖ ≤ ‖x‖ + ‖xs z‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have hsmall : ‖(C ∘L C†) w‖ < ε ^ 2 / 4 := by
    rw [hw, map_sub, hxs z hz, ← dist_eq_norm]
    simpa using hxz
  have hkey : ‖(C†) w‖ ^ 2 ≤ ‖(C ∘L C†) w‖ * ‖w‖ := by
    have h1 : (‖(C†) w‖ : ℝ) ^ 2 = RCLike.re ⟪(C†) w, (C†) w⟫ := by
      rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
    have h2 : ⟪(C†) w, (C†) w⟫ = ⟪w, (C ∘L C†) w⟫ := by
      rw [ContinuousLinearMap.comp_apply, ← adjoint_inner_right, adjoint_adjoint]
    rw [h1, h2]
    calc RCLike.re ⟪w, (C ∘L C†) w⟫ ≤ ‖⟪w, (C ∘L C†) w⟫‖ := RCLike.re_le_norm _
      _ ≤ ‖w‖ * ‖(C ∘L C†) w‖ := norm_inner_le_norm _ _
      _ = ‖(C ∘L C†) w‖ * ‖w‖ := mul_comm _ _
  have hlt : ‖(C†) w‖ ^ 2 < ε ^ 2 := by
    calc ‖(C†) w‖ ^ 2 ≤ ‖(C ∘L C†) w‖ * ‖w‖ := hkey
      _ ≤ ‖(C ∘L C†) w‖ * 2 := by gcongr
      _ < ε ^ 2 / 4 * 2 := by gcongr
      _ ≤ ε ^ 2 := by nlinarith
  have : ‖(C†) w‖ < ε := by
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).mp hlt
  rw [mem_ball, dist_eq_norm]
  have hsub : (C†) x - (C†) (xs z) = (C†) w := by rw [hw, map_sub]
  show ‖(C†) x - (C†) (xs z)‖ < ε
  rw [hsub]
  exact this

open ContinuousLinearMap in
/-- **Kim–Pearcy–Shields.** If `T` is not a scalar multiple of the identity and there is a nonzero
compact `K` with `(TK - KT) x = ⟪g, x⟫ f` for all `x`, then `T` has a nontrivial closed
hyperinvariant subspace. -/
theorem kim_pearcy_shields (T K : H →L[ℂ] H) (hK : IsCompactOperator K) (hK0 : K ≠ 0)
    (hns : ∀ c : ℂ, T ≠ c • 1) (f g : H) (hcomm : ∀ x, T (K x) - K (T x) = ⟪g, x⟫ • f) :
    ∃ M : Submodule ℂ H, M ≠ ⊥ ∧ M ≠ ⊤ ∧ IsHyperinvariant T M := by
  by_contra hcon
  push Not at hcon
  have hcon' : ∀ M : Submodule ℂ H, M ≠ ⊥ → M ≠ ⊤ → ¬ IsHyperinvariant T M :=
    fun M h1 h2 h3 => hcon M h1 h2 h3
  obtain ⟨A, hA, x, hx0, hAx⟩ :=
    lomonosov_lemma (commutant T) (transitive_of_no_hyperinvariant T hcon') K hK hK0
  have hAT : Commute A T := hA
  set C : H →L[ℂ] H := A * K with hCdef
  have hC : IsCompactOperator C := hK.clm_comp A
  -- the commutator of `T` with `C`
  have hTC : ∀ y, T (C y) - C (T y) = ⟪g, y⟫ • A f := by
    intro y
    have h1 : T (A (K y)) = A (T (K y)) := by
      have := congrArg (fun S : H →L[ℂ] H => S (K y)) hAT.eq
      simpa using this.symm
    simp only [hCdef, ContinuousLinearMap.mul_apply, h1, ← map_sub, hcomm y, map_smul]
  set E := eigenspace (C : End ℂ H) 1 with hEdef
  have hxE : x ∈ E := by rw [mem_eigenspace_iff, one_smul]; exact hAx
  haveI : FiniteDimensional ℂ E := finiteDimensional_eigenspace_one C hC
  have hEne : E ≠ ⊥ := (Submodule.ne_bot_iff E).mpr ⟨x, hxE, hx0⟩
  by_cases hgE : ∀ e ∈ E, ⟪g, e⟫ = 0
  · -- Case 1: `E` is `T`-invariant
    apply absurd (exists_hyperinvariant_of_finiteDimensional_invariant T hns E hEne ?_)
    · rintro ⟨M, h1, h2, h3⟩; exact hcon M h1 h2 h3
    intro e he
    have hCe : C e = e := by
      have := mem_eigenspace_iff.mp he; rw [one_smul] at this; exact this
    rw [mem_eigenspace_iff, one_smul]
    have := hTC e
    rw [hCe, hgE e he, zero_smul, sub_eq_zero] at this
    exact this.symm
  · -- Case 2: `A f ∈ ran (1 - C)`, so `ker (C† - 1)` is `T†`-invariant
    push Not at hgE
    obtain ⟨e0, he0, hge0⟩ := hgE
    have hCe0 : C e0 = e0 := by
      have := mem_eigenspace_iff.mp he0; rw [one_smul] at this; exact this
    -- `A f = (1 - C) w`
    set w : H := (⟪g, e0⟫)⁻¹ • T e0
    have hAf : A f = w - C w := by
      have := hTC e0
      rw [hCe0] at this
      simp only [w, map_smul]
      rw [← smul_sub, this, smul_smul, inv_mul_cancel₀ hge0, one_smul]
    -- `C†` is compact and has eigenvalue `1`
    have hC' : IsCompactOperator (C†) := isCompactOperator_adjoint hC
    have h1spec : (1 : ℂ) ∈ spectrum ℂ C := by
      have hev : HasEigenvalue (C : End ℂ H) 1 :=
        Module.End.hasEigenvalue_of_hasEigenvector ⟨hxE, hx0⟩
      exact (IsCompactOperator.hasEigenvalue_iff_mem_spectrum hC one_ne_zero).mp hev
    have h1spec' : (1 : ℂ) ∈ spectrum ℂ (C†) := by
      rw [← star_eq_adjoint, spectrum.map_star]
      simpa using h1spec
    have hev' : HasEigenvalue ((C†) : End ℂ H) 1 :=
      (IsCompactOperator.hasEigenvalue_iff_mem_spectrum hC' one_ne_zero).mpr h1spec'
    set E' := eigenspace ((C†) : End ℂ H) 1 with hE'def
    haveI : FiniteDimensional ℂ E' := finiteDimensional_eigenspace_one (C†) hC'
    have hE'ne : E' ≠ ⊥ := by
      obtain ⟨v0, hv0E, hv00⟩ := hev'.exists_hasEigenvector
      exact (Submodule.ne_bot_iff _).mpr ⟨v0, hv0E, hv00⟩
    -- `A f ⊥ E'`
    have hAfE' : ∀ e ∈ E', ⟪A f, e⟫ = 0 := by
      intro e he
      have hCe : (C†) e = e := by
        have := mem_eigenspace_iff.mp he; rw [one_smul] at this; exact this
      rw [hAf, inner_sub_left, ← adjoint_inner_right, hCe, sub_self]
    -- `E'` is `T†`-invariant
    have hTE' : ∀ e ∈ E', (T†) e ∈ E' := by
      intro e he
      have hCe : (C†) e = e := by
        have := mem_eigenspace_iff.mp he; rw [one_smul] at this; exact this
      rw [mem_eigenspace_iff, one_smul]
      apply ext_inner_left ℂ
      intro y
      change ⟪y, (C†) ((T†) e)⟫ = ⟪y, (T†) e⟫
      rw [adjoint_inner_right, adjoint_inner_right, adjoint_inner_right]
      have h := hTC y
      rw [sub_eq_iff_eq_add] at h
      rw [h, inner_add_left, inner_smul_left, hAfE' e he, mul_zero, zero_add,
        ← adjoint_inner_right, hCe]
    -- an eigenvector of `T†` in `E'`
    haveI : Nontrivial E' := Submodule.nontrivial_iff_ne_bot.mpr hE'ne
    have hTE'' : ∀ v ∈ E', ((T†) : End ℂ H) v ∈ E' := hTE'
    obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue (((T†) : End ℂ H).restrict hTE'')
    obtain ⟨v, hv, hv0⟩ := hν.exists_hasEigenvector
    have hTv : (T†) v = ν • (v : H) := by
      have := congrArg Subtype.val (mem_eigenspace_iff.mp hv)
      simpa using this
    have hv0' : (v : H) ≠ 0 := fun h => hv0 (Subtype.ext h)
    -- the hyperinvariant subspace `closure ran (T - conj ν)`
    set c : ℂ := (starRingEnd ℂ) ν
    set R := LinearMap.range ((T - c • 1 : H →L[ℂ] H) : H →ₗ[ℂ] H)
    have hperp : ∀ y, ⟪(v : H), (T - c • 1) y⟫ = 0 := by
      intro y
      rw [ContinuousLinearMap.sub_apply, inner_sub_right, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply, inner_smul_right, ← adjoint_inner_left, hTv,
        inner_smul_left]
      simp [c]
    apply hcon R.topologicalClosure
    · intro h
      apply hns c
      ext y
      have : (T - c • 1) y ∈ R.topologicalClosure :=
        Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ y)
      rw [h, Submodule.mem_bot] at this
      simpa [sub_eq_zero] using this
    · intro h
      apply hv0'
      -- `v` is orthogonal to the closure of `R`, which would be everything
      have hvR : ∀ z ∈ R.topologicalClosure, ⟪(v : H), z⟫ = 0 := by
        intro z hz
        have hclosed : IsClosed {z : H | ⟪(v : H), z⟫ = 0} :=
          isClosed_eq (continuous_const.inner continuous_id) continuous_const
        rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hz
        refine closure_minimal ?_ hclosed hz
        rintro _ ⟨y, rfl⟩
        exact hperp y
      have := hvR v (h ▸ Submodule.mem_top)
      exact inner_self_eq_zero.mp this
    · refine ⟨Submodule.isClosed_topologicalClosure _, ?_⟩
      intro B hB z hz
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hz ⊢
      refine map_mem_closure B.continuous hz ?_
      rintro _ ⟨y, rfl⟩
      refine ⟨B y, ?_⟩
      have h1 : T (B y) = B (T y) := by
        have := congrArg (fun S : H →L[ℂ] H => S y) hB.eq
        simpa using this.symm
      simp [h1, map_sub, map_smul]

end Hilbert

end MathFormal.Subspace
