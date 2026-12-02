import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Invariant subspaces of compact operators (Hilden's proof of Lomonosov's theorem)

For a complex Banach space `X` we prove:

* `exists_hyperinvariant_of_isCompactOperator`: a compact operator `K` that is not a scalar
  multiple of the identity has a nontrivial closed **hyperinvariant** subspace, i.e. a closed
  subspace `M ≠ ⊥, ⊤` invariant under every operator commuting with `K`.
* `lomonosov`: if `X` is infinite-dimensional and `T` commutes with a nonzero compact operator,
  then `T` has a nontrivial closed invariant subspace (Lomonosov 1973, invariant-subspace form).
* `aronszajn_smith`: on an infinite-dimensional complex Banach space every compact operator has a
  nontrivial closed invariant subspace (Aronszajn–Smith 1954).

The proof follows H. M. Hilden's argument (see A. J. Michaels, *Hilden's simple proof of
Lomonosov's invariant subspace theorem*, Adv. Math. 25 (1977) 56–58). It needs no fixed-point
theorem: the non-quasinilpotent case is the Fredholm alternative, and the quasinilpotent case uses
Gelfand's spectral radius formula and compactness only.
-/

open Filter Topology Metric Module End

namespace MathFormal.Subspace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- `M` is a closed subspace invariant under every operator commuting with `K`. -/
def IsHyperinvariant (K : X →L[ℂ] X) (M : Submodule ℂ X) : Prop :=
  IsClosed (M : Set X) ∧ ∀ A : X →L[ℂ] X, Commute A K → ∀ x ∈ M, A x ∈ M

/-- The orbit `{A y : A commutes with K}` of `y` under the commutant of `K`. -/
def commutantOrbit (K : X →L[ℂ] X) (y : X) : Submodule ℂ X where
  carrier := {z | ∃ A : X →L[ℂ] X, Commute A K ∧ A y = z}
  add_mem' := by
    rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A + B, hA.add_left hB, by simp⟩
  zero_mem' := ⟨0, Commute.zero_left K, by simp⟩
  smul_mem' := by
    rintro c _ ⟨A, hA, rfl⟩
    exact ⟨c • A, hA.smul_left c, by simp⟩

lemma apply_comm {A K : X →L[ℂ] X} (h : Commute A K) (x : X) : A (K x) = K (A x) := by
  have := congrArg (fun T : X →L[ℂ] X => T x) h.eq
  simpa using this

/-- The closure of a commutant orbit is hyperinvariant. -/
lemma isHyperinvariant_closure_orbit (K : X →L[ℂ] X) (y : X) :
    IsHyperinvariant K (commutantOrbit K y).topologicalClosure := by
  refine ⟨Submodule.isClosed_topologicalClosure _, ?_⟩
  intro B hB x hx
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx ⊢
  refine map_mem_closure B.continuous hx ?_
  rintro _ ⟨A, hA, rfl⟩
  exact ⟨B * A, hB.mul_left hA, rfl⟩

/-- Eigenspaces are hyperinvariant. -/
lemma isHyperinvariant_eigenspace (K : X →L[ℂ] X) (μ : ℂ) :
    IsHyperinvariant K (eigenspace (K : End ℂ X) μ) := by
  constructor
  · have : (eigenspace (K : End ℂ X) μ : Set X) = (K - μ • 1 : X →L[ℂ] X) ⁻¹' {0} := by
      ext x
      simp [mem_eigenspace_iff, sub_eq_zero]
    rw [this]
    exact isClosed_singleton.preimage (map_continuous _)
  · intro A hA x hx
    rw [mem_eigenspace_iff] at hx ⊢
    change K (A x) = μ • A x
    change K x = μ • x at hx
    rw [← apply_comm hA, hx, map_smul]

/-- Gelfand's formula, quantitative form: if the spectral radius of `K` is zero, then for every
`c > 0`, eventually `c ^ n * ‖K ^ n‖ ≤ (1/2) ^ n`. -/
lemma eventually_pow_mul_norm_pow_le (K : X →L[ℂ] X) (hq : spectralRadius ℂ K = 0)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, c ^ n * ‖K ^ n‖ ≤ (1 / 2 : ℝ) ^ n := by
  have hg := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius K
  rw [hq] at hg
  set ε : ℝ := 1 / (2 * c) with hε
  have hεpos : 0 < ε := by positivity
  have hlt : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (‖K ^ n‖ ^ (1 / n : ℝ)) < ENNReal.ofReal ε :=
    hg.eventually (gt_mem_nhds (by simpa using hεpos))
  filter_upwards [hlt, eventually_ge_atTop 1] with n hn hn1
  have hn0 : n ≠ 0 := by omega
  rw [ENNReal.ofReal_lt_ofReal_iff hεpos] at hn
  have hroot : (‖K ^ n‖ ^ (1 / n : ℝ)) ^ n = ‖K ^ n‖ := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      inv_mul_cancel₀ (by exact_mod_cast hn0), Real.rpow_one]
  have hle : ‖K ^ n‖ ≤ ε ^ n := by
    rw [← hroot]
    exact pow_le_pow_left₀ (by positivity) hn.le n
  calc c ^ n * ‖K ^ n‖ ≤ c ^ n * ε ^ n := by gcongr
    _ = (c * ε) ^ n := (mul_pow c ε n).symm
    _ = (1 / 2 : ℝ) ^ n := by
      congr 1
      rw [hε]
      field_simp

/-- **Hilden's lemma.** A nonzero compact quasinilpotent operator has a nontrivial closed
hyperinvariant subspace. -/
theorem hilden (K : X →L[ℂ] X) (hK : IsCompactOperator K) (hK0 : K ≠ 0)
    (hq : spectralRadius ℂ K = 0) :
    ∃ M : Submodule ℂ X, M ≠ ⊥ ∧ M ≠ ⊤ ∧ IsHyperinvariant K M := by
  by_contra hcon
  push_neg at hcon
  -- every nonzero vector has a dense commutant orbit
  have hdense : ∀ y : X, y ≠ 0 → ∀ x : X, x ∈ closure (commutantOrbit K y : Set X) := by
    intro y hy x
    have hne : (commutantOrbit K y).topologicalClosure ≠ ⊥ := by
      intro h
      have : y ∈ (commutantOrbit K y).topologicalClosure :=
        Submodule.le_topologicalClosure _ ⟨1, Commute.one_left K, rfl⟩
      rw [h, Submodule.mem_bot] at this
      exact hy this
    have htop := by_contra fun h => hcon _ hne h (isHyperinvariant_closure_orbit K y)
    rw [← Submodule.topologicalClosure_coe, htop]
    trivial
  -- choose `x₀` with `K x₀ ≠ 0` and the ball `B = closedBall x₀ r`
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, K x₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hK0 (ContinuousLinearMap.ext h)
  have hKpos : 0 < ‖K‖ := norm_pos_iff.mpr hK0
  have hKx₀ : 0 < ‖K x₀‖ := norm_pos_iff.mpr hx₀
  set r : ℝ := ‖K x₀‖ / (2 * ‖K‖) with hr
  have hrpos : 0 < r := by positivity
  have hx₀r : 2 * r ≤ ‖x₀‖ := by
    have := K.le_opNorm x₀
    have h2 : 2 * r = ‖K x₀‖ / ‖K‖ := by rw [hr]; field_simp
    rw [h2, div_le_iff₀ hKpos]
    linarith [mul_comm ‖K‖ ‖x₀‖]
  set B := closedBall x₀ r
  have hKB : ∀ x ∈ B, ‖K x₀‖ / 2 ≤ ‖K x‖ := by
    intro x hx
    have h1 : ‖K x - K x₀‖ ≤ ‖K x₀‖ / 2 := by
      rw [← map_sub]
      calc ‖K (x - x₀)‖ ≤ ‖K‖ * ‖x - x₀‖ := K.le_opNorm _
        _ ≤ ‖K‖ * r := by gcongr; exact mem_closedBall_iff_norm.mp hx
        _ = ‖K x₀‖ / 2 := by rw [hr]; field_simp
    have h2 := norm_sub_norm_le (K x₀) (K x)
    rw [norm_sub_rev] at h2
    linarith
  -- `S = closure (K '' B)` is compact and avoids a neighbourhood of `0`
  set S := closure (K '' B)
  have hS : IsCompact S := by
    refine (hK.isCompact_closure_image_closedBall (‖x₀‖ + r)).of_isClosed_subset isClosed_closure
      (closure_mono (Set.image_mono ?_))
    intro x hx
    rw [mem_closedBall_zero_iff]
    have := norm_le_norm_add_norm_sub' x x₀
    have h' : ‖x - x₀‖ ≤ r := mem_closedBall_iff_norm.mp hx
    linarith
  have hSnorm : ∀ y ∈ S, ‖K x₀‖ / 2 ≤ ‖y‖ := by
    have : K '' B ⊆ {y | ‖K x₀‖ / 2 ≤ ‖y‖} := by
      rintro _ ⟨x, hx, rfl⟩
      exact hKB x hx
    exact fun y hy => closure_minimal this (isClosed_le continuous_const continuous_norm) hy
  -- open cover of `S` by `{y | dist (A y) x₀ < r}`, `A` in the commutant
  let ι := {A : X →L[ℂ] X // Commute A K}
  let U : ι → Set X := fun A => {y | dist (A.1 y) x₀ < r}
  have hU : ∀ i, IsOpen (U i) := fun i =>
    isOpen_lt (i.1.continuous.dist continuous_const) continuous_const
  have hcover : S ⊆ ⋃ i, U i := by
    intro y hy
    have hy0 : y ≠ 0 := by
      intro h
      have := hSnorm y hy
      rw [h, norm_zero] at this
      linarith
    obtain ⟨z, ⟨A, hA, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp (hdense y hy0 x₀) r hrpos
    exact Set.mem_iUnion.mpr ⟨⟨A, hA⟩, by
      show dist (A y) x₀ < r
      rw [dist_comm]; exact hz⟩
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover U hU hcover
  set c : ℝ := ∑ i ∈ t, ‖i.1‖ + 1 with hc
  have hcpos : 0 < c := by positivity
  have hcbound : ∀ i ∈ t, ‖i.1‖ ≤ c := by
    intro i hi
    have := Finset.single_le_sum (f := fun i : ι => ‖i.1‖) (fun _ _ => norm_nonneg _) hi
    linarith
  -- one step: from a point of `B`, apply `K` and steer back into `B` with a commutant element
  have hstep : ∀ x ∈ B, ∃ A : X →L[ℂ] X, Commute A K ∧ ‖A‖ ≤ c ∧ A (K x) ∈ B := by
    intro x hx
    have hKx : K x ∈ S := subset_closure ⟨x, hx, rfl⟩
    obtain ⟨i, hi, hiU⟩ := Set.mem_iUnion₂.mp (ht hKx)
    exact ⟨i.1, i.2, hcbound i hi, mem_closedBall.mpr (le_of_lt hiU)⟩
  -- iterate
  have hiter : ∀ m : ℕ, ∃ P : X →L[ℂ] X, Commute P K ∧ ‖P‖ ≤ c ^ m ∧ P ((K ^ m) x₀) ∈ B := by
    intro m
    induction m with
    | zero =>
      refine ⟨1, Commute.one_left K, ?_, ?_⟩
      · rw [pow_zero]
        exact ContinuousLinearMap.norm_id_le
      · show (1 : X →L[ℂ] X) ((K ^ 0) x₀) ∈ closedBall x₀ r
        simpa using hrpos.le
    | succ m ih =>
      obtain ⟨P, hP, hPn, hPB⟩ := ih
      obtain ⟨A, hA, hAn, hAB⟩ := hstep _ hPB
      refine ⟨A * P, hA.mul_left hP, ?_, ?_⟩
      · calc ‖A * P‖ ≤ ‖A‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le A P
          _ ≤ c * c ^ m := by gcongr
          _ = c ^ (m + 1) := by ring
      · rw [pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
          apply_comm hP]
        exact hAB
  -- the iterates stay in `B`, far from `0`, yet tend to `0`
  obtain ⟨n, hn⟩ := (eventually_pow_mul_norm_pow_le K hq hcpos).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).eventually (gt_mem_nhds (div_pos hrpos (by linarith : (0 : ℝ) < ‖x₀‖ + 1))))
    |>.exists
  obtain ⟨hn1, hn2⟩ := hn
  obtain ⟨P, -, hPn, hPB⟩ := hiter n
  have hlow : r ≤ ‖P ((K ^ n) x₀)‖ := by
    have h1 : dist (P ((K ^ n) x₀)) x₀ ≤ r := mem_closedBall.mp hPB
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_norm_le x₀ (P ((K ^ n) x₀))
    rw [norm_sub_rev] at h2
    linarith
  have hup : ‖P ((K ^ n) x₀)‖ ≤ (1 / 2 : ℝ) ^ n * ‖x₀‖ := by
    calc ‖P ((K ^ n) x₀)‖ ≤ ‖P‖ * ‖(K ^ n) x₀‖ := P.le_opNorm _
      _ ≤ ‖P‖ * (‖K ^ n‖ * ‖x₀‖) := by gcongr; exact (K ^ n).le_opNorm _
      _ ≤ c ^ n * (‖K ^ n‖ * ‖x₀‖) := by gcongr
      _ = (c ^ n * ‖K ^ n‖) * ‖x₀‖ := by ring
      _ ≤ (1 / 2 : ℝ) ^ n * ‖x₀‖ := by gcongr
  have : (1 / 2 : ℝ) ^ n * ‖x₀‖ < r := by
    have hx0 : 0 ≤ ‖x₀‖ := norm_nonneg _
    calc (1 / 2 : ℝ) ^ n * ‖x₀‖ ≤ (1 / 2 : ℝ) ^ n * (‖x₀‖ + 1) := by gcongr; linarith
      _ < r / (‖x₀‖ + 1) * (‖x₀‖ + 1) := by gcongr
      _ = r := by field_simp
  linarith

/-- A compact operator that is not a scalar multiple of the identity has a nontrivial closed
hyperinvariant subspace. -/
theorem exists_hyperinvariant_of_isCompactOperator (K : X →L[ℂ] X) (hK : IsCompactOperator K)
    (hns : ∀ c : ℂ, K ≠ c • 1) :
    ∃ M : Submodule ℂ X, M ≠ ⊥ ∧ M ≠ ⊤ ∧ IsHyperinvariant K M := by
  by_cases hμ : ∃ μ ∈ spectrum ℂ K, μ ≠ 0
  · obtain ⟨μ, hμs, hμ0⟩ := hμ
    have hev : HasEigenvalue (K : End ℂ X) μ :=
      (IsCompactOperator.hasEigenvalue_iff_mem_spectrum hK hμ0).mpr hμs
    refine ⟨eigenspace (K : End ℂ X) μ, hev, ?_, isHyperinvariant_eigenspace K μ⟩
    intro htop
    apply hns μ
    ext x
    have hx : x ∈ eigenspace (K : End ℂ X) μ := htop ▸ Submodule.mem_top
    rw [mem_eigenspace_iff] at hx
    simpa using hx
  · push_neg at hμ
    have hq : spectralRadius ℂ K = 0 := by
      refine le_antisymm (iSup₂_le fun k hk => ?_) bot_le
      rw [quasispectrum_eq_spectrum_union_zero] at hk
      rcases hk with hk | hk
      · rw [hμ k hk]; simp
      · rw [Set.mem_singleton_iff.mp hk]; simp
    exact hilden K hK (by simpa using hns 0) hq

/-- A nonzero compact operator on an infinite-dimensional complex Banach space is not scalar. -/
lemma not_scalar_of_isCompactOperator (hX : ¬ FiniteDimensional ℂ X) {K : X →L[ℂ] X}
    (hK : IsCompactOperator K) (hK0 : K ≠ 0) : ∀ c : ℂ, K ≠ c • 1 := by
  rintro c rfl
  have hc : c ≠ 0 := by rintro rfl; exact hK0 (zero_smul ℂ _)
  have hid : IsCompactOperator ((c⁻¹ • c • (1 : X →L[ℂ] X) : X →L[ℂ] X)) := hK.smul c⁻¹
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at hid
  apply hX
  apply FiniteDimensional.of_isCompact_closedBall₀ ℂ one_pos
  have := hid.isCompact_closure_image_closedBall 1
  simpa [closure_closedBall] using this

/-- **Lomonosov's theorem** (invariant-subspace form). On an infinite-dimensional complex Banach
space, every operator commuting with a nonzero compact operator has a nontrivial closed invariant
subspace. -/
theorem lomonosov (hX : ¬ FiniteDimensional ℂ X) (T K : X →L[ℂ] X) (hK : IsCompactOperator K)
    (hK0 : K ≠ 0) (hTK : Commute T K) :
    ∃ M : Submodule ℂ X, M ≠ ⊥ ∧ M ≠ ⊤ ∧ IsClosed (M : Set X) ∧ ∀ x ∈ M, T x ∈ M := by
  obtain ⟨M, h1, h2, h3, h4⟩ :=
    exists_hyperinvariant_of_isCompactOperator K hK (not_scalar_of_isCompactOperator hX hK hK0)
  exact ⟨M, h1, h2, h3, h4 T hTK⟩

/-- **Aronszajn–Smith.** On an infinite-dimensional complex Banach space every compact operator has
a nontrivial closed invariant subspace. -/
theorem aronszajn_smith (hX : ¬ FiniteDimensional ℂ X) (T : X →L[ℂ] X)
    (hT : IsCompactOperator T) :
    ∃ M : Submodule ℂ X, M ≠ ⊥ ∧ M ≠ ⊤ ∧ IsClosed (M : Set X) ∧ ∀ x ∈ M, T x ∈ M := by
  by_cases hT0 : T = 0
  · subst hT0
    have : Nontrivial X := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact hX inferInstance
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    refine ⟨ℂ ∙ x, ?_, ?_, Submodule.isClosed_of_finiteDimensional _, fun y _ => by simp⟩
    · simpa using hx
    · intro htop
      apply hX
      have : FiniteDimensional ℂ (⊤ : Submodule ℂ X) := htop ▸ inferInstance
      exact Module.Finite.equiv (LinearEquiv.ofTop ⊤ rfl)
  · exact lomonosov hX T T hT hT0 (Commute.refl T)

end MathFormal.Subspace
