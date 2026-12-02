import MathFormal.Subspace.Hilden
import MathFormal.Subspace.XmumBrouwer.Brouwer

/-!
# Schauder's fixed point theorem and Lomonosov's hyperinvariant subspace theorem

* `schauder`: a continuous self-map of a nonempty closed convex subset `C` of a real normed space,
  with image inside a compact set, has a fixed point. The proof is the Schauder projection onto a
  finite `ε`-net, Brouwer's theorem on the standard simplex, and a compactness limit.
* `lomonosov_lemma`: if a linear space `𝒜` of operators on a complex Banach space is transitive
  (every nonzero vector has a dense orbit) and `K ≠ 0` is compact, then some `A ∈ 𝒜` has
  `A (K x) = x` for a vector `x ≠ 0`.
* `lomonosov_hyperinvariant`: **Lomonosov's theorem.** An operator `T` that is not a scalar
  multiple of the identity and commutes with a nonzero compact operator has a nontrivial closed
  hyperinvariant subspace.

Brouwer's theorem is `_root_.Brouwer` from the vendored Scarf-based formalization
(`MathFormal/Subspace/XmumBrouwer`, github.com/math-xmum/Brouwer, MIT; Lyu–Li arXiv:2607.05987).
-/

open Filter Topology Metric Module End Set
open Gametheory (finiteSimplex)

namespace MathFormal.Subspace

section Weighted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weights `max 0 (ε - dist (v i) p)`, normalised, average `v` to within `ε` of `p`. -/
lemma dist_weighted_sum_le {ι : Type*} (t : Finset ι) (v : ι → E) (p : E) (ε : ℝ)
    (hS : 0 < ∑ i ∈ t, max 0 (ε - dist (v i) p)) :
    dist (∑ i ∈ t, (max 0 (ε - dist (v i) p) / ∑ k ∈ t, max 0 (ε - dist (v k) p)) • v i) p
      ≤ ε := by
  set S := ∑ k ∈ t, max 0 (ε - dist (v k) p) with hSdef
  set w : ι → ℝ := fun i => max 0 (ε - dist (v i) p) / S with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => div_nonneg (le_max_left _ _) hS.le
  have hw1 : ∑ i ∈ t, w i = 1 := by
    rw [hw, ← Finset.sum_div, div_self hS.ne']
  have hrw : ∑ i ∈ t, w i • v i - p = ∑ i ∈ t, w i • (v i - p) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
  rw [dist_eq_norm, hrw]
  calc ‖∑ i ∈ t, w i • (v i - p)‖ ≤ ∑ i ∈ t, ‖w i • (v i - p)‖ := norm_sum_le _ _
    _ = ∑ i ∈ t, w i * dist (v i) p := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (hw0 i), dist_eq_norm]
    _ ≤ ∑ i ∈ t, w i * ε := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hd : dist (v i) p ≤ ε
        · exact mul_le_mul_of_nonneg_left hd (hw0 i)
        · have : w i = 0 := by
            simp only [hw]
            rw [max_eq_left (by linarith [not_le.mp hd]), zero_div]
          rw [this, zero_mul, zero_mul]
    _ = ε := by rw [← Finset.sum_mul, hw1, one_mul]

end Weighted

section Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Approximate fixed points: for every `ε > 0` some `x ∈ C` has `dist (f x) x ≤ ε`. -/
lemma schauder_approx {C W : Set E} (hC : Convex ℝ C) (hCne : C.Nonempty) (hW : IsCompact W)
    (f : E → E) (hf : ContinuousOn f C) (hfC : MapsTo f C C) (hfW : MapsTo f C W)
    {ε : ℝ} (hε : 0 < ε) : ∃ x ∈ C, dist (f x) x ≤ ε := by
  have htb : TotallyBounded (f '' C) := hW.totallyBounded.subset (image_subset_iff.mpr hfW)
  obtain ⟨t, htS, htfin, hcov⟩ := finite_approx_of_totallyBounded htb ε hε
  obtain ⟨m, y, -, hy⟩ := htfin.fin_param
  have hyC : ∀ j, y j ∈ C := by
    intro j
    have : y j ∈ t := hy ▸ mem_range_self j
    obtain ⟨z, hz, hzy⟩ := htS this
    exact hzy ▸ hfC hz
  have hcov' : ∀ z ∈ f '' C, ∃ j, dist z (y j) < ε := by
    intro z hz
    obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp (hcov hz)
    rw [← hy] at hu
    obtain ⟨j, rfl⟩ := hu
    exact ⟨j, hzu⟩
  have hm : 0 < m := by
    obtain ⟨x, hx⟩ := hCne
    obtain ⟨j, -⟩ := hcov' _ ⟨x, hx, rfl⟩
    exact Fin.pos j
  set N : ℕ+ := ⟨m, hm⟩
  let y' : Fin N → E := y
  -- weights
  let μ : Fin N → E → ℝ := fun j z => max 0 (ε - dist (y' j) z)
  have hμc : ∀ j, Continuous (μ j) := fun j =>
    continuous_const.max (continuous_const.sub (continuous_const.dist continuous_id))
  have hμpos : ∀ z ∈ f '' C, 0 < ∑ j, μ j z := by
    intro z hz
    obtain ⟨j, hj⟩ := hcov' z hz
    have hj' : 0 < μ j z := by
      simp only [μ, y']
      rw [dist_comm] at hj
      exact lt_max_of_lt_right (by linarith)
    exact lt_of_lt_of_le hj'
      (Finset.single_le_sum (f := fun j => μ j z) (fun j _ => le_max_left _ _) (Finset.mem_univ j))
  -- the affine map from the simplex
  let emb : finiteSimplex ℝ (Fin N) → E := fun c => ∑ j, c.1 j • y' j
  have hembC : ∀ c, emb c ∈ C := fun c =>
    hC.sum_mem (fun j _ => c.2.1 j) c.2.2 (fun j _ => hyC j)
  have hembc : Continuous emb :=
    continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_subtype_val).smul continuous_const
  have hfe : Continuous fun c => f (emb c) := hf.comp_continuous hembc hembC
  have hden : ∀ c, 0 < ∑ j, μ j (f (emb c)) := fun c => hμpos _ ⟨emb c, hembC c, rfl⟩
  let g : finiteSimplex ℝ (Fin N) → finiteSimplex ℝ (Fin N) := fun c =>
    ⟨fun j => μ j (f (emb c)) / ∑ k, μ k (f (emb c)),
      fun j => div_nonneg (le_max_left _ _) (hden c).le,
      by rw [← Finset.sum_div, div_self (hden c).ne']⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    exact ((hμc j).comp hfe).div
      (continuous_finsetSum _ fun k _ => (hμc k).comp hfe) fun c => (hden c).ne'
  obtain ⟨c, hc⟩ := Brouwer g hg
  refine ⟨emb c, hembC c, ?_⟩
  have hcj : ∀ j, c.1 j = μ j (f (emb c)) / ∑ k, μ k (f (emb c)) := fun j =>
    (congrFun (congrArg Subtype.val hc) j).symm
  have key := dist_weighted_sum_le (Finset.univ : Finset (Fin N)) y' (f (emb c)) ε
    (by simpa [μ, dist_comm] using hden c)
  have hx : emb c = ∑ j, (max 0 (ε - dist (y' j) (f (emb c))) /
      ∑ k, max 0 (ε - dist (y' k) (f (emb c)))) • y' j := by
    simp only [emb]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcj j]
  rw [dist_comm]
  nth_rewrite 1 [hx]
  exact key

/-- **Schauder's fixed point theorem.** A continuous map of a nonempty closed convex set `C` of a
real normed space into itself, whose image lies in a compact set `W`, has a fixed point. -/
theorem schauder {C W : Set E} (hC : Convex ℝ C) (hCc : IsClosed C) (hCne : C.Nonempty)
    (hW : IsCompact W) (f : E → E) (hf : ContinuousOn f C) (hfC : MapsTo f C C)
    (hfW : MapsTo f C W) : ∃ x ∈ C, f x = x := by
  choose x hxC hxd using fun k : ℕ =>
    schauder_approx hC hCne hW f hf hfC hfW (Nat.one_div_pos_of_nat (n := k))
  obtain ⟨z, -, φ, hφ, hlim⟩ := hW.tendsto_subseq fun k => hfW (hxC k)
  have hd : Tendsto (fun k => dist (f (x (φ k))) (x (φ k))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => (hxd (φ k)).trans ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    gcongr
    exact hφ.id_le k
  have hxz : Tendsto (fun k => x (φ k)) atTop (𝓝 z) := hlim.congr_dist hd
  have hzC : z ∈ C := hCc.mem_of_tendsto hxz (Eventually.of_forall fun k => hxC (φ k))
  have hfz : Tendsto (fun k => f (x (φ k))) atTop (𝓝 (f z)) :=
    (hf z hzC).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hxz, Eventually.of_forall fun k => hxC (φ k)⟩)
  exact ⟨z, hzC, tendsto_nhds_unique hfz hlim⟩

end Schauder

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

open Classical in
/-- **Lomonosov's lemma.** If a linear space `𝒜` of operators is transitive and `K ≠ 0` is
compact, then `A (K x) = x` for some `A ∈ 𝒜` and some `x ≠ 0`. -/
theorem lomonosov_lemma (𝒜 : Submodule ℂ (X →L[ℂ] X))
    (htr : ∀ y : X, y ≠ 0 → ∀ x : X, ∀ ε > 0, ∃ A ∈ 𝒜, dist (A y) x < ε)
    (K : X →L[ℂ] X) (hK : IsCompactOperator K) (hK0 : K ≠ 0) :
    ∃ A ∈ 𝒜, ∃ x : X, x ≠ 0 ∧ A (K x) = x := by
  -- the ball `B = closedBall x₀ r`, as in `hilden`
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, K x₀ ≠ 0 := by
    by_contra h
    push Not at h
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
  -- finite cover of `S` by `{y | dist (A y) x₀ < r}`, `A ∈ 𝒜`
  let ι := {A : X →L[ℂ] X // A ∈ 𝒜}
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
    obtain ⟨A, hA, hAd⟩ := htr y hy0 x₀ r hrpos
    exact mem_iUnion.mpr ⟨⟨A, hA⟩, hAd⟩
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover U hU hcover
  -- the Lomonosov map `Ψ`
  let φ : ι → X → ℝ := fun i y => max 0 (r - dist (i.1 y) x₀)
  have hφc : ∀ i, Continuous (φ i) := fun i =>
    continuous_const.max (continuous_const.sub (i.1.continuous.dist continuous_const))
  have hφpos : ∀ y ∈ S, 0 < ∑ i ∈ t, φ i y := by
    intro y hy
    obtain ⟨i, hi, hiU⟩ := mem_iUnion₂.mp (ht hy)
    have : 0 < φ i y := lt_max_of_lt_right (by simp only [U, mem_ofPred_eq] at hiU; linarith)
    exact lt_of_lt_of_le this
      (Finset.single_le_sum (f := fun i => φ i y) (fun i _ => le_max_left _ _) hi)
  have hKS : ∀ x ∈ B, K x ∈ S := fun x hx => subset_closure ⟨x, hx, rfl⟩
  let w : ι → X → ℝ := fun i x => φ i (K x) / ∑ k ∈ t, φ k (K x)
  let Ψ : X → X := fun x => ∑ i ∈ t, w i x • i.1 (K x)
  have hΨc : ContinuousOn Ψ B := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine ContinuousOn.smul (f := fun x => w i x) (g := fun x => i.1 (K x)) ?_
      (i.1.continuous.comp K.continuous).continuousOn
    exact ((hφc i).comp K.continuous).continuousOn.div
      (continuous_finsetSum _ fun k _ => (hφc k).comp K.continuous).continuousOn
      fun x hx => (hφpos _ (hKS x hx)).ne'
  have hΨB : MapsTo Ψ B B := by
    intro x hx
    exact mem_closedBall.mpr
      (dist_weighted_sum_le t (fun i => i.1 (K x)) x₀ r (hφpos _ (hKS x hx)))
  -- `Ψ B` lies in a compact set
  let F : (ι → ℝ) × X → X := fun p => ∑ i ∈ t, p.1 i • i.1 p.2
  have hFc : Continuous F :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul (i.1.continuous.comp continuous_snd)
  let W := F '' ((Set.pi univ fun _ => Icc (0 : ℝ) 1) ×ˢ S)
  have hW : IsCompact W :=
    ((isCompact_univ_pi fun _ => isCompact_Icc).prod hS).image hFc
  have hΨW : MapsTo Ψ B W := by
    intro x hx
    refine ⟨(fun i => if i ∈ t then w i x else 0, K x), ⟨?_, hKS x hx⟩, ?_⟩
    · intro i _
      by_cases hi : i ∈ t
      · simp only [hi, ite_true]
        have hpos := hφpos _ (hKS x hx)
        exact ⟨div_nonneg (le_max_left _ _) hpos.le,
          div_le_one_of_le₀ (Finset.single_le_sum (f := fun k => φ k (K x))
            (fun k _ => le_max_left _ _) hi) hpos.le⟩
      · simp [hi]
    · exact Finset.sum_congr rfl fun i hi => by simp only [hi, ite_true]
  -- Schauder
  obtain ⟨x, hxB, hfix⟩ :=
    schauder (convex_closedBall x₀ r) isClosed_closedBall ⟨x₀, mem_closedBall_self hrpos.le⟩
      hW Ψ hΨc hΨB hΨW
  refine ⟨∑ i ∈ t, ((w i x : ℝ) : ℂ) • i.1,
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ i.2, x, ?_, ?_⟩
  · rintro rfl
    have h1 : dist (0 : X) x₀ ≤ r := mem_closedBall.mp hxB
    rw [dist_zero_left] at h1
    linarith
  · rw [ContinuousLinearMap.sum_apply]
    conv_rhs => rw [← hfix]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.smul_apply]
    rfl

/-- The commutant `{A | A commutes with T}` as a linear space of operators. -/
def commutant (T : X →L[ℂ] X) : Submodule ℂ (X →L[ℂ] X) where
  carrier := {A | Commute A T}
  add_mem' := fun ha hb => Commute.add_left ha hb
  zero_mem' := Commute.zero_left T
  smul_mem' := fun c _ ha => Commute.smul_left ha c

/-- Eigenspaces of a compact operator for the eigenvalue `1` are finite-dimensional. -/
lemma finiteDimensional_eigenspace_one (C : X →L[ℂ] X) (hC : IsCompactOperator C) :
    FiniteDimensional ℂ (eigenspace (C : End ℂ X) 1) := by
  set E := eigenspace (C : End ℂ X) 1
  have hclosed : IsClosed (E : Set X) := (isHyperinvariant_eigenspace C 1).1
  apply FiniteDimensional.of_isCompact_closedBall₀ ℂ one_pos
  have himg : ((↑) : E → X) '' closedBall 0 1 = (E : Set X) ∩ closedBall 0 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, by simpa using hy⟩
    · rintro ⟨hx, hx1⟩
      exact ⟨⟨x, hx⟩, by simpa using hx1, rfl⟩
  have hcpt : IsCompact (((↑) : E → X) '' closedBall 0 1) := by
    refine (hC.isCompact_closure_image_closedBall 1).of_isClosed_subset ?_ ?_
    · rw [himg]
      exact hclosed.inter isClosed_closedBall
    · rw [himg]
      rintro x ⟨hx, hx1⟩
      apply subset_closure
      refine ⟨x, hx1, ?_⟩
      have := mem_eigenspace_iff.mp hx
      simpa using this
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr hcpt

/-- **Lomonosov's theorem** (hyperinvariant form, 1973). If `T` is not a scalar multiple of the
identity and commutes with a nonzero compact operator, then `T` has a nontrivial closed
hyperinvariant subspace. -/
theorem lomonosov_hyperinvariant (T K : X →L[ℂ] X) (hK : IsCompactOperator K) (hK0 : K ≠ 0)
    (hTK : Commute T K) (hns : ∀ c : ℂ, T ≠ c • 1) :
    ∃ M : Submodule ℂ X, M ≠ ⊥ ∧ M ≠ ⊤ ∧ IsHyperinvariant T M := by
  by_contra hcon
  push Not at hcon
  -- the commutant of `T` is transitive
  have htr : ∀ y : X, y ≠ 0 → ∀ x : X, ∀ ε > 0, ∃ A ∈ commutant T, dist (A y) x < ε := by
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
  obtain ⟨A, hA, x, hx0, hAx⟩ := lomonosov_lemma (commutant T) htr K hK hK0
  -- `C = A K` is compact, commutes with `T`, and fixes `x`
  set C : X →L[ℂ] X := A * K
  have hC : IsCompactOperator C := hK.clm_comp A
  have hCT : Commute C T := Commute.mul_left hA hTK.symm
  set E := eigenspace (C : End ℂ X) 1
  have hxE : x ∈ E := by
    rw [mem_eigenspace_iff, one_smul]
    exact hAx
  haveI : FiniteDimensional ℂ E := finiteDimensional_eigenspace_one C hC
  haveI : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr
    ((Submodule.ne_bot_iff E).mpr ⟨x, hxE, hx0⟩)
  have hTE : ∀ v ∈ E, (T : End ℂ X) v ∈ E := (isHyperinvariant_eigenspace C 1).2 T hCT.symm
  -- `T` has an eigenvector in the finite-dimensional space `E`
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((T : End ℂ X).restrict hTE)
  obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
  have hTv : T v = μ • (v : X) := by
    have := congrArg Subtype.val (mem_eigenspace_iff.mp hv)
    simpa using this
  apply hcon (eigenspace (T : End ℂ X) μ)
  · exact (Submodule.ne_bot_iff _).mpr ⟨v, mem_eigenspace_iff.mpr hTv,
      fun h => hv0 (Subtype.ext h)⟩
  · intro htop
    apply hns μ
    ext y
    have hy : y ∈ eigenspace (T : End ℂ X) μ := htop ▸ Submodule.mem_top
    rw [mem_eigenspace_iff] at hy
    simpa using hy
  · exact isHyperinvariant_eigenspace T μ

end MathFormal.Subspace
