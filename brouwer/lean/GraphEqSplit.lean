import GraphEqSpec

/-!
# Equality in the split trace inequality (Proposition `prop:eqmain`)

Theorem `thm:main` (formalized as `Brouwer.Split.theoremA`) says
`tr (Q (L - N I)) ≤ E` for every centered projection `Q`, where `L = splitLap A` is the split
Laplacian with clique `κ` (`N = |κ|`), cross weights `A ∈ [0,1]^{κ × σ}` and `E = wt A`.
Equivalently `∑_i (λ_i(L) - N)₊ ≤ E`.

* `eqmain`: the bound is attained by some centered projection iff `A` is `0/1` with nested
  rows (`∀ i i', A_i ≤ A_i' ∨ A_i' ≤ A_i` entrywise), i.e. the split graph is a threshold graph.
* `eqmain_eig`: the same in the paper's form, `∑_v (λ_v - N)₊ = E` iff `A` is `0/1` with nested
  rows.

The proof follows the paper, but avoids the complement for sufficiency: a nested `0/1` matrix
is the adjacency of a chain of length `N - 1` or `N` (`exists_chain_GK`), whose projection
attains the bound. Necessity uses `λ_t ≥ N` for `t < N - 1` and `λ_t ≤ N` for `t ≥ N`
(Courant–Fischer on the spaces `{(u,0) : ∑ u = 0}` and `{(0,z)}`, `finrank_le_card_ge`),
the integrality of the rank of `Q`, weighted Brouwer at `k = N - 1, N`, and Corollary `cor:eq`.
-/

open Finset Matrix

namespace Brouwer.Weighted

/-- **Nested neighbourhoods**: in the graph of a chain, for any two vertices `x, y`,
`N(x) \ {y} ⊆ N(y)` or `N(y) \ {x} ⊆ N(x)`. -/
theorem IsChain.nested {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {S : Finset V}
    {G : V → V → Prop} (hG : IsChain k S G) :
    ∀ x y, (∀ z, z ≠ y → G x z → G y z) ∨ (∀ z, z ≠ x → G y z → G x z) := by
  induction hG with
  | zero S => intro x y; exact Or.inl fun z _ h => h.elim
  | @succ k S T G v hvS hne hTS hG ih =>
    intro x y
    have hGmem := hG.mem
    have hTS' : ∀ a ∈ T, a ∈ S ∧ a ≠ v := fun a ha => by
      have := hTS ha; rw [mem_erase] at this; exact ⟨this.2, this.1⟩
    have hiso : ∀ a, a ∉ S → ∀ z, ¬ (star v S a z ∨ G a z) := by
      intro a ha z h
      rcases h with (⟨h1, -⟩ | ⟨-, ha', -⟩) | hg
      · exact ha (h1 ▸ hvS)
      · exact ha ha'
      · exact ha (hTS' a (hGmem a z hg).1).1
    by_cases hxv : x = v
    · right
      intro z hz h
      rcases h with (⟨-, hzS, hzv⟩ | ⟨h1, -⟩) | hg
      · exact Or.inl (Or.inl ⟨hxv, hzS, hzv⟩)
      · exact absurd (h1.trans hxv.symm) hz
      · have := hTS' z (hGmem y z hg).2.1
        exact Or.inl (Or.inl ⟨hxv, this.1, this.2⟩)
    by_cases hyv : y = v
    · left
      intro z hz h
      rcases h with (⟨-, hzS, hzv⟩ | ⟨h1, -⟩) | hg
      · exact Or.inl (Or.inl ⟨hyv, hzS, hzv⟩)
      · exact absurd (h1.trans hyv.symm) hz
      · have := hTS' z (hGmem x z hg).2.1
        exact Or.inl (Or.inl ⟨hyv, this.1, this.2⟩)
    by_cases hxS : x ∈ S
    · by_cases hyS : y ∈ S
      · rcases ih x y with h | h
        · left
          intro z hz hxz
          rcases hxz with (⟨hx, -⟩ | ⟨hz', -, -⟩) | hg
          · exact absurd hx hxv
          · exact Or.inl (Or.inr ⟨hz', hyS, hyv⟩)
          · exact Or.inr (h z hz hg)
        · right
          intro z hz hyz
          rcases hyz with (⟨hy, -⟩ | ⟨hz', -, -⟩) | hg
          · exact absurd hy hyv
          · exact Or.inl (Or.inr ⟨hz', hxS, hxv⟩)
          · exact Or.inr (h z hz hg)
      · right
        intro z _ hyz
        exact absurd hyz (hiso y hyS z)
    · left
      intro z _ hxz
      exact absurd hxz (hiso x hxS z)

end Brouwer.Weighted

namespace Brouwer.Split

open Brouwer.Riccati Brouwer.Weighted

/-! ### Eigenvalue counting -/

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `q_Y(x) ≥ c ‖x‖²` on the image of an injective linear map from `E`, then at least
`dim E` eigenvalues of `Y` are `≥ c`. -/
theorem finrank_le_card_ge {U : Matrix ι ι ℝ} (hUU' : U * Uᵀ = 1) {lam : ι → ℝ} (c : ℝ)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (g : E →ₗ[ℝ] (ι → ℝ)) (hg : Function.Injective g)
    (hW : ∀ x, c * (g x ⬝ᵥ g x) ≤ g x ⬝ᵥ ((U * diagonal lam * Uᵀ) *ᵥ g x)) :
    Module.finrank ℝ E ≤ #(univ.filter fun k => c ≤ lam k) := by
  set S := univ.filter fun k => c ≤ lam k with hS
  let F : E →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun x k => (Uᵀ *ᵥ g x) k
      map_add' := by intro x y; ext k; simp [mulVec_add]
      map_smul' := by intro r x; ext k; simp [mulVec_smul] }
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have hgx : g x ≠ 0 := fun h => hne (hg (h.trans (map_zero g).symm))
    have hy0 : Uᵀ *ᵥ g x ≠ 0 := fun h => hgx (eq_zero_of_transpose_mulVec hUU' h)
    have hzero : ∀ k ∈ S, (Uᵀ *ᵥ g x) k = 0 := fun k hk => congrFun hx ⟨k, hk⟩
    have hle := hW x
    rw [dot_spectral, dot_self_eq hUU', Finset.mul_sum] at hle
    obtain ⟨k0, hk0⟩ : ∃ k, (Uᵀ *ᵥ g x) k ≠ 0 := by
      by_contra h
      push_neg at h
      exact hy0 (funext h)
    have hlt : ∑ k, lam k * (Uᵀ *ᵥ g x) k ^ 2 < ∑ k, c * (Uᵀ *ᵥ g x) k ^ 2 := by
      apply Finset.sum_lt_sum
      · intro k _
        by_cases hk : k ∈ S
        · rw [hzero k hk]; simp
        · have : lam k < c := by simpa [hS] using hk
          exact mul_le_mul_of_nonneg_right this.le (sq_nonneg _)
      · refine ⟨k0, mem_univ _, ?_⟩
        have hk0S : k0 ∉ S := fun h => hk0 (hzero k0 h)
        have : lam k0 < c := by simpa [hS] using hk0S
        exact mul_lt_mul_of_pos_right this (by positivity)
    linarith
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

/-- Counting eigenvalues: `#{v : p (λ_v)} = #{i : p (eigenvalues₀ i)}`. -/
lemma count_eig {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (p : ℝ → Prop) [DecidablePred p] :
    #(univ.filter fun v => p (hA.eigenvalues v)) =
      #(univ.filter fun i : Fin (Fintype.card ι) => p (hA.eigenvalues₀ i)) := by
  refine Finset.card_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm fun v => ?_
  simp only [mem_filter, mem_univ, true_and]
  rfl

lemma eig_ge_of_count {n : ℕ} (ev : Fin n → ℝ) (hanti : Antitone ev) (c : ℝ) (p : ℕ)
    (hp : p ≤ #(univ.filter fun i => c ≤ ev i)) (i : Fin n) (hi : i.val < p) : c ≤ ev i := by
  by_contra hlt
  push_neg at hlt
  have hsub : univ.filter (fun j => c ≤ ev j) ⊆ lowSet n i.val := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    simp only [lowSet, mem_filter, mem_univ, true_and]
    by_contra hji
    push_neg at hji
    have := hanti (Fin.le_iff_val_le_val.2 hji)
    linarith
  have := card_le_card hsub
  rw [card_lowSet i.isLt.le] at this
  omega

lemma eig_le_of_count {n : ℕ} (ev : Fin n → ℝ) (hanti : Antitone ev) (c : ℝ) (q : ℕ)
    (hq : q ≤ #(univ.filter fun i => ev i ≤ c)) (i : Fin n) (hi : n ≤ i.val + q) : ev i ≤ c := by
  by_contra hlt
  push_neg at hlt
  have hsub : univ.filter (fun j => ev j ≤ c) ⊆ (lowSet n (i.val + 1))ᶜ := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    simp only [lowSet, mem_compl, mem_filter, mem_univ, true_and, not_lt]
    by_contra hji
    push_neg at hji
    have := hanti (Fin.le_iff_val_le_val.2 (by omega : j.val ≤ i.val))
    linarith
  have := card_le_card hsub
  rw [card_compl, Fintype.card_fin, card_lowSet (by omega : i.val + 1 ≤ n)] at this
  omega

/-- The trace of a real orthogonal projection is a natural number `≤ n`. -/
lemma trace_proj_nat {Q : Matrix ι ι ℝ} (hQs : Qᵀ = Q) (hQi : Q * Q = Q) :
    ∃ r : ℕ, Q.trace = r ∧ r ≤ Fintype.card ι := by
  have hH : Q.IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial, hQs]
  obtain ⟨hUU, hUU', hQ'⟩ := spectral_real hH
  set U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  set ev := hH.eigenvalues
  have hD : Uᵀ * Q * U = diagonal ev := by
    rw [hQ']
    simp only [Matrix.mul_assoc]
    rw [hUU, Matrix.mul_one, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hDD : diagonal ev * diagonal ev = diagonal ev := by
    rw [← hD]
    calc Uᵀ * Q * U * (Uᵀ * Q * U) = Uᵀ * Q * (U * Uᵀ) * Q * U := by
          simp only [Matrix.mul_assoc]
      _ = Uᵀ * Q * U := by rw [hUU', Matrix.mul_one, Matrix.mul_assoc Uᵀ Q Q, hQi]
  have h01 : ∀ i, ev i = 0 ∨ ev i = 1 := by
    intro i
    have := congrFun (congrFun hDD i) i
    rw [diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at this
    have h : ev i * (ev i - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have htr : Q.trace = ∑ i, ev i := by
    rw [hQ', trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, trace_diagonal]
  refine ⟨#(univ.filter fun i => ev i = 1), ?_, ?_⟩
  · rw [htr, ← sum_boole]
    refine sum_congr rfl fun i _ => ?_
    rcases h01 i with h | h
    · rw [h, if_neg (by norm_num)]
    · rw [h, if_pos rfl]
  · exact (card_filter_le _ _).trans_eq card_univ

end Count

/-! ### Sums of sorted eigenvalues -/

lemma sum_castLE_eq_lowSet {n : ℕ} (f : Fin n → ℝ) :
    ∀ t (h : t ≤ n), ∑ i : Fin t, f (Fin.castLE h i) = ∑ r ∈ lowSet n t, f r := by
  intro t
  induction t with
  | zero => intro h; simp [lowSet]
  | succ t ih =>
    intro h
    rw [sum_castLE_succ, ih, lowSet_succ (by omega : t < n), sum_insert (notMem_lowSet _)]
    ring

lemma sum_lowSet_ge {n : ℕ} (f : Fin n → ℝ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) (c : ℝ)
    (h : ∀ i : Fin n, a ≤ i.val → i.val < b → c ≤ f i) :
    ∑ r ∈ lowSet n a, f r + (b - a : ℕ) * c ≤ ∑ r ∈ lowSet n b, f r := by
  rw [← sum_sdiff (lowSet_mono hab)]
  have hcard : #(lowSet n b \ lowSet n a) = b - a := by
    rw [card_sdiff_of_subset (lowSet_mono hab), card_lowSet hb, card_lowSet (hab.trans hb)]
  have : (b - a : ℕ) * c ≤ ∑ r ∈ lowSet n b \ lowSet n a, f r := by
    rw [← hcard, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun r hr => ?_
    simp only [lowSet, mem_sdiff, mem_filter, mem_univ, true_and, not_lt] at hr
    exact h r hr.2 hr.1
  linarith

lemma sum_lowSet_le {n : ℕ} (f : Fin n → ℝ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) (c : ℝ)
    (h : ∀ i : Fin n, a ≤ i.val → i.val < b → f i ≤ c) :
    ∑ r ∈ lowSet n b, f r ≤ ∑ r ∈ lowSet n a, f r + (b - a : ℕ) * c := by
  have := sum_lowSet_ge (fun r => -f r) hab hb (-c) (fun i h1 h2 => by linarith [h i h1 h2])
  simp only [sum_neg_distrib] at this
  linarith

/-! ### The split weight matrix -/

variable {κ σ : Type*} [Fintype κ] [Fintype σ] [DecidableEq κ] [DecidableEq σ]

/-- The weight matrix of the split graph: `1` inside the clique, `A` across, `0` inside `σ`. -/
def Wsp (A : Matrix κ σ ℝ) : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ :=
  fromBlocks (Matrix.of fun i i' => if i = i' then 0 else 1) A Aᵀ 0

lemma Wsp_isWeight {A : Matrix κ σ ℝ} (hA : Weights A) : IsWeight (Wsp A) where
  symm := by
    intro u v
    rcases u with i | j <;> rcases v with i' | j' <;>
      simp only [Wsp, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, of_apply, transpose_apply, Matrix.zero_apply]
    by_cases h : i = i'
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  diag := by
    intro v; rcases v with i | j <;> simp [Wsp]
  nonneg := by
    intro u v
    rcases u with i | j <;> rcases v with i' | j' <;>
      simp only [Wsp, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, of_apply, transpose_apply, Matrix.zero_apply]
    · split_ifs <;> norm_num
    · exact hA.nonneg _ _
    · exact hA.nonneg _ _
    · exact le_rfl
  le_one := by
    intro u v
    rcases u with i | j <;> rcases v with i' | j' <;>
      simp only [Wsp, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, of_apply, transpose_apply, Matrix.zero_apply]
    · split_ifs <;> norm_num
    · exact hA.le_one _ _
    · exact hA.le_one _ _
    · norm_num

lemma sum_ne_one (i : κ) : ∑ i', (if i = i' then (0 : ℝ) else 1) = Nr κ - 1 := by
  have : ∀ i', (if i = i' then (0 : ℝ) else 1) = 1 - if i = i' then 1 else 0 := fun i' => by
    split_ifs <;> norm_num
  simp only [this, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sum_ite_eq,
    mem_univ, if_true, Nr]

lemma lap_Wsp (A : Matrix κ σ ℝ) : lap (Wsp A) = splitLap A := by
  have hdeg1 : ∀ i, deg (Wsp A) (Sum.inl i) = Nr κ - 1 + dK A i := by
    intro i
    simp only [deg, Fintype.sum_sum_type, Wsp, fromBlocks_apply₁₁, fromBlocks_apply₁₂, of_apply,
      sum_ne_one, dK]
  have hdeg2 : ∀ j, deg (Wsp A) (Sum.inr j) = dS A j := by
    intro j
    simp [deg, Fintype.sum_sum_type, Wsp, dS]
  ext u v
  rw [lap_apply]
  rcases u with i | j <;> rcases v with i' | j'
  · rw [hdeg1]
    by_cases h : i = i'
    · subst h; simp [splitLap, Wsp, Jm] <;> ring
    · simp [splitLap, Wsp, Jm, h]
  · simp [splitLap, Wsp]
  · simp [splitLap, Wsp]
  · rw [hdeg2]
    by_cases h : j = j'
    · subst h; simp [splitLap, Wsp]
    · simp [splitLap, Wsp, h]

lemma sum_Wsp (A : Matrix κ σ ℝ) :
    ∑ u, ∑ v, Wsp A u v = Nr κ * (Nr κ - 1) + 2 * wt A := by
  simp only [Fintype.sum_sum_type, Wsp, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, sum_ne_one, transpose_apply,
    Matrix.zero_apply, sum_const_zero, add_zero, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, wt]
  rw [Finset.sum_comm (f := fun j i => A i j)]
  simp only [Nr]
  ring

/-! ### Quadratic forms on the two blocks -/

lemma quad_inl (A : Matrix κ σ ℝ) (v : κ → ℝ) :
    Sum.elim v 0 ⬝ᵥ (splitLap A *ᵥ Sum.elim v 0) =
      Nr κ * (v ⬝ᵥ v) - (∑ i, v i) ^ 2 + ∑ i, dK A i * v i ^ 2 := by
  have h1 : (Nr κ • (1 : Matrix κ κ ℝ) - Jm κ + diagonal (dK A)) *ᵥ v =
      fun i => Nr κ * v i - ∑ l, v l + dK A i * v i := by
    funext i
    simp [Matrix.add_mulVec, Matrix.sub_mulVec, Jm_mulVec, mulVec_diagonal,
      Matrix.smul_mulVec] <;> ring
  simp only [splitLap, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero,
    add_zero, sumElim_dotProduct_sumElim, zero_dotProduct, h1]
  have e : ∀ i, v i * (Nr κ * v i - ∑ l, v l + dK A i * v i) =
      Nr κ * (v i * v i) - v i * ∑ l, v l + dK A i * v i ^ 2 := fun i => by ring
  simp only [dotProduct, e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

lemma quad_inr (A : Matrix κ σ ℝ) (z : σ → ℝ) :
    Sum.elim 0 z ⬝ᵥ (splitLap A *ᵥ Sum.elim 0 z) = ∑ j, dS A j * z j ^ 2 := by
  simp only [splitLap, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero,
    zero_add, sumElim_dotProduct_sumElim, zero_dotProduct]
  simp only [dotProduct, mulVec_diagonal]
  exact sum_congr rfl fun j _ => by ring

lemma dS_le {A : Matrix κ σ ℝ} (hA : Weights A) (j : σ) : dS A j ≤ Nr κ := by
  have : dS A j ≤ ∑ _i : κ, (1 : ℝ) := sum_le_sum fun i _ => hA.le_one i j
  simpa [Nr] using this

/-- The sum functional on `κ → ℝ`. -/
noncomputable def sumF (κ : Type*) [Fintype κ] : (κ → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun v => ∑ i, v i
    map_add' := by intro x y; simp [sum_add_distrib]
    map_smul' := by intro r x; simp [mul_sum] }

lemma finrank_ker_sumF [Nonempty κ] :
    Module.finrank ℝ (LinearMap.ker (sumF κ)) = Fintype.card κ - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (sumF κ)
  have hr : LinearMap.range (sumF κ) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro r
    obtain ⟨i0⟩ := ‹Nonempty κ›
    exact ⟨Pi.single i0 r, by simp [sumF]⟩
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h
  omega

/-- `v ↦ (v, 0)`. -/
noncomputable def extL (κ σ : Type*) : (κ → ℝ) →ₗ[ℝ] (κ ⊕ σ → ℝ) :=
  { toFun := fun v => Sum.elim v 0
    map_add' := by intro x y; ext (i | j) <;> simp
    map_smul' := by intro r x; ext (i | j) <;> simp }

/-- `z ↦ (0, z)`. -/
noncomputable def extR (κ σ : Type*) : (σ → ℝ) →ₗ[ℝ] (κ ⊕ σ → ℝ) :=
  { toFun := fun z => Sum.elim 0 z
    map_add' := by intro x y; ext (i | j) <;> simp
    map_smul' := by intro r x; ext (i | j) <;> simp }

lemma extL_injective : Function.Injective (extL κ σ) := by
  intro v w h
  funext i
  exact congrFun h (Sum.inl i)

lemma extR_injective : Function.Injective (extR κ σ) := by
  intro v w h
  funext j
  exact congrFun h (Sum.inr j)

/-- **Interlacing** (Lemma `lem:interlace`): `λ_t ≥ N` for `t < N - 1` and `λ_t ≤ N` for
`t ≥ N` (0-indexed `eigenvalues₀` of `L_W = splitLap A`). -/
theorem interlace [Nonempty κ] {A : Matrix κ σ ℝ} (hA : Weights A) :
    (∀ i : Fin (Fintype.card (κ ⊕ σ)), i.val + 1 < Fintype.card κ →
      Nr κ ≤ (lap_isHermitian (Wsp_isWeight hA)).eigenvalues₀ i) ∧
    (∀ i : Fin (Fintype.card (κ ⊕ σ)), Fintype.card κ ≤ i.val →
      (lap_isHermitian (Wsp_isWeight hA)).eigenvalues₀ i ≤ Nr κ) := by
  set hW := Wsp_isWeight hA
  set hL := lap_isHermitian hW
  obtain ⟨-, hUU', hspec⟩ := spectral_real hL
  set U : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ := (hL.eigenvectorUnitary : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ)
  have hLsp : U * diagonal hL.eigenvalues * Uᵀ = splitLap A := by rw [← hspec, lap_Wsp]
  constructor
  · -- `N - 1` eigenvalues `≥ N`
    have hcount := finrank_le_card_ge hUU' (lam := hL.eigenvalues) (Nr κ)
      ((extL κ σ).comp (LinearMap.ker (sumF κ)).subtype)
      (extL_injective.comp Subtype.val_injective) (fun x => by
        rw [hLsp]
        have hx : ∑ i, (x : κ → ℝ) i = 0 := LinearMap.mem_ker.1 x.2
        show Nr κ * (Sum.elim (x : κ → ℝ) 0 ⬝ᵥ Sum.elim (x : κ → ℝ) 0) ≤
          Sum.elim (x : κ → ℝ) 0 ⬝ᵥ (splitLap A *ᵥ Sum.elim (x : κ → ℝ) 0)
        rw [quad_inl, hx, sumElim_dotProduct_sumElim, dotProduct_zero, add_zero]
        have : 0 ≤ ∑ i, dK A i * (x : κ → ℝ) i ^ 2 :=
          sum_nonneg fun i _ => mul_nonneg (hA.dK_nonneg i) (sq_nonneg _)
        nlinarith)
    rw [finrank_ker_sumF, count_eig hL (fun t => Nr κ ≤ t)] at hcount
    intro i hi
    exact eig_ge_of_count _ hL.eigenvalues₀_antitone _ _ hcount i (by omega)
  · -- `M` eigenvalues `≤ N`
    have hneg : U * diagonal (-hL.eigenvalues) * Uᵀ = -splitLap A := by
      have hd : diagonal (-hL.eigenvalues) = -diagonal hL.eigenvalues := by
        rw [diagonal_neg]; rfl
      rw [hd, Matrix.mul_neg, Matrix.neg_mul, hLsp]
    have hcount := finrank_le_card_ge hUU' (lam := -hL.eigenvalues) (-Nr κ) (extR κ σ)
      extR_injective (fun z => by
        rw [hneg]
        show -Nr κ * (Sum.elim 0 z ⬝ᵥ Sum.elim 0 z) ≤
          Sum.elim 0 z ⬝ᵥ ((-splitLap A) *ᵥ Sum.elim 0 z)
        rw [Matrix.neg_mulVec, dotProduct_neg, quad_inr, sumElim_dotProduct_sumElim,
          zero_dotProduct, zero_add]
        have : ∑ j, dS A j * z j ^ 2 ≤ ∑ j, Nr κ * z j ^ 2 :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (dS_le hA j) (sq_nonneg _)
        have e : z ⬝ᵥ z = ∑ j, z j ^ 2 := by simp [dotProduct, sq]
        rw [← mul_sum] at this
        rw [e]
        linarith)
    have hc : #(univ.filter fun k => -Nr κ ≤ (-hL.eigenvalues) k) =
        #(univ.filter fun k => hL.eigenvalues k ≤ Nr κ) := by
      congr 1; ext k; simp
    rw [Module.finrank_fintype_fun_eq_card, hc, count_eig hL (fun t => t ≤ Nr κ)] at hcount
    intro i hi
    refine eig_le_of_count _ hL.eigenvalues₀_antitone _ _ hcount i ?_
    have : Fintype.card (κ ⊕ σ) = Fintype.card κ + Fintype.card σ := Fintype.card_sum
    omega

/-! ### Sufficiency: nested rows give a chain -/

/-- The split graph with clique `K ⊆ κ` and the cross edges `{A i j = 1, i ∈ K}`. -/
def GK (A : Matrix κ σ ℝ) (K : Finset κ) : κ ⊕ σ → κ ⊕ σ → Prop
  | .inl i, .inl i' => i ∈ K ∧ i' ∈ K ∧ i ≠ i'
  | .inl i, .inr j => i ∈ K ∧ A i j = 1
  | .inr j, .inl i => i ∈ K ∧ A i j = 1
  | .inr _, .inr _ => False

/-- The `1`-entries of row `i`. -/
noncomputable def row (A : Matrix κ σ ℝ) (i : κ) : Finset σ := univ.filter fun j => A i j = 1

lemma GK_succ {A : Matrix κ σ ℝ} {K : Finset κ} {v : κ} (hvK : v ∈ K)
    (hsub : ∀ i ∈ K, row A i ⊆ row A v) (a b : κ ⊕ σ) :
    GK A K a b ↔ Weighted.star (Sum.inl v) (K.disjSum (row A v)) a b ∨ GK A (K.erase v) a b := by
  rcases a with a | a <;> rcases b with b | b
  · show a ∈ K ∧ b ∈ K ∧ a ≠ b ↔
      (Sum.inl a = Sum.inl v ∧ Sum.inl b ∈ K.disjSum (row A v) ∧ (Sum.inl b : κ ⊕ σ) ≠ Sum.inl v ∨
        Sum.inl b = Sum.inl v ∧ Sum.inl a ∈ K.disjSum (row A v) ∧
          (Sum.inl a : κ ⊕ σ) ≠ Sum.inl v) ∨ (a ∈ K.erase v ∧ b ∈ K.erase v ∧ a ≠ b)
    simp only [Sum.inl.injEq, inl_mem_disjSum, mem_erase, ne_eq]
    constructor
    · rintro ⟨ha, hb, hab⟩
      by_cases hav : a = v
      · exact Or.inl (Or.inl ⟨hav, hb, fun h => hab (hav.trans h.symm)⟩)
      · by_cases hbv : b = v
        · exact Or.inl (Or.inr ⟨hbv, ha, hav⟩)
        · exact Or.inr ⟨⟨hav, ha⟩, ⟨hbv, hb⟩, hab⟩
    · rintro ((⟨hav, hb, hbv⟩ | ⟨hbv, ha, hav⟩) | ⟨⟨-, ha⟩, ⟨-, hb⟩, hab⟩)
      · exact ⟨hav ▸ hvK, hb, fun h => hbv (h ▸ hav)⟩
      · exact ⟨ha, hbv ▸ hvK, fun h => hav (h ▸ hbv)⟩
      · exact ⟨ha, hb, hab⟩
  · show a ∈ K ∧ A a b = 1 ↔
      (Sum.inl a = Sum.inl v ∧ Sum.inr b ∈ K.disjSum (row A v) ∧ (Sum.inr b : κ ⊕ σ) ≠ Sum.inl v ∨
        Sum.inr b = Sum.inl v ∧ Sum.inl a ∈ K.disjSum (row A v) ∧
          (Sum.inl a : κ ⊕ σ) ≠ Sum.inl v) ∨ (a ∈ K.erase v ∧ A a b = 1)
    constructor
    · rintro ⟨ha, hab⟩
      by_cases hav : a = v
      · subst hav
        refine Or.inl (Or.inl ⟨rfl, ?_, Sum.inr_ne_inl⟩)
        rw [inr_mem_disjSum]
        simp [row, hab]
      · exact Or.inr ⟨mem_erase.2 ⟨hav, ha⟩, hab⟩
    · rintro ((⟨h1, h2, -⟩ | ⟨h1, -, -⟩) | ⟨ha, hab⟩)
      · have hav := Sum.inl_injective h1
        subst hav
        rw [inr_mem_disjSum] at h2
        simp only [row, mem_filter, mem_univ, true_and] at h2
        exact ⟨hvK, h2⟩
      · exact absurd h1 Sum.inr_ne_inl
      · exact ⟨mem_of_mem_erase ha, hab⟩
  · show b ∈ K ∧ A b a = 1 ↔
      (Sum.inr a = Sum.inl v ∧ Sum.inl b ∈ K.disjSum (row A v) ∧ (Sum.inl b : κ ⊕ σ) ≠ Sum.inl v ∨
        Sum.inl b = Sum.inl v ∧ Sum.inr a ∈ K.disjSum (row A v) ∧
          (Sum.inr a : κ ⊕ σ) ≠ Sum.inl v) ∨ (b ∈ K.erase v ∧ A b a = 1)
    constructor
    · rintro ⟨hb, hba⟩
      by_cases hbv : b = v
      · subst hbv
        refine Or.inl (Or.inr ⟨rfl, ?_, Sum.inr_ne_inl⟩)
        rw [inr_mem_disjSum]
        simp [row, hba]
      · exact Or.inr ⟨mem_erase.2 ⟨hbv, hb⟩, hba⟩
    · rintro ((⟨h1, -, -⟩ | ⟨h1, h2, -⟩) | ⟨hb, hba⟩)
      · exact absurd h1 Sum.inr_ne_inl
      · have hbv := Sum.inl_injective h1
        subst hbv
        rw [inr_mem_disjSum] at h2
        simp only [row, mem_filter, mem_univ, true_and] at h2
        exact ⟨hvK, h2⟩
      · exact ⟨mem_of_mem_erase hb, hba⟩
  · show False ↔
      (Sum.inr a = Sum.inl v ∧ Sum.inr b ∈ K.disjSum (row A v) ∧ (Sum.inr b : κ ⊕ σ) ≠ Sum.inl v ∨
        Sum.inr b = Sum.inl v ∧ Sum.inr a ∈ K.disjSum (row A v) ∧
          (Sum.inr a : κ ⊕ σ) ≠ Sum.inl v) ∨ False
    constructor
    · intro h; exact h.elim
    · rintro ((⟨h1, -⟩ | ⟨h1, -⟩) | h)
      · exact absurd h1 Sum.inr_ne_inl
      · exact absurd h1 Sum.inr_ne_inl
      · exact h

/-- **Nested rows give a chain**: if the rows `{j : A i j = 1}` are nested, the split graph on
a clique `K` with `|K| = n + 1` is the graph of a chain of length `n` or `n + 1`. -/
theorem exists_chain_GK {A : Matrix κ σ ℝ}
    (hnest : ∀ i i', row A i ⊆ row A i' ∨ row A i' ⊆ row A i) :
    ∀ (n : ℕ) (K : Finset κ), #K = n + 1 → ∃ k, (k = n ∨ k = n + 1) ∧
      ∃ S : Finset (κ ⊕ σ), Weighted.IsChain k S (GK A K) ∧
        ∀ x ∈ S, (∃ i ∈ K, x = .inl i) ∨ ∃ j, x = .inr j ∧ ∃ i ∈ K, A i j = 1 := by
  intro n
  induction n with
  | zero =>
    intro K hK
    obtain ⟨i, rfl⟩ := card_eq_one.1 hK
    by_cases hr : (row A i).Nonempty
    · obtain ⟨j0, hj0⟩ := hr
      set S : Finset (κ ⊕ σ) := ({i} : Finset κ).disjSum (row A i) with hSdef
      have e : GK A {i} = fun a b => Weighted.star (.inl i) S a b ∨ (fun _ _ => False) a b := by
        funext a b
        apply propext
        rcases a with a | a <;> rcases b with b | b <;>
          simp [GK, Weighted.star, hSdef, row, mem_singleton] <;> aesop
      refine ⟨1, Or.inr rfl, S, ?_, ?_⟩
      · rw [e]
        refine Weighted.IsChain.succ (Sum.inl i) (by simp [hSdef]) ⟨Sum.inr j0, ?_⟩
          (empty_subset _) (Weighted.IsChain.zero ∅)
        simp only [mem_erase, ne_eq, reduceCtorEq, not_false_eq_true, true_and, hSdef,
          inr_mem_disjSum]
        exact hj0
      · intro x hx
        rcases x with a | j
        · left
          simp only [hSdef, inl_mem_disjSum, mem_singleton] at hx
          exact ⟨i, mem_singleton_self i, by rw [hx]⟩
        · right
          simp only [hSdef, inr_mem_disjSum, row, mem_filter, mem_univ, true_and] at hx
          exact ⟨j, rfl, i, mem_singleton_self i, hx⟩
    · refine ⟨0, Or.inl rfl, ∅, ?_, by simp⟩
      have hr' : ∀ j, A i j ≠ 1 := by
        intro j hj
        exact hr ⟨j, by simp [row, hj]⟩
      have e : GK A {i} = fun _ _ => False := by
        funext a b
        apply propext
        rcases a with a | a <;> rcases b with b | b <;> simp [GK, mem_singleton] <;> aesop
      rw [e]
      exact Weighted.IsChain.zero ∅
  | succ n ih =>
    intro K hK
    obtain ⟨v, hvK, hvmax⟩ := K.exists_max_image (fun i => #(row A i))
      (card_pos.1 (by omega))
    have hsub : ∀ i ∈ K, row A i ⊆ row A v := by
      intro i hi
      rcases hnest i v with h | h
      · exact h
      · have := eq_of_subset_of_card_le h (hvmax i hi)
        simp [this]
    have hK' : #(K.erase v) = n + 1 := by rw [card_erase_of_mem hvK, hK]; rfl
    obtain ⟨k', hk', S', hS', hS'mem⟩ := ih (K.erase v) hK'
    have e : GK A K = fun a b => Weighted.star (Sum.inl v) (K.disjSum (row A v)) a b ∨
        GK A (K.erase v) a b := by
      funext a b
      exact propext (GK_succ hvK hsub a b)
    refine ⟨k' + 1, by omega, K.disjSum (row A v), ?_, ?_⟩
    · rw [e]
      obtain ⟨i1, hi1⟩ : (K.erase v).Nonempty := card_pos.1 (by omega)
      have hi1' := mem_erase.1 hi1
      refine Weighted.IsChain.succ (Sum.inl v) (by simp [hvK]) ⟨Sum.inl i1, ?_⟩ ?_ hS'
      · rw [mem_erase, inl_mem_disjSum]
        exact ⟨fun h => hi1'.1 (Sum.inl_injective h), hi1'.2⟩
      · intro x hx
        rcases hS'mem x hx with ⟨i, hi, rfl⟩ | ⟨j, rfl, i, hi, hij⟩
        · have := mem_erase.1 hi
          rw [mem_erase, inl_mem_disjSum]
          exact ⟨fun h => this.1 (Sum.inl_injective h), this.2⟩
        · have hj : j ∈ row A v := hsub i (mem_of_mem_erase hi) (by simp [row, hij])
          rw [mem_erase, inr_mem_disjSum]
          exact ⟨Sum.inr_ne_inl, hj⟩
    · intro x hx
      rcases x with a | j
      · left
        rw [inl_mem_disjSum] at hx
        exact ⟨a, hx, rfl⟩
      · right
        rw [inr_mem_disjSum] at hx
        simp only [row, mem_filter, mem_univ, true_and] at hx
        exact ⟨j, rfl, v, hvK, hx⟩

/-! ### The main equivalence -/

lemma trace_shift {Q : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ} (L : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ) (c : ℝ) :
    (Q * (L - c • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ))).trace = (Q * L).trace - c * Q.trace := by
  rw [Matrix.mul_sub, trace_sub, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]

/-- **Proposition `prop:eqmain`** (projection form): equality in Theorem `thm:main`,
`tr (Q (L - N I)) = E` for some centered projection `Q`, holds iff `A` is `0/1` with nested rows
(the split graph is a threshold graph). -/
theorem eqmain [Nonempty κ] {A : Matrix κ σ ℝ} (hA : Weights A) :
    (∃ Q : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ, IsCenteredProj Q ∧
      (Q * (splitLap A - Nr κ • (1 : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ))).trace = wt A) ↔
    (∀ i j, A i j = 0 ∨ A i j = 1) ∧ ∀ i i', (∀ j, A i j ≤ A i' j) ∨ (∀ j, A i' j ≤ A i j) := by
  have hLW : splitLap A = lap (Wsp A) := (lap_Wsp A).symm
  have hNpos : 1 ≤ Fintype.card κ := Fintype.card_pos
  have hn : Fintype.card (κ ⊕ σ) = Fintype.card κ + Fintype.card σ := Fintype.card_sum
  have hNn : Fintype.card κ ≤ Fintype.card (κ ⊕ σ) := by omega
  have hN1n : Fintype.card κ - 1 ≤ Fintype.card (κ ⊕ σ) := by omega
  have hsumW : (∑ u, ∑ v, Wsp A u v) / 2 = Nr κ * (Nr κ - 1) / 2 + wt A := by
    rw [sum_Wsp]; ring
  have hN1cast : ((Fintype.card κ - 1 : ℕ) : ℝ) = Nr κ - 1 := by
    rw [Nat.cast_sub hNpos]; simp [Nr]
  have hNcast : ((Fintype.card κ : ℕ) : ℝ) = Nr κ := rfl
  constructor
  · -- necessity
    rintro ⟨Q, hQ, hQE⟩
    rw [hLW, trace_shift] at hQE
    obtain ⟨r, hr, hrn⟩ := trace_proj_nat hQ.symm hQ.idem
    have hKF := trace_mul_le_sum_eigenvalues₀ (lap_isHermitian (Wsp_isWeight hA)) hQ.symm
      hQ.idem r hrn hr
    rw [hr] at hQE
    rw [sum_castLE_eq_lowSet] at hKF
    obtain ⟨hint1, hint2⟩ := interlace hA
    have hB1 := weighted_brouwer (Wsp_isWeight hA) (Fintype.card κ - 1) hN1n
    have hB2 := weighted_brouwer (Wsp_isWeight hA) (Fintype.card κ) hNn
    rw [sum_castLE_eq_lowSet, hsumW, hN1cast] at hB1
    rw [sum_castLE_eq_lowSet, hsumW, hNcast] at hB2
    -- equality at `N - 1` or at `N`
    have hchain : ∃ k, ∃ hk : k ≤ Fintype.card (κ ⊕ σ),
        ∑ i : Fin k, (lap_isHermitian (Wsp_isWeight hA)).eigenvalues₀ (Fin.castLE hk i) =
          (∑ u, ∑ v, Wsp A u v) / 2 + (k : ℝ) * (k + 1) / 2 := by
      by_cases hrN : r ≤ Fintype.card κ - 1
      · refine ⟨Fintype.card κ - 1, hN1n, ?_⟩
        have hmono := sum_lowSet_ge (lap_isHermitian (Wsp_isWeight hA)).eigenvalues₀ hrN hN1n
          (Nr κ) (fun i _ h2 => hint1 i (by omega))
        have hc : ((Fintype.card κ - 1 - r : ℕ) : ℝ) = Nr κ - 1 - r := by
          rw [Nat.cast_sub hrN, hN1cast]
        rw [hc] at hmono
        rw [sum_castLE_eq_lowSet, hsumW, hN1cast]
        apply le_antisymm hB1
        nlinarith
      · push_neg at hrN
        have hNr' : Fintype.card κ ≤ r := by omega
        refine ⟨Fintype.card κ, hNn, ?_⟩
        have hmono := sum_lowSet_le (lap_isHermitian (Wsp_isWeight hA)).eigenvalues₀ hNr' hrn
          (Nr κ) (fun i h1 _ => hint2 i h1)
        have hc : ((r - Fintype.card κ : ℕ) : ℝ) = (r : ℝ) - Nr κ := by
          rw [Nat.cast_sub hNr']
        rw [hc] at hmono
        rw [sum_castLE_eq_lowSet, hsumW, hNcast]
        apply le_antisymm hB2
        nlinarith
    obtain ⟨k, hk, hkeq⟩ := hchain
    obtain ⟨S, G, hG, h01, hWG⟩ := weighted_brouwer_eq_chain (Wsp_isWeight hA) k hk hkeq
    have hA01 : ∀ i j, A i j = 0 ∨ A i j = 1 := fun i j => by
      simpa [Wsp] using h01 (Sum.inl i) (Sum.inr j)
    refine ⟨hA01, fun i i' => ?_⟩
    have hAG : ∀ i j, A i j = 1 ↔ G (Sum.inl i) (Sum.inr j) := fun i j => by
      have := hWG (Sum.inl i) (Sum.inr j) (by simp)
      simpa [Wsp] using this
    have hle : ∀ a b, (∀ z, z ≠ Sum.inl b → G (Sum.inl a) z → G (Sum.inl b) z) →
        ∀ j, A a j ≤ A b j := by
      intro a b h j
      rcases hA01 a j with h0 | h1
      · rw [h0]; exact hA.nonneg b j
      · have := (hAG b j).2 (h (Sum.inr j) (by simp) ((hAG a j).1 h1))
        rw [h1, this]
    rcases hG.nested (Sum.inl i) (Sum.inl i') with h | h
    · exact Or.inl (hle i i' h)
    · exact Or.inr (hle i' i h)
  · -- sufficiency
    rintro ⟨h01, hnest⟩
    have hrow : ∀ i i', row A i ⊆ row A i' ∨ row A i' ⊆ row A i := by
      intro i i'
      have key : ∀ a b, (∀ j, A a j ≤ A b j) → row A a ⊆ row A b := by
        intro a b h j hj
        simp only [row, mem_filter, mem_univ, true_and] at hj ⊢
        have := h j
        rw [hj] at this
        exact le_antisymm (hA.le_one b j) this
      rcases hnest i i' with h | h
      · exact Or.inl (key i i' h)
      · exact Or.inr (key i' i h)
    obtain ⟨k, hk, S, hS, -⟩ := exists_chain_GK hrow (Fintype.card κ - 1) univ (by
      rw [card_univ]; omega)
    obtain ⟨P, hP, htr, -, hsum⟩ := hS.exists_proj
    have hspec : ∀ a b, (GK A univ a b → Wsp A a b = 1) ∧ (¬ GK A univ a b → Wsp A a b = 0) := by
      intro a b
      rcases a with i | j <;> rcases b with i' | j'
      · by_cases h : i = i' <;> simp [GK, Wsp, h]
      · rcases h01 i j' with h | h <;> simp [GK, Wsp, h]
      · rcases h01 i' j with h | h <;> simp [GK, Wsp, h]
      · simp [GK, Wsp]
    have hsumg := hsum (Wsp A) hspec
    refine ⟨P, hP, ?_⟩
    rw [hLW, trace_shift, trace_mul_lap hP.apply_comm (Wsp_isWeight hA).symm, hsumg, htr,
      add_div, hsumW]
    rcases hk with rfl | rfl
    · rw [hN1cast]; ring
    · rw [Nat.sub_add_cancel hNpos, hNcast]; ring

/-- **Proposition `prop:eqmain`** (the paper's form): `∑_v (λ_v(L) - N)₊ = E` iff `A` is `0/1`
with nested rows. -/
theorem eqmain_eig [Nonempty κ] {A : Matrix κ σ ℝ} (hA : Weights A) :
    ∑ v, max ((splitLap_isHermitian A).eigenvalues v - Nr κ) 0 = wt A ↔
    (∀ i j, A i j = 0 ∨ A i j = 1) ∧ ∀ i i', (∀ j, A i j ≤ A i' j) ∨ (∀ j, A i' j ≤ A i j) := by
  rw [← eqmain hA]
  have hN0 : (0 : ℝ) ≤ Nr κ := Nat.cast_nonneg _
  -- the spectral projection
  have hup : ∃ P : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ, IsCenteredProj P ∧
      ∑ v, max ((splitLap_isHermitian A).eigenvalues v - Nr κ) 0 ≤ (P * (splitLap A - Nr κ • 1)).trace := by
    obtain ⟨P, hP, t, ht, hPt, hle⟩ := exists_centered_proj (splitLap_isHermitian A) (splitLap_mulVec_one A)
      (univ.filter fun v => Nr κ < (splitLap_isHermitian A).eigenvalues v)
    refine ⟨P, hP, ?_⟩
    rw [trace_shift, hPt]
    have e1 : ∑ v, max ((splitLap_isHermitian A).eigenvalues v - Nr κ) 0 = ∑ v ∈ univ.filter (fun v => Nr κ < (splitLap_isHermitian A).eigenvalues v), ((splitLap_isHermitian A).eigenvalues v - Nr κ) := by
      rw [sum_filter]
      refine sum_congr rfl fun v _ => ?_
      split_ifs with h
      · exact max_eq_left (by linarith)
      · exact max_eq_right (by linarith)
    rw [e1, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have : (t : ℝ) ≤ #(univ.filter fun v => Nr κ < (splitLap_isHermitian A).eigenvalues v) := by exact_mod_cast ht
    nlinarith
  -- every centered projection is dominated
  have hdom : ∀ Q : Matrix (κ ⊕ σ) (κ ⊕ σ) ℝ, IsCenteredProj Q →
      (Q * (splitLap A - Nr κ • 1)).trace ≤ ∑ v, max ((splitLap_isHermitian A).eigenvalues v - Nr κ) 0 := by
    intro Q hQ
    obtain ⟨r, hr, hrn⟩ := trace_proj_nat hQ.symm hQ.idem
    have hKF := trace_mul_le_sum_eigenvalues₀ (splitLap_isHermitian A) hQ.symm hQ.idem r hrn hr
    rw [trace_shift, hr]
    rw [sum_castLE_eq_lowSet] at hKF
    have h1 : ∑ x ∈ lowSet _ r, (splitLap_isHermitian A).eigenvalues₀ x - Nr κ * r =
        ∑ x ∈ lowSet _ r, ((splitLap_isHermitian A).eigenvalues₀ x - Nr κ) := by
      rw [sum_sub_distrib, sum_const, card_lowSet hrn, nsmul_eq_mul, mul_comm]
    have h2 : ∑ x ∈ lowSet _ r, ((splitLap_isHermitian A).eigenvalues₀ x - Nr κ) ≤
        ∑ x, max ((splitLap_isHermitian A).eigenvalues₀ x - Nr κ) 0 :=
      (sum_le_sum fun x _ => le_max_left _ _).trans
        (sum_le_univ_sum_of_nonneg fun x => le_max_right _ _)
    have h3 : ∑ x, max ((splitLap_isHermitian A).eigenvalues₀ x - Nr κ) 0 = ∑ v, max ((splitLap_isHermitian A).eigenvalues v - Nr κ) 0 :=
      (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _).symm
    linarith
  constructor
  · intro h
    obtain ⟨P, hP, hle⟩ := hup
    exact ⟨P, hP, le_antisymm (theoremA hA hP) (h ▸ hle)⟩
  · rintro ⟨Q, hQ, hQE⟩
    obtain ⟨P, hP, hle⟩ := hup
    exact le_antisymm (hle.trans (theoremA hA hP)) (hQE ▸ hdom Q hQ)

end Brouwer.Split
