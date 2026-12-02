import Duality
import Shifted

/-!
# Duval–Reiner for shifted families (upper bound) and Conjecture B for shifted complexes

Formalization of `brower/directions/05_conjecture_B_shifted.md` §1, Step 1
(paper: `paper_simplicial/simplicial_brouwer.tex`, proof of Theorem `thm:B`(a)).

Notation as in `Abebe.lean`: `laplacian F = ∑_{S ∈ F} b_S b_Sᵀ`, indexed by all of `Finset V`,
and `S_t = λ₁ + ⋯ + λ_t` with Mathlib's antitone `eigenvalues₀`.

* `duvalReiner_le` (Duval–Reiner, the direction used): for every shifted family `F`
  (`IsShifted`, not necessarily uniform) and every `t`, `S_t(L) ≤ ∑_v min(d_v, t)`.
  More generally (`drBound_shiftedOn`), `tr (K L) ≤ ∑_v min(d_v, tr K)` for every symmetric
  `K` with `0 ≤ K ≤ I`.
* `conjB_shifted` (Theorem B(a), Kruskal–Katona form): for a shifted family of `k`-sets,
  `S_t - (k-1) f ≤ t + #D` for some `D ⊆ F` with `#(∂D) ≤ t` (so `#D ≤ KK_k(t)`).

## Proof of the Duval–Reiner bound

Let `m` be the least vertex, `Lk = {G | m ∉ G, G ∪ m ∈ F}` and `D = {S ∈ F | m ∉ S}`.
With `C` the matrix whose `G`-th column is `b_{G ∪ m}` (`G ∈ Lk`), the cone identity
`b_{G ∪ m} = e_G - (m ∧ b_G)` and `∂∂ = 0` give (`laplacian_cone_split`, `coneMat_gram`)

  `L(F) = C (P + L(D)) Cᵀ`,   `Cᵀ C = P + Bᵀ B`,

where `P` is the coordinate projection onto `Lk` and `B` the boundary matrix of `Lk`.
Since `L(D) P = L(D)`, `L(D) Bᵀ B = 0` (again `∂∂ = 0`) and `P Bᵀ B = Bᵀ B`, the matrices
`L(F)` and `P + L(D) + Bᵀ B` have the same characteristic polynomial (`charpoly_cone`): this is
the spectral recursion of Duval–Reiner. `L(D)` and `Bᵀ B ~ L(Lk)` live on orthogonal ranges, and
`D`, `Lk` are shifted on the remaining vertices, so induction on the number of vertices gives
the bound, the degrees adding up as `d_v(F) = d_v(D) + d_v(Lk)` for `v ≠ m`, `d_m(F) = #Lk`.
The bound is carried in the form `tr (K X) ≤ ∑_v min(d_v, tr K)` over all contractions `K`
(`DRBound`), which is invariant under orthogonal similarity and additive over orthogonal sums.
-/

open Finset Matrix

namespace Simplicial

/-! ### Contractions and the capped-degree bound -/

section Contr

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma transpose_eq_of_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : Aᵀ = A := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hA

lemma isHermitian_of_transpose_eq {A : Matrix ι ι ℝ} (h : Aᵀ = A) : A.IsHermitian := by
  unfold Matrix.IsHermitian; rw [conjTranspose_eq_transpose_of_trivial]; exact h

/-- `K` is a symmetric contraction: `Kᵀ = K` and `0 ≤ xᵀ K x ≤ ‖x‖²`. -/
def IsContr (K : Matrix ι ι ℝ) : Prop :=
  Kᵀ = K ∧ (∀ x, 0 ≤ qf K x) ∧ ∀ x, qf K x ≤ ∑ i, x i ^ 2

lemma qf_single (K : Matrix ι ι ℝ) (i : ι) : qf K (Pi.single i 1) = K i i := by
  rw [qf_eq_sum]; simp [Pi.single_apply]

lemma IsContr.diag_nonneg {K : Matrix ι ι ℝ} (hK : IsContr K) (i : ι) : 0 ≤ K i i := by
  have h := hK.2.1 (Pi.single i 1)
  rwa [qf_single] at h

lemma IsContr.diag_le_one {K : Matrix ι ι ℝ} (hK : IsContr K) (i : ι) : K i i ≤ 1 := by
  have h := hK.2.2 (Pi.single i 1)
  rw [qf_single] at h
  have h1 : ∑ j, (Pi.single i (1 : ℝ) : ι → ℝ) j ^ 2 = 1 := by simp [Pi.single_apply]
  linarith

lemma IsContr.trace_nonneg {K : Matrix ι ι ℝ} (hK : IsContr K) : 0 ≤ K.trace :=
  sum_nonneg fun i _ => hK.diag_nonneg i

/-- Congruence by a norm-nonincreasing matrix preserves contractions. -/
lemma IsContr.conj {K : Matrix ι ι ℝ} (hK : IsContr K) (S : Matrix ι ι ℝ)
    (hS : ∀ x, ∑ i, (S *ᵥ x) i ^ 2 ≤ ∑ i, x i ^ 2) : IsContr (Sᵀ * K * S) := by
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, hK.1, Matrix.mul_assoc]
  · rw [qf_conj]; exact hK.2.1 _
  · rw [qf_conj]; exact (hK.2.2 _).trans (hS x)

lemma sum_sq_mulVec_orth {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (x : ι → ℝ) :
    ∑ i, (U *ᵥ x) i ^ 2 = ∑ i, x i ^ 2 := by
  rw [← qf_one, ← qf_conj, Matrix.mul_one, hU, qf_one]

lemma sum_sq_mulVec_proj {E : Matrix ι ι ℝ} (hEs : Eᵀ = E) (hEi : E * E = E) (x : ι → ℝ) :
    ∑ i, (E *ᵥ x) i ^ 2 ≤ ∑ i, x i ^ 2 := by
  rw [← qf_proj hEs hEi]; exact qf_proj_le hEs hEi x

variable {W : Type*} [Fintype W]

/-- The Duval–Reiner bound with degree sequence `d`: `tr (K X) ≤ ∑_v min(d_v, tr K)` for every
symmetric contraction `K`. -/
def DRBound (X : Matrix ι ι ℝ) (d : W → ℕ) : Prop :=
  ∀ K : Matrix ι ι ℝ, IsContr K → (K * X).trace ≤ ∑ v, min (d v : ℝ) K.trace

lemma DRBound.zero (d : W → ℕ) : DRBound (0 : Matrix ι ι ℝ) d := by
  intro K hK
  rw [Matrix.mul_zero, trace_zero]
  exact sum_nonneg fun v _ => le_min (Nat.cast_nonneg _) hK.trace_nonneg

lemma DRBound.orth_conj {Y : Matrix ι ι ℝ} {d : W → ℕ} (h : DRBound Y d) {U : Matrix ι ι ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) : DRBound (U * Y * Uᵀ) d := by
  intro K hK
  have hK' := hK.conj U (fun x => (sum_sq_mulVec_orth hU x).le)
  have h1 : (K * (U * Y * Uᵀ)).trace = (Uᵀ * K * U * Y).trace := by
    rw [show K * (U * Y * Uᵀ) = (K * U * Y) * Uᵀ by simp only [Matrix.mul_assoc],
      trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h2 : (Uᵀ * K * U).trace = K.trace := by
    rw [trace_mul_cycle, hU', Matrix.one_mul]
  rw [h1, ← h2]
  exact h _ hK'

/-- Symmetric matrices with equal characteristic polynomials are orthogonally similar. -/
lemma exists_orth_of_charpoly {X Y : Matrix ι ι ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (h : X.charpoly = Y.charpoly) :
    ∃ U : Matrix ι ι ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ X = U * Y * Uᵀ := by
  obtain ⟨hX1, hX2, hX3⟩ := Brouwer.spectral_real hX
  obtain ⟨hY1, hY2, hY3⟩ := Brouwer.spectral_real hY
  have hev : hX.eigenvalues = hY.eigenvalues := by
    funext i
    simp only [Matrix.IsHermitian.eigenvalues, eigenvalues₀_eq_of_charpoly hX hY h]
  set UX : Matrix ι ι ℝ := (hX.eigenvectorUnitary : Matrix ι ι ℝ)
  set UY : Matrix ι ι ℝ := (hY.eigenvectorUnitary : Matrix ι ι ℝ)
  refine ⟨UX * UYᵀ, ?_, ?_, ?_⟩
  · rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc UXᵀ, hX1,
      Matrix.one_mul, hY2]
  · rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc UYᵀ, hY1,
      Matrix.one_mul, hX2]
  · calc X = UX * diagonal hX.eigenvalues * UXᵀ := hX3
      _ = UX * (UYᵀ * UY) * diagonal hY.eigenvalues * (UYᵀ * UY) * UXᵀ := by
          rw [hY1, hev]; simp
      _ = UX * UYᵀ * (UY * diagonal hY.eigenvalues * UYᵀ) * (UX * UYᵀ)ᵀ := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = UX * UYᵀ * Y * (UX * UYᵀ)ᵀ := by rw [← hY3]

lemma DRBound.of_charpoly {X Y : Matrix ι ι ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (h : X.charpoly = Y.charpoly) {d : W → ℕ} (hd : DRBound Y d) : DRBound X d := by
  obtain ⟨U, h1, h2, hXY⟩ := exists_orth_of_charpoly hX hY h
  rw [hXY]
  exact hd.orth_conj h1 h2

lemma conj_diag_mul {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (a b : ι → ℝ) :
    U * diagonal a * Uᵀ * (U * diagonal b * Uᵀ) = U * diagonal (fun j => a j * b j) * Uᵀ := by
  rw [← diagonal_mul_diagonal]
  calc U * diagonal a * Uᵀ * (U * diagonal b * Uᵀ)
      = U * diagonal a * (Uᵀ * U) * diagonal b * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (diagonal a * diagonal b) * Uᵀ := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc U (diagonal a)]

lemma conj_diag_transpose (U : Matrix ι ι ℝ) (a : ι → ℝ) :
    (U * diagonal a * Uᵀ)ᵀ = U * diagonal a * Uᵀ := by
  rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

/-- The orthogonal projection `E` onto the range of a symmetric `A`, with a pseudo-inverse
`A⁺`: `E A = A E = A` and `A⁺ A = A A⁺ = E`. -/
lemma exists_supp_proj {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ E Ap : Matrix ι ι ℝ, Eᵀ = E ∧ E * E = E ∧ E * A = A ∧ A * E = A ∧ Ap * A = E ∧
      A * Ap = E := by
  obtain ⟨hU1, -, hA3⟩ := Brouwer.spectral_real hA
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  set ev := hA.eigenvalues
  set e : ι → ℝ := fun j => if ev j = 0 then 0 else 1 with he_def
  have he : ∀ j, e j * e j = e j := fun j => by
    simp only [he_def]; split_ifs <;> norm_num
  have heA : ∀ j, e j * ev j = ev j := fun j => by
    simp only [he_def]; split_ifs with h <;> simp [h]
  have hAe : ∀ j, ev j * e j = ev j := fun j => by rw [mul_comm, heA]
  have hinv1 : ∀ j, (ev j)⁻¹ * ev j = e j := fun j => by
    simp only [he_def]; split_ifs with h <;> simp [h]
  have hinv2 : ∀ j, ev j * (ev j)⁻¹ = e j := fun j => by rw [mul_comm, hinv1]
  refine ⟨U * diagonal e * Uᵀ, U * diagonal (fun j => (ev j)⁻¹) * Uᵀ,
    conj_diag_transpose U e, ?_, ?_, ?_, ?_, ?_⟩
  · rw [conj_diag_mul hU1]; simp only [he]
  · rw [hA3, conj_diag_mul hU1]; simp only [heA]
  · rw [hA3, conj_diag_mul hU1]; simp only [hAe]
  · rw [hA3, conj_diag_mul hU1]; simp only [hinv1]
  · rw [hA3, conj_diag_mul hU1]; simp only [hinv2]

lemma min_add_min_le (a b x y τ : ℝ) (hxy : x + y ≤ τ) : min a x + min b y ≤ min (a + b) τ :=
  le_min (add_le_add (min_le_left _ _) (min_le_left _ _))
    ((add_le_add (min_le_right _ _) (min_le_right _ _)).trans hxy)

/-- **Orthogonal sums.** If `A, B` are symmetric with `A B = 0`, the bounds add. -/
lemma DRBound.add_orth {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : A * B = 0) {a b : W → ℕ} (ha : DRBound A a) (hb : DRBound B b) :
    DRBound (A + B) (a + b) := by
  obtain ⟨EA, Ap, hEAs, hEAi, hEAA, hAEA, hApA, -⟩ := exists_supp_proj hA
  obtain ⟨EB, Bp, hEBs, hEBi, hEBB, hBEB, -, hBBp⟩ := exists_supp_proj hB
  have hBA : B * A = 0 := by
    have := congrArg transpose hAB
    rwa [transpose_mul, transpose_eq_of_isHermitian hA, transpose_eq_of_isHermitian hB,
      transpose_zero] at this
  have hAB' : EA * EB = 0 := by
    rw [← hApA, ← hBBp, Matrix.mul_assoc, ← Matrix.mul_assoc A, hAB, Matrix.zero_mul,
      Matrix.mul_zero]
  have hBA' : EB * EA = 0 := by
    have := congrArg transpose hAB'
    rwa [transpose_mul, hEAs, hEBs, transpose_zero] at this
  intro K hK
  have hKA : IsContr (EAᵀ * K * EA) := hK.conj EA (sum_sq_mulVec_proj hEAs hEAi)
  have hKB : IsContr (EBᵀ * K * EB) := hK.conj EB (sum_sq_mulVec_proj hEBs hEBi)
  have htrA : (EAᵀ * K * EA * A).trace = (K * A).trace := by
    rw [hEAs, Matrix.mul_assoc, hEAA, trace_mul_cycle, hAEA, trace_mul_comm]
  have htrB : (EBᵀ * K * EB * B).trace = (K * B).trace := by
    rw [hEBs, Matrix.mul_assoc, hEBB, trace_mul_cycle, hBEB, trace_mul_comm]
  have hτA : (EAᵀ * K * EA).trace = (K * EA).trace := by
    rw [trace_mul_cycle, hEAs, hEAi, trace_mul_comm]
  have hτB : (EBᵀ * K * EB).trace = (K * EB).trace := by
    rw [trace_mul_cycle, hEBs, hEBi, trace_mul_comm]
  have hEs : (EA + EB)ᵀ = EA + EB := by rw [transpose_add, hEAs, hEBs]
  have hEi : (EA + EB) * (EA + EB) = EA + EB := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hEAi, hEBi, hAB', hBA', add_zero,
      zero_add]
  obtain ⟨h1s, h1i⟩ := one_sub_proj hEs hEi
  have hsum : (EAᵀ * K * EA).trace + (EBᵀ * K * EB).trace ≤ K.trace := by
    rw [hτA, hτB, ← trace_add, ← Matrix.mul_add]
    have h0 : 0 ≤ (K * (1 - (EA + EB))).trace := by
      have h := trace_conj (1 - (EA + EB)) K
      rw [h1s, trace_mul_cycle, h1i, trace_mul_comm] at h
      rw [h]
      exact sum_nonneg fun i _ => hK.2.1 _
    rw [Matrix.mul_sub, Matrix.mul_one, trace_sub] at h0
    linarith
  calc (K * (A + B)).trace = (EAᵀ * K * EA * A).trace + (EBᵀ * K * EB * B).trace := by
        rw [Matrix.mul_add, trace_add, htrA, htrB]
    _ ≤ ∑ v, min (a v : ℝ) (EAᵀ * K * EA).trace + ∑ v, min (b v : ℝ) (EBᵀ * K * EB).trace :=
        add_le_add (ha _ hKA) (hb _ hKB)
    _ = ∑ v, (min (a v : ℝ) (EAᵀ * K * EA).trace + min (b v : ℝ) (EBᵀ * K * EB).trace) :=
        sum_add_distrib.symm
    _ ≤ ∑ v, min (((a + b) v : ℕ) : ℝ) K.trace := sum_le_sum fun v _ => by
        rw [Pi.add_apply, Nat.cast_add]
        exact min_add_min_le _ _ _ _ _ hsum

/-- **Adding a coordinate projection** of rank `#s` adds a vertex of degree `#s`. -/
lemma DRBound.add_diag [DecidableEq W] {Y : Matrix ι ι ℝ} {d : W → ℕ} (hY : DRBound Y d)
    (s : Finset ι) (m : W) (hdm : d m = 0) :
    DRBound (diagonal (fun i => if i ∈ s then (1 : ℝ) else 0) + Y)
      (fun v => if v = m then #s else d v) := by
  intro K hK
  have hτ := hK.trace_nonneg
  have hP : (K * diagonal (fun i => if i ∈ s then (1 : ℝ) else 0)).trace ≤
      min (#s : ℝ) K.trace := by
    have e : (K * diagonal (fun i => if i ∈ s then (1 : ℝ) else 0)).trace = ∑ i ∈ s, K i i := by
      simp only [Matrix.trace, Matrix.diag, mul_diagonal, mul_ite, mul_one, mul_zero]
      rw [sum_ite_mem, univ_inter]
    rw [e]
    refine le_min ?_ ?_
    · calc ∑ i ∈ s, K i i ≤ ∑ i ∈ s, (1 : ℝ) := sum_le_sum fun i _ => hK.diag_le_one i
        _ = #s := by simp
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => hK.diag_nonneg i
  have hpt : ∀ v, min (d v : ℝ) K.trace + (if v = m then min (#s : ℝ) K.trace else 0) ≤
      min (((if v = m then #s else d v : ℕ)) : ℝ) K.trace := by
    intro v
    split_ifs with hv
    · rw [hv, hdm, Nat.cast_zero, min_eq_left hτ, zero_add]
    · rw [add_zero]
  have hs := sum_le_sum fun v (_ : v ∈ univ) => hpt v
  rw [sum_add_distrib, sum_ite_eq' univ m, if_pos (mem_univ m)] at hs
  have hYK := hY K hK
  rw [Matrix.mul_add, trace_add]
  linarith

end Contr

/-! ### The cone decomposition at the least vertex -/

section Cone

variable {V : Type*} [Fintype V] [LinearOrder V]

lemma exists_of_bdry_ne_zero {S G : Finset V} (h : bdry S G ≠ 0) : ∃ x ∈ S, G = S.erase x := by
  by_contra h'
  exact h (bdry_eq_zero h')

/-- **Cone formula.** If `m` is below every element of `G`, then
`b_{G ∪ m} = e_G - m ∧ b_G`, i.e. `b_{G ∪ m}(H) = [H = G] - [m ∈ H] b_G(H - m)`. -/
lemma bdry_cone {m : V} {G : Finset V} (hm : ∀ y ∈ G, m < y) (H : Finset V) :
    bdry (insert m G) H =
      (if H = G then 1 else 0) - (if m ∈ H then bdry G (H.erase m) else 0) := by
  have hmG : m ∉ G := fun h => lt_irrefl m (hm m h)
  by_cases hHG : H = G
  · have h1 := bdry_erase (mem_insert_self m G)
    rw [erase_insert hmG] at h1
    have h2 : (insert m G).filter (· < m) = ∅ := by
      rw [filter_eq_empty_iff]
      intro y hy
      rw [mem_insert] at hy
      rcases hy with hy | hy
      · rw [hy]; exact lt_irrefl _
      · exact not_lt.2 (hm y hy).le
    rw [hHG, h1, h2, card_empty, pow_zero, if_pos rfl, if_neg hmG, sub_zero]
  · rw [if_neg hHG, zero_sub]
    have hcases : ∀ x ∈ insert m G, H = (insert m G).erase x →
        x ∈ G ∧ m ∈ H ∧ H.erase m = G.erase x := by
      intro x hx hHx
      have hxm : x ≠ m := by
        intro h
        rw [h, erase_insert hmG] at hHx
        exact hHG hHx
      have hxG : x ∈ G := (mem_insert.1 hx).resolve_left hxm
      have hH : H = insert m (G.erase x) := by rw [hHx, erase_insert_of_ne (Ne.symm hxm)]
      refine ⟨hxG, by rw [hH]; exact mem_insert_self _ _, ?_⟩
      rw [hH, erase_insert (fun h => hmG (mem_of_mem_erase h))]
    by_cases hmH : m ∈ H
    · rw [if_pos hmH]
      by_cases hex : ∃ x ∈ G, H.erase m = G.erase x
      · obtain ⟨x, hxG, hx⟩ := hex
        have hxm : x ≠ m := fun h => hmG (h ▸ hxG)
        have hH : H = (insert m G).erase x := by
          rw [erase_insert_of_ne (Ne.symm hxm), ← hx, insert_erase hmH]
        rw [hx, hH, bdry_erase (mem_insert_of_mem hxG), bdry_erase hxG,
          card_filter_insert_lt hmG, if_pos (hm x hxG), pow_succ]
        ring
      · rw [bdry_eq_zero hex, neg_zero]
        apply bdry_eq_zero
        rintro ⟨x, hx, hHx⟩
        exact hex ⟨x, (hcases x hx hHx).1, (hcases x hx hHx).2.2⟩
    · rw [if_neg hmH, neg_zero]
      apply bdry_eq_zero
      rintro ⟨x, hx, hHx⟩
      exact hmH (hcases x hx hHx).2.1

/-- Reindexing `H ↦ H - m` between the sets containing `m` and those avoiding it. -/
lemma sum_reindex_erase (m : V) (f : Finset V → ℝ) (hf : ∀ H, m ∈ H → f H = 0) :
    ∑ H : Finset V, (if m ∈ H then f (H.erase m) else 0) = ∑ H, f H := by
  have e : ∑ H ∈ univ.filter (fun H => m ∉ H), f H = ∑ H, f H :=
    sum_filter_of_ne fun H _ hne hm => hne (hf H hm)
  rw [← sum_filter, ← e]
  exact sum_nbij' (fun H : Finset V => H.erase m) (fun H : Finset V => insert m H)
    (fun H _ => mem_filter.2 ⟨mem_univ _, notMem_erase m H⟩)
    (fun H _ => mem_filter.2 ⟨mem_univ _, mem_insert_self m H⟩)
    (fun H hH => insert_erase (mem_filter.1 hH).2)
    (fun H hH => erase_insert (mem_filter.1 hH).2)
    (fun _ _ => rfl)

/-- Inner products of cone boundaries: `⟨b_{G ∪ m}, b_{G' ∪ m}⟩ = [G = G'] + ⟨b_G, b_{G'}⟩`. -/
lemma sum_bdry_cone {m : V} {G G' : Finset V} (hG : ∀ y ∈ G, m < y) (hG' : ∀ y ∈ G', m < y) :
    ∑ H, bdry (insert m G) H * bdry (insert m G') H =
      (if G = G' then 1 else 0) + ∑ H, bdry G H * bdry G' H := by
  have hmG : m ∉ G := fun h => lt_irrefl m (hG m h)
  have hmG' : m ∉ G' := fun h => lt_irrefl m (hG' m h)
  simp only [bdry_cone hG, bdry_cone hG']
  have hpt : ∀ H : Finset V,
      ((if H = G then (1 : ℝ) else 0) - (if m ∈ H then bdry G (H.erase m) else 0)) *
        ((if H = G' then 1 else 0) - (if m ∈ H then bdry G' (H.erase m) else 0)) =
      (if H = G then (if H = G' then 1 else 0) else 0) +
        (if m ∈ H then bdry G (H.erase m) * bdry G' (H.erase m) else 0) := by
    intro H
    by_cases h1 : H = G
    · simp only [h1, hmG, if_true, if_false]; ring
    · by_cases h2 : H = G'
      · simp only [h2] at h1 ⊢
        simp only [h1, hmG', if_true, if_false]; ring
      · simp only [h1, h2, if_false]
        split_ifs <;> ring
  rw [sum_congr rfl fun H _ => hpt H, sum_add_distrib]
  congr 1
  · simp
  · refine sum_reindex_erase m (fun H => bdry G H * bdry G' H) fun H hmH => ?_
    rw [bdry_eq_zero, zero_mul]
    rintro ⟨x, hx, rfl⟩
    exact hmG (mem_of_mem_erase hmH)

/-- The link of `m`: `Lk = {G | m ∉ G, G ∪ m ∈ F}`. -/
def lk (m : V) (F : Finset (Finset V)) : Finset (Finset V) :=
  (F.filter (m ∈ ·)).image (·.erase m)

/-- The deletion of `m`: `D = {S ∈ F | m ∉ S}`. -/
def dl (m : V) (F : Finset (Finset V)) : Finset (Finset V) := F.filter (m ∉ ·)

lemma mem_lk {m : V} {F : Finset (Finset V)} {G : Finset V} :
    G ∈ lk m F ↔ m ∉ G ∧ insert m G ∈ F := by
  unfold lk
  rw [mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [mem_filter] at hS
    exact ⟨notMem_erase m S, by rw [insert_erase hS.2]; exact hS.1⟩
  · rintro ⟨hmG, hG⟩
    exact ⟨insert m G, mem_filter.2 ⟨hG, mem_insert_self m G⟩, erase_insert hmG⟩

/-- The matrix with columns `b_{G ∪ m}` for `G ∈ Lk` (and zero columns elsewhere). -/
noncomputable def coneMat (m : V) (F : Finset (Finset V)) : Matrix (Finset V) (Finset V) ℝ :=
  Matrix.of fun H G => if G ∈ lk m F then bdry (insert m G) H else 0

/-- The coordinate projection onto `Lk`. -/
noncomputable def lkProj (m : V) (F : Finset (Finset V)) : Matrix (Finset V) (Finset V) ℝ :=
  diagonal fun G => if G ∈ lk m F then (1 : ℝ) else 0

variable {m : V} {F : Finset (Finset V)}

lemma lk_low (hlow : ∀ S ∈ F, ∀ y ∈ S, m ≤ y) {G : Finset V} (hG : G ∈ lk m F) :
    ∀ y ∈ G, m < y := by
  intro y hy
  obtain ⟨hmG, hG'⟩ := mem_lk.1 hG
  exact lt_of_le_of_ne (hlow _ hG' y (mem_insert_of_mem hy)) (fun h => hmG (h ▸ hy))

lemma dl_face (hnc : ∀ S ∈ F, m ∉ S → ∀ x ∈ S, insert m (S.erase x) ∈ F) {S : Finset V}
    (hS : S ∈ F) (hmS : m ∉ S) {G : Finset V} (h : bdry S G ≠ 0) : G ∈ lk m F := by
  obtain ⟨x, hx, rfl⟩ := exists_of_bdry_ne_zero h
  exact mem_lk.2 ⟨fun h' => hmS (mem_of_mem_erase h'), hnc S hS hmS x hx⟩

lemma coneMat_bdry (hlow : ∀ S ∈ F, ∀ y ∈ S, m ≤ y)
    (hnc : ∀ S ∈ F, m ∉ S → ∀ x ∈ S, insert m (S.erase x) ∈ F) {S : Finset V} (hS : S ∈ F)
    (hmS : m ∉ S) (H : Finset V) : ∑ G, coneMat m F H G * bdry S G = bdry S H := by
  have hpt : ∀ G, coneMat m F H G * bdry S G =
      bdry S G * (if H = G then 1 else 0) -
        (if m ∈ H then bdry S G * bdry G (H.erase m) else 0) := by
    intro G
    by_cases h0 : bdry S G = 0
    · simp [h0]
    · have hG := dl_face hnc hS hmS h0
      simp only [coneMat, of_apply, if_pos hG, bdry_cone (lk_low hlow hG)]
      split_ifs <;> ring
  rw [sum_congr rfl fun G _ => hpt G, sum_sub_distrib]
  have h1 : ∑ G, bdry S G * (if H = G then (1 : ℝ) else 0) = bdry S H := by simp
  rw [h1]
  by_cases hmH : m ∈ H
  · simp only [hmH, ↓reduceIte, dd_zero, sub_zero]
  · simp only [hmH, ↓reduceIte, sum_const_zero, sub_zero]

lemma coneMat_mul_bdryMat_dl (hlow : ∀ S ∈ F, ∀ y ∈ S, m ≤ y)
    (hnc : ∀ S ∈ F, m ∉ S → ∀ x ∈ S, insert m (S.erase x) ∈ F) :
    coneMat m F * bdryMat (dl m F) = bdryMat (dl m F) := by
  ext H S
  simp only [Matrix.mul_apply, bdryMat, of_apply]
  by_cases hS : S ∈ dl m F
  · simp only [if_pos hS]
    have hS' := mem_filter.1 hS
    exact coneMat_bdry hlow hnc hS'.1 hS'.2 H
  · simp [hS]

lemma coneMat_mul_lkProj : coneMat m F * lkProj m F = coneMat m F := by
  ext H G
  simp only [lkProj, mul_diagonal, coneMat, of_apply]
  split_ifs <;> simp

lemma coneMat_mul_transpose_self :
    coneMat m F * (coneMat m F)ᵀ = laplacian (F.filter (m ∈ ·)) := by
  ext H H'
  simp only [Matrix.mul_apply, transpose_apply, coneMat, of_apply, laplacian_apply]
  have : ∀ G, (if G ∈ lk m F then bdry (insert m G) H else 0) *
      (if G ∈ lk m F then bdry (insert m G) H' else 0) =
      if G ∈ lk m F then bdry (insert m G) H * bdry (insert m G) H' else 0 := fun G => by
    split_ifs <;> simp
  simp only [this]
  rw [sum_ite_mem, univ_inter, lk, sum_image]
  · refine sum_congr rfl fun S hS => ?_
    rw [insert_erase (mem_filter.1 hS).2]
  · intro S1 hS1 S2 hS2 h
    simp only [mem_coe, mem_filter] at hS1 hS2
    have := congrArg (insert m) h
    simpa only [insert_erase hS1.2, insert_erase hS2.2] using this

/-- **The cone decomposition** `L(F) = C (P + L(D)) Cᵀ`. -/
lemma laplacian_cone_split (hlow : ∀ S ∈ F, ∀ y ∈ S, m ≤ y)
    (hnc : ∀ S ∈ F, m ∉ S → ∀ x ∈ S, insert m (S.erase x) ∈ F) :
    laplacian F = coneMat m F * (lkProj m F + laplacian (dl m F)) * (coneMat m F)ᵀ := by
  have hsplit : laplacian F = laplacian (F.filter (m ∈ ·)) + laplacian (dl m F) := by
    simp only [laplacian_eq_sum, dl]
    exact (sum_filter_add_sum_filter_not F _ _).symm
  have h1 : coneMat m F * lkProj m F * (coneMat m F)ᵀ = laplacian (F.filter (m ∈ ·)) := by
    rw [coneMat_mul_lkProj, coneMat_mul_transpose_self]
  have h2 : coneMat m F * laplacian (dl m F) * (coneMat m F)ᵀ = laplacian (dl m F) := by
    have hC := coneMat_mul_bdryMat_dl hlow hnc
    calc coneMat m F * laplacian (dl m F) * (coneMat m F)ᵀ
        = (coneMat m F * bdryMat (dl m F)) * (coneMat m F * bdryMat (dl m F))ᵀ := by
          rw [laplacian_eq_bdryMat, transpose_mul]; simp only [Matrix.mul_assoc]
      _ = laplacian (dl m F) := by rw [hC, laplacian_eq_bdryMat]
  rw [Matrix.mul_add, Matrix.add_mul, h1, h2, hsplit]

/-- **The Gram identity** `Cᵀ C = P + Bᵀ B`. -/
lemma coneMat_gram (hlow : ∀ S ∈ F, ∀ y ∈ S, m ≤ y) :
    (coneMat m F)ᵀ * coneMat m F =
      lkProj m F + (bdryMat (lk m F))ᵀ * bdryMat (lk m F) := by
  ext G G'
  simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, coneMat, lkProj, bdryMat,
    of_apply, diagonal_apply]
  by_cases hG : G ∈ lk m F
  · by_cases hG' : G' ∈ lk m F
    · simp only [if_pos hG, if_pos hG']
      exact sum_bdry_cone (lk_low hlow hG) (lk_low hlow hG')
    · have hne : G ≠ G' := fun h => hG' (h ▸ hG)
      simp [hG, hG', hne]
  · have hne : ∀ H, ¬ (G = H ∧ G ∈ lk m F) := fun _ h => hG h.2
    simp [hG]

lemma lkProj_transpose : (lkProj m F)ᵀ = lkProj m F := diagonal_transpose _

lemma lkProj_mul_self : lkProj m F * lkProj m F = lkProj m F := by
  rw [lkProj, diagonal_mul_diagonal]
  congr 1
  funext G
  split_ifs <;> norm_num

lemma lap_dl_mul_lkProj (hnc : ∀ S ∈ F, m ∉ S → ∀ x ∈ S, insert m (S.erase x) ∈ F) :
    laplacian (dl m F) * lkProj m F = laplacian (dl m F) := by
  ext G G'
  simp only [lkProj, mul_diagonal]
  split_ifs with hG'
  · rw [mul_one]
  · rw [mul_zero, laplacian_apply]
    symm
    refine sum_eq_zero fun S hS => ?_
    have hS' := mem_filter.1 hS
    by_cases h0 : bdry S G' = 0
    · rw [h0, mul_zero]
    · exact absurd (dl_face hnc hS'.1 hS'.2 h0) hG'

lemma bdryMat_lk_mul_lkProj : bdryMat (lk m F) * lkProj m F = bdryMat (lk m F) := by
  ext H G
  simp only [lkProj, mul_diagonal, bdryMat, of_apply]
  split_ifs <;> simp

lemma lkProj_mul_gram :
    lkProj m F * ((bdryMat (lk m F))ᵀ * bdryMat (lk m F)) =
      (bdryMat (lk m F))ᵀ * bdryMat (lk m F) := by
  have h := congrArg transpose (bdryMat_lk_mul_lkProj (m := m) (F := F))
  rw [transpose_mul, lkProj_transpose] at h
  rw [← Matrix.mul_assoc, h]

lemma bdryMat_dl_T_mul_lk_T (hnc : ∀ S ∈ F, m ∉ S → ∀ x ∈ S, insert m (S.erase x) ∈ F) :
    (bdryMat (dl m F))ᵀ * (bdryMat (lk m F))ᵀ = 0 := by
  ext S H
  simp only [Matrix.mul_apply, transpose_apply, bdryMat, of_apply, Matrix.zero_apply]
  by_cases hS : S ∈ dl m F
  · have hS' := mem_filter.1 hS
    refine (sum_congr rfl fun G _ => ?_).trans (dd_zero S H)
    rw [if_pos hS]
    by_cases h0 : bdry S G = 0
    · simp [h0]
    · rw [if_pos (dl_face hnc hS'.1 hS'.2 h0)]
  · simp [hS]

lemma lap_dl_mul_gram (hnc : ∀ S ∈ F, m ∉ S → ∀ x ∈ S, insert m (S.erase x) ∈ F) :
    laplacian (dl m F) * ((bdryMat (lk m F))ᵀ * bdryMat (lk m F)) = 0 := by
  rw [laplacian_eq_bdryMat, Matrix.mul_assoc, ← Matrix.mul_assoc (bdryMat (dl m F))ᵀ,
    bdryMat_dl_T_mul_lk_T hnc, Matrix.zero_mul, Matrix.mul_zero]

/-- **Spectral recursion.** `L(F)` and `P + L(D) + Bᵀ B` have the same characteristic
polynomial. -/
lemma charpoly_cone (hlow : ∀ S ∈ F, ∀ y ∈ S, m ≤ y)
    (hnc : ∀ S ∈ F, m ∉ S → ∀ x ∈ S, insert m (S.erase x) ∈ F) :
    (laplacian F).charpoly =
      (lkProj m F + (laplacian (dl m F) + (bdryMat (lk m F))ᵀ * bdryMat (lk m F))).charpoly := by
  rw [laplacian_cone_split hlow hnc, Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc,
    coneMat_gram hlow]
  congr 1
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, lkProj_mul_self, lkProj_mul_gram,
    lap_dl_mul_lkProj hnc, lap_dl_mul_gram hnc]
  abel

lemma vdeg_cone (v : V) :
    vdeg F v = if v = m then #(lk m F) else vdeg (dl m F) v + vdeg (lk m F) v := by
  have hinj : Set.InjOn (fun S : Finset V => S.erase m) ↑(F.filter (m ∈ ·)) := by
    intro S1 hS1 S2 hS2 h
    simp only [mem_coe, mem_filter] at hS1 hS2
    have := congrArg (insert m) h
    simpa only [insert_erase hS1.2, insert_erase hS2.2] using this
  split_ifs with hv
  · rw [hv, lk, card_image_of_injOn hinj]
    rfl
  · unfold vdeg
    have ha := card_filter_add_card_filter_not (s := F.filter (v ∈ ·)) (m ∈ ·)
    have e1 : (F.filter (v ∈ ·)).filter (fun S => ¬ m ∈ S) = (dl m F).filter (v ∈ ·) := by
      simp only [dl, filter_filter, and_comm]
    have e2 : (lk m F).filter (v ∈ ·) = ((F.filter (v ∈ ·)).filter (m ∈ ·)).image (·.erase m) := by
      ext G
      simp only [lk, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨S, hS, rfl⟩, hvS⟩
        exact ⟨S, ⟨⟨hS.1, (mem_erase.1 hvS).2⟩, hS.2⟩, rfl⟩
      · rintro ⟨S, ⟨⟨hS, hvS⟩, hmS⟩, rfl⟩
        exact ⟨⟨S, ⟨hS, hmS⟩, rfl⟩, mem_erase.2 ⟨hv, hvS⟩⟩
    have hinj' : Set.InjOn (fun S : Finset V => S.erase m)
        ↑((F.filter (v ∈ ·)).filter (m ∈ ·)) := by
      intro S1 hS1 S2 hS2 h
      simp only [mem_coe, mem_filter] at hS1 hS2
      have := congrArg (insert m) h
      simpa only [insert_erase hS1.2, insert_erase hS2.2] using this
    rw [e2, card_image_of_injOn hinj', ← e1]
    omega

/-- `F` is shifted on the vertex set `W` (all members inside `W`). -/
def ShiftedOn (W : Finset V) (F : Finset (Finset V)) : Prop :=
  (∀ S ∈ F, S ⊆ W) ∧ ∀ S ∈ F, ∀ x ∈ S, ∀ y ∈ W, y < x → y ∉ S → insert y (S.erase x) ∈ F

/-- **Duval–Reiner, upper bound, operator form.** For a family shifted on `W`,
`tr (K L(F)) ≤ ∑_v min(d_v, tr K)` for every symmetric `0 ≤ K ≤ I`. -/
theorem drBound_shiftedOn : ∀ (n : ℕ) (W : Finset V) (F : Finset (Finset V)), #W = n →
    ShiftedOn W F → DRBound (laplacian F) (vdeg F) := by
  intro n
  induction n with
  | zero =>
    intro W F hW hF
    rw [card_eq_zero] at hW
    have h0 : laplacian F = 0 := by
      ext G G'
      rw [laplacian_apply, Matrix.zero_apply]
      refine sum_eq_zero fun S hS => ?_
      have hS0 : S = ∅ := subset_empty.1 (hW ▸ hF.1 S hS)
      rw [hS0, bdry_eq_zero (by simp), zero_mul]
    rw [h0]
    exact DRBound.zero _
  | succ n ih =>
    intro W F hW hF
    have hWne : W.Nonempty := by rw [← card_pos]; omega
    obtain ⟨m, hmW, hmin⟩ : ∃ m ∈ W, ∀ y ∈ W, m ≤ y :=
      ⟨W.min' hWne, min'_mem _ _, fun y hy => min'_le _ _ hy⟩
    have hlow : ∀ S ∈ F, ∀ y ∈ S, m ≤ y := fun S hS y hy => hmin y (hF.1 S hS hy)
    have hnc : ∀ S ∈ F, m ∉ S → ∀ x ∈ S, insert m (S.erase x) ∈ F := fun S hS hmS x hx =>
      hF.2 S hS x hx m hmW (lt_of_le_of_ne (hlow S hS x hx) (fun h => hmS (h ▸ hx))) hmS
    have hWm : #(W.erase m) = n := by rw [card_erase_of_mem hmW, hW, Nat.add_sub_cancel]
    have hD : ShiftedOn (W.erase m) (dl m F) := by
      refine ⟨fun S hS => ?_, fun S hS x hx y hy hyx hyS => ?_⟩
      · obtain ⟨hS, hmS⟩ := mem_filter.1 hS
        intro y hy
        exact mem_erase.2 ⟨fun h => hmS (h ▸ hy), hF.1 S hS hy⟩
      · obtain ⟨hS, hmS⟩ := mem_filter.1 hS
        obtain ⟨hym, hyW⟩ := mem_erase.1 hy
        refine mem_filter.2 ⟨hF.2 S hS x hx y hyW hyx hyS, ?_⟩
        rw [mem_insert, mem_erase]
        rintro (h | ⟨_, h⟩)
        · exact hym h.symm
        · exact hmS h
    have hL : ShiftedOn (W.erase m) (lk m F) := by
      refine ⟨fun G hG => ?_, fun G hG x hx y hy hyx hyG => ?_⟩
      · obtain ⟨hmG, hG⟩ := mem_lk.1 hG
        intro y hy
        exact mem_erase.2 ⟨fun h => hmG (h ▸ hy), hF.1 _ hG (mem_insert_of_mem hy)⟩
      · obtain ⟨hmG, hG⟩ := mem_lk.1 hG
        obtain ⟨hym, hyW⟩ := mem_erase.1 hy
        have hxm : x ≠ m := fun h => hmG (h ▸ hx)
        have hyn : y ∉ insert m G := by
          rw [mem_insert]
          rintro (h | h)
          · exact hym h
          · exact hyG h
        have h1 := hF.2 _ hG x (mem_insert_of_mem hx) y hyW hyx hyn
        rw [erase_insert_of_ne (Ne.symm hxm), insert_comm] at h1
        refine mem_lk.2 ⟨?_, h1⟩
        rw [mem_insert, mem_erase]
        rintro (h | ⟨_, h⟩)
        · exact hym h.symm
        · exact hmG h
    have hA := ih (W.erase m) (dl m F) hWm hD
    have hLk := ih (W.erase m) (lk m F) hWm hL
    have hB : DRBound ((bdryMat (lk m F))ᵀ * bdryMat (lk m F)) (vdeg (lk m F)) :=
      DRBound.of_charpoly (gram_isHermitian _) (laplacian_isHermitian _)
        (by rw [laplacian_eq_bdryMat]; exact charpoly_mul_comm _ _) hLk
    have hAB := DRBound.add_orth (laplacian_isHermitian _) (gram_isHermitian _)
      (lap_dl_mul_gram hnc) hA hB
    have hdm : (vdeg (dl m F) + vdeg (lk m F)) m = 0 := by
      simp only [Pi.add_apply, vdeg, Nat.add_eq_zero_iff, card_eq_zero, filter_eq_empty_iff]
      refine ⟨fun S hS => (mem_filter.1 hS).2, fun G hG => (mem_lk.1 hG).1⟩
    have hPAB := hAB.add_diag (lk m F) m hdm
    have hdeg : (fun v => if v = m then #(lk m F) else (vdeg (dl m F) + vdeg (lk m F)) v) =
        vdeg F := by
      funext v
      rw [vdeg_cone (m := m) v]
      rfl
    rw [hdeg] at hPAB
    have hherm : (lkProj m F + (laplacian (dl m F) +
        (bdryMat (lk m F))ᵀ * bdryMat (lk m F))).IsHermitian :=
      (isHermitian_of_transpose_eq lkProj_transpose).add
        ((laplacian_isHermitian _).add (gram_isHermitian _))
    exact DRBound.of_charpoly (laplacian_isHermitian F) hherm (charpoly_cone hlow hnc) hPAB

/-- **Duval–Reiner (the inequality used in Theorem B(a)).** For every shifted family `F` and
`t ≤ #(Finset V)`, `λ₁ + ⋯ + λ_t ≤ ∑_v min(d_v, t)`. -/
theorem duvalReiner_le (F : Finset (Finset V)) (hF : IsShifted F) (t : ℕ)
    (ht : t ≤ Fintype.card (Finset V)) :
    ∑ i : Fin t, (laplacian_isHermitian F).eigenvalues₀ (Fin.castLE ht i) ≤
      ∑ v, min (vdeg F v : ℝ) t := by
  have hD : DRBound (laplacian F) (vdeg F) :=
    drBound_shiftedOn _ univ F rfl
      ⟨fun S _ => subset_univ S, fun S hS x hx y _ hyx hyS => hF S hS x hx y hyx hyS⟩
  refine sum_eigenvalues₀_le _ t ht _ fun P hPs hPi hPt => ?_
  have := hD P ⟨hPs, qf_proj_nonneg hPs hPi, qf_proj_le hPs hPi⟩
  rwa [hPt] at this

/-- **Theorem B(a), Kruskal–Katona form.** For a shifted family `F` of `k`-sets (`k ≥ 1`) and
`t ≤ #(Finset V)`, `λ₁ + ⋯ + λ_t - (k-1) f ≤ t + #D` for some `D ⊆ F` with `#(∂D) ≤ t`. -/
theorem conjB_shifted (F : Finset (Finset V)) (hF : IsShifted F) (k : ℕ) (hk : 1 ≤ k)
    (hFk : ∀ S ∈ F, #S = k) (t : ℕ) (ht : t ≤ Fintype.card (Finset V)) :
    ∃ D ⊆ F, #(Finset.shadow D) ≤ t ∧
      ∑ i : Fin t, (laplacian_isHermitian F).eigenvalues₀ (Fin.castLE ht i) - (k - 1) * #F ≤
        t + #D := by
  obtain ⟨D, hDF, hsh, hle⟩ := shifted_capSum_le hF hk hFk t
  refine ⟨D, hDF, hsh, ?_⟩
  have h1 := duvalReiner_le F hF t ht
  have h2 : ∑ v, min (vdeg F v : ℝ) t = ((∑ v, min (vdeg F v) t : ℕ) : ℝ) := by
    push_cast; rfl
  have h3 : ((∑ v, min (vdeg F v) t : ℕ) : ℝ) ≤ (((k - 1) * #F + t + #D : ℕ) : ℝ) := by
    exact_mod_cast hle
  have hk' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  push_cast at h3
  rw [hk'] at h3
  linarith

end Cone

end Simplicial
