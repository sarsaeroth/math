import ConjB

/-!
# Lew's conjecture: complement duality, `ℓ_N`, and further cases

Formalization of `paper_simplicial/simplicial_brouwer.tex` §5 (Lemma `lem:ell`,
Corollary `cor:BLew`, Theorem `thm:lewcases`), from `brower/directions/10_simplicial_continued.md`
§3 and `11_second_pass.md` §1.

* `LewAt Y k u` : `S_u ≤ f + C(u,2) + (k-1) u`; `LewConjecture k`.
* `ell k N u = u N - C(N,k) + g_k(C(N-1,k-1) - u)` and `ell_eq` (Lemma `lem:ell`, first claim):
  `ℓ_N(u) = C(u,2) + (k-1) u` for `u ≤ N - k + 1`.
* `lew_of_B_compl` (Corollary `cor:BLew`, precise form): Lew's inequality for `Y ⊆ C(V,k)` at
  `u ≤ N - k + 1` follows from Conjecture B for the complement `C(V,k) ∖ Y` at
  `t = C(N-1,k-1) - u` (via `complement_duality`).
* `St_le_map` : `S_u` does not decrease when the vertex set is enlarged by an order embedding.
* `lew_of_conjB` (Corollary `cor:BLew`): `ConjectureB k → LewConjecture k`.
* `lew_of_two_adjPairs_le` (note 10 Prop 3.1): Lew at `t ≥ 2` whenever `2e ≤ 2(t-1) f`.
* `lew_dim2`, `lew_dim3` (Theorem `thm:lewcases` (i)): Lew for every `t` for 2-complexes with
  `e ≤ 3f/2` and 3-complexes with `e ≤ 2f`, **assuming** the exhaustive small-`f` check at
  `t = 2` (`LewSmallCheck 3 5`, resp. `LewSmallCheck 4 7`), stated as an explicit hypothesis.
* `lew_oriented_le4`, `lew_oriented_k_le8` (Theorem `thm:lewcases` (ii)): coherently orientable
  complexes at `t ≤ 4` in every dimension; coherently orientable pseudomanifolds at every `t`
  for `k ≤ 8`.
-/

open Finset Matrix
open scoped FinsetFamily

namespace Simplicial

section Main

variable {V : Type} [Fintype V] [LinearOrder V]

/-- Lew's inequality for `Y` at `u`: `S_u ≤ f + C(u,2) + (k-1) u`. -/
def LewAt (Y : Finset (Finset V)) (k u : ℕ) : Prop :=
  ∀ hu : u ≤ Fintype.card (Finset V), St Y u hu ≤ #Y + (u.choose 2 : ℝ) + ((k : ℝ) - 1) * u

/-- **Lew's conjecture** for `(k-1)`-dimensional complexes. -/
def LewConjecture (k : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V] (Y : Finset (Finset V)),
    (∀ F ∈ Y, #F = k) → ∀ u, LewAt Y k u

/-- `ℓ_N(u) = u N - C(N, k) + g_k(C(N-1, k-1) - u)`. -/
noncomputable def ell (k N u : ℕ) : ℝ :=
  u * N - N.choose k + Cascade.g k ((N - 1).choose (k - 1) - u)

/-! ### Lemma `lem:ell` -/

lemma succ_le_choose (M i : ℕ) (hi : 1 ≤ i) : M + 1 ≤ (M + i).choose i := by
  rw [Nat.choose_symm_of_eq_add (show M + i = i + M by ring)]
  have := Nat.choose_le_choose M (show M + 1 ≤ M + i by omega)
  rwa [Nat.choose_succ_self_right] at this

/-- The cascade `C(M+i,i) - 1 - M + w = ∑_{j=2}^{i} C(M-1+j, j) + C(w, 1)` (hockey stick), and
the corresponding value of `g`. -/
lemma gcas_hockey (M w : ℕ) (hw : w ≤ M) : ∀ i : ℕ, 1 ≤ i → ∀ t : ℕ,
    t + 1 + M = (M + i).choose i + w →
      Cascade.gcas i t + (M + 2).choose 2 = (M + i + 1).choose (i + 1) + (w + 1).choose 2 := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro t ht
    rw [Nat.choose_one_right] at ht
    have htw : t = w := by omega
    rw [htw]
    have htop : Cascade.top 1 w = w := Cascade.top_eq le_rfl (by rw [Nat.choose_one_right])
      (by rw [Nat.choose_one_right]; omega)
    show (Cascade.top 1 w + 1).choose 2 + 0 + (M + 2).choose 2 =
      (M + 2).choose 2 + (w + 1).choose 2
    rw [htop]
    omega
  | succ i hi ih =>
    intro t ht
    have hp1 : (M + i + 1).choose (i + 1) = (M + i).choose i + (M + i).choose (i + 1) :=
      Nat.choose_succ_succ' _ _
    have hp2 : (M + (i + 1)).choose (i + 1) = (M + i).choose i + (M + i).choose (i + 1) := by
      rw [show M + (i + 1) = M + i + 1 by ring]; exact hp1
    have hp3 : (M + (i + 1) + 1).choose (i + 1 + 1) =
        (M + i + 1).choose (i + 1) + (M + i + 1).choose (i + 2) := by
      rw [show M + (i + 1) + 1 = M + i + 1 + 1 by ring]; exact Nat.choose_succ_succ' _ _
    have hbig : M + 1 ≤ (M + i).choose i := succ_le_choose M i hi
    rw [hp2] at ht
    have htop : Cascade.top (i + 1) t = M + i := by
      refine Cascade.top_eq (by omega) (by omega) ?_
      rw [Nat.choose_succ_succ']
      omega
    have hr := ih (t - (M + i).choose (i + 1)) (by omega)
    rw [Cascade.gcas_succ, htop, hp3]
    omega

/-- **Lemma `lem:ell`** (first claim): `ℓ_N(u) = C(u,2) + (k-1) u` for `0 ≤ u ≤ N - k + 1`. -/
theorem ell_eq {k N u : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N) (hu : u ≤ N - k + 1) :
    ell k N u = (u.choose 2 : ℝ) + ((k : ℝ) - 1) * u := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + i + 1 := ⟨N - i - 1, by omega⟩
  have hi : 1 ≤ i := by omega
  unfold ell Cascade.g
  simp only [show M + i + 1 - 1 = M + i by omega, show i + 1 - 1 = i by omega]
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · -- `u = 0`: the cascade of `C(M+i, i)` is a single term
    rw [Nat.sub_zero]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have htop : Cascade.top (j + 1) ((M + (j + 1)).choose (j + 1)) = M + (j + 1) := by
      refine Cascade.top_eq (by omega) le_rfl ?_
      rw [Nat.choose_succ_succ']
      have := Nat.choose_pos (show j ≤ M + (j + 1) by omega)
      omega
    rw [Cascade.gcas_succ, htop, Nat.sub_self, Cascade.gcas_zero, Nat.add_zero,
      show j + 1 + 1 = j + 2 from rfl, Nat.choose_eq_zero_of_lt (show 0 < 2 by norm_num)]
    push_cast
    ring
  · obtain ⟨w, hw⟩ : ∃ w, M + 1 = u + w := ⟨M + 1 - u, by omega⟩
    have hwM : w ≤ M := by omega
    have hbig : M + 1 ≤ (M + i).choose i := succ_le_choose M i hi
    have h := gcas_hockey M w hwM i hi ((M + i).choose i - u) (by omega)
    have hR : ((Cascade.gcas i ((M + i).choose i - u) : ℕ) : ℝ) =
        (M + i + 1).choose (i + 1) + (w + 1).choose 2 - (M + 2).choose 2 := by
      have : ((Cascade.gcas i ((M + i).choose i - u) + (M + 2).choose 2 : ℕ) : ℝ) =
          (((M + i + 1).choose (i + 1) + (w + 1).choose 2 : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this; linarith
    rw [hR, Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two]
    have hw' : (M : ℝ) + 1 = u + w := by exact_mod_cast hw
    have hM : (M : ℝ) = u + w - 1 := by linarith
    push_cast
    rw [hM]
    ring

/-! ### Corollary `cor:BLew` -/

lemma choose_le_card_finset (N a b : ℕ) (hN : N = Fintype.card V) (ha : a ≤ N) :
    a.choose b ≤ Fintype.card (Finset V) := by
  rw [Fintype.card_finset, ← hN]
  exact (Nat.choose_le_two_pow a b).trans (Nat.pow_le_pow_right (by norm_num) ha)

/-- **Corollary `cor:BLew`, precise form.** Let `N = #V`, `2 ≤ k ≤ N`, `Y ⊆ C(V, k)` and
`u ≤ N - k + 1`. If Conjecture B holds for the complement `C(V,k) ∖ Y` at
`t = C(N-1, k-1) - u`, then Lew's inequality holds for `Y` at `u`. -/
theorem lew_of_B_compl {k : ℕ} (hk : 2 ≤ k) (hkN : k ≤ Fintype.card V)
    (Y : Finset (Finset V)) (hY : Y ⊆ powersetCard k univ) (u : ℕ)
    (hu : u ≤ Fintype.card V - k + 1)
    (hB : BAt (powersetCard k univ \ Y) k ((Fintype.card V - 1).choose (k - 1) - u)) :
    LewAt Y k u := by
  intro hu'
  set N := Fintype.card V with hN
  set T := (N - 1).choose (k - 1) with hT
  have hTu : u ≤ T := by
    have h1 := succ_le_choose (N - k) (k - 1) (by omega)
    rw [show N - k + (k - 1) = N - 1 by omega, ← hT] at h1
    omega
  have ht : T - u ≤ Fintype.card (Finset V) :=
    (Nat.sub_le _ _).trans (choose_le_card_finset N _ _ hN (Nat.sub_le _ _))
  have hdual := complement_duality k (by omega) hkN (powersetCard k univ \ Y) sdiff_subset
    (T - u) u (by rw [← hN, ← hT]; omega) ht hu'
  rw [Finset.sdiff_sdiff_eq_self hY] at hdual
  have hb := hB ht
  unfold St at hb ⊢
  rw [hdual] at hb
  have hXc : ((#(powersetCard k univ \ Y) : ℕ) : ℝ) = N.choose k - #Y := by
    rw [card_sdiff_of_subset hY, card_powersetCard, card_univ,
      Nat.cast_sub (by have := card_le_card hY; rwa [card_powersetCard, card_univ] at this)]
  have hell := ell_eq hk hkN hu
  unfold ell at hell
  rw [← hT] at hell
  rw [hXc] at hb
  linarith

/-! ### Enlarging the vertex set -/

lemma laplacian_map {W : Type} [Fintype W] [LinearOrder W] (e : V ↪o W)
    (Y : Finset (Finset V)) (G G' : Finset V) :
    laplacian (Y.map (mapEmbedding e.toEmbedding).toEmbedding)
      ((mapEmbedding e.toEmbedding) G) ((mapEmbedding e.toEmbedding) G') = laplacian Y G G' := by
  simp only [laplacian_apply, sum_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
    bdry_map e.toEmbedding (fun a b => e.lt_iff_lt)]

/-- The spectral projection: `S_u = tr (P A)` for an orthogonal projection `P` of trace `u`. -/
lemma exists_proj_topSum {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (u : ℕ) (hu : u ≤ Fintype.card ι) :
    ∃ P : Matrix ι ι ℝ, Pᵀ = P ∧ P * P = P ∧ P.trace = u ∧
      (P * A).trace = ∑ i : Fin u, hA.eigenvalues₀ (Fin.castLE hu i) := by
  set e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let f : Fin u ↪ ι := ⟨fun i => e (Fin.castLE hu i),
    fun a b hab => Fin.castLE_injective hu (e.injective hab)⟩
  obtain ⟨P, hPs, hPi, hPt, hPA⟩ := exists_proj hA (univ.map f)
  rw [card_map, card_univ, Fintype.card_fin] at hPt
  refine ⟨P, hPs, hPi, hPt, ?_⟩
  rw [hPA, sum_map]
  exact sum_congr rfl fun i _ => eigenvalues_equiv hA _

/-- **Enlarging the vertex set does not decrease `S_u`.** For an order embedding `e : V ↪o W`,
`S_u(Y) ≤ S_u(e(Y))`. -/
theorem St_le_map {W : Type} [Fintype W] [LinearOrder W] (e : V ↪o W) (Y : Finset (Finset V))
    (u : ℕ) (hu : u ≤ Fintype.card (Finset V)) (hu' : u ≤ Fintype.card (Finset W)) :
    St Y u hu ≤ St (Y.map (mapEmbedding e.toEmbedding).toEmbedding) u hu' := by
  set φ := mapEmbedding e.toEmbedding with hφ
  set Y' := Y.map φ.toEmbedding
  set Φ : Matrix (Finset W) (Finset V) ℝ := Matrix.of fun H G => if H = φ G then 1 else 0 with hΦ
  have hΦΦ : Φᵀ * Φ = 1 := by
    ext G G'
    rw [Matrix.mul_apply]
    simp only [hΦ, transpose_apply, of_apply]
    by_cases h : G = G'
    · subst h; rw [one_apply_eq]; simp
    · rw [one_apply_ne h]; simp [φ.injective.ne h, Ne.symm h]
  have hconj : Φᵀ * laplacian Y' * Φ = laplacian Y := by
    ext G G'
    simp only [hΦ, Matrix.mul_apply, transpose_apply, of_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, sum_ite_eq', sum_ite_eq, mem_univ, if_true]
    exact laplacian_map e Y G G'
  obtain ⟨P, hPs, hPi, hPt, hPA⟩ := exists_proj_topSum (laplacian_isHermitian Y) u hu
  set P' := Φ * P * Φᵀ with hP'
  have hP's : P'ᵀ = P' := by
    rw [hP', transpose_mul, transpose_mul, transpose_transpose, hPs, Matrix.mul_assoc]
  have hP'i : P' * P' = P' := by
    rw [hP']
    calc Φ * P * Φᵀ * (Φ * P * Φᵀ) = Φ * P * (Φᵀ * Φ) * P * Φᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Φ * (P * P) * Φᵀ := by rw [hΦΦ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Φ * P * Φᵀ := by rw [hPi]
  have hP't : P'.trace = u := by
    rw [hP', trace_mul_comm, ← Matrix.mul_assoc, hΦΦ, Matrix.one_mul, hPt]
  have htr : (P' * laplacian Y').trace = (P * laplacian Y).trace := by
    rw [← hconj, hP']
    calc (Φ * P * Φᵀ * laplacian Y').trace = (Φ * (P * Φᵀ * laplacian Y')).trace := by
          simp only [Matrix.mul_assoc]
      _ = (P * Φᵀ * laplacian Y' * Φ).trace := by
          rw [trace_mul_comm]
      _ = (P * (Φᵀ * laplacian Y' * Φ)).trace := by simp only [Matrix.mul_assoc]
  have h := trace_mul_le_topSum0 (laplacian_isHermitian Y') P' (qf_proj_nonneg hP's hP'i)
    (qf_proj_le hP's hP'i) u hu' hP't
  rw [htr, hPA] at h
  exact h

/-- **Corollary `cor:BLew`: Conjecture B implies Lew's conjecture.** -/
theorem lew_of_conjB {k : ℕ} (hk : 2 ≤ k) (hB : ConjectureB k) : LewConjecture k := by
  intro V _ _ Y hY u hu
  set n := Fintype.card V
  set N := n + u + k with hN
  let e : V ↪o Fin N := (Fintype.orderIsoFinOfCardEq V rfl).symm.toOrderEmbedding.trans
    (Fin.castLEOrderEmb (by omega))
  set Y' := Y.map (mapEmbedding e.toEmbedding).toEmbedding
  have hcardW : Fintype.card (Fin N) = N := Fintype.card_fin N
  have hY'k : Y' ⊆ powersetCard k univ := by
    intro F hF
    simp only [Y', mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply] at hF
    obtain ⟨F0, hF0, rfl⟩ := hF
    rw [mem_powersetCard, card_map]; exact ⟨subset_univ _, hY F0 hF0⟩
  have hu' : u ≤ Fintype.card (Finset (Fin N)) := by
    rw [Fintype.card_finset, hcardW]
    exact (Nat.lt_two_pow_self (n := u)).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlew := lew_of_B_compl (V := Fin N) hk (by rw [hcardW]; omega) Y' hY'k u
    (by rw [hcardW]; omega) ?_ hu'
  · have h1 := St_le_map e Y u hu hu'
    have hcY : #Y' = #Y := card_map _
    rw [hcY] at hlew
    linarith
  · refine hB (Fin N) _ (fun F hF => (mem_powersetCard.1 (mem_sdiff.1 hF).1).2) _ ?_
    -- `t = C(N-1, k-1) - u ≥ 1`
    rw [hcardW]
    have h1 := succ_le_choose (N - k) (k - 1) (by omega)
    rw [show N - k + (k - 1) = N - 1 by omega] at h1
    omega

/-! ### Theorem `thm:lewcases` (i): the second-moment cases -/

variable {𝓕 : Finset (Finset V)} {k : ℕ}

lemma lew_zero : LewAt 𝓕 k 0 := by
  intro hu; rw [St_zero]; simp

lemma lew_one (h𝓕 : ∀ F ∈ 𝓕, #F = k) (hk : 1 ≤ k) : LewAt 𝓕 k 1 := by
  intro hu
  have hn : 0 < Fintype.card (Finset V) := hu
  have h := lambda_one_le 𝓕 k h𝓕 hk hn
  unfold St
  rw [Fin.sum_univ_one]
  have : Fin.castLE hu (0 : Fin 1) = ⟨0, hn⟩ := rfl
  rw [this, Nat.choose_eq_zero_of_lt (by norm_num : 1 < 2)]
  push_cast
  linarith

lemma lew_of_card_le (h𝓕 : ∀ F ∈ 𝓕, #F = k) (hk : 1 ≤ k) {t : ℕ} (htf : #𝓕 ≤ t) :
    LewAt 𝓕 k t := by
  intro ht
  have h1 := St_le_trace h𝓕 hk t ht
  have h2 : (#𝓕 : ℝ) ≤ t := by exact_mod_cast htf
  have h3 : (0 : ℝ) ≤ t.choose 2 := Nat.cast_nonneg _
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-- **Note 10 Proposition 3.1.** If `t ≥ 2` and `2e ≤ 2(t-1) f`, Lew's inequality holds at `t`. -/
theorem lew_of_two_adjPairs_le (h𝓕 : ∀ F ∈ 𝓕, #F = k) (hk : 1 ≤ k) {t : ℕ} (ht2 : 2 ≤ t)
    (he : 2 * adjPairs 𝓕 ≤ 2 * (t - 1) * #𝓕) : LewAt 𝓕 k t := by
  rcases le_or_gt #𝓕 t with htf | htf
  · exact lew_of_card_le h𝓕 hk htf
  intro ht
  have h1 := gram_bound h𝓕 t ht htf.le
  set f : ℝ := (#𝓕 : ℝ) with hfdef
  have hft : (t : ℝ) < f := by rw [hfdef]; exact_mod_cast htf
  have ht2' : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have hf0 : 0 < f := by linarith
  have he' : 2 * (adjPairs 𝓕 : ℝ) ≤ 2 * ((t : ℝ) - 1) * f := by
    have : ((2 * (t - 1) * #𝓕 : ℕ) : ℝ) = 2 * ((t : ℝ) - 1) * f := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this]; exact_mod_cast he
  set x := f - t with hx
  have harg : (t : ℝ) * (f - t) / f * (2 * adjPairs 𝓕) ≤ 2 * t * (t - 1) * x := by
    have hx0 : 0 ≤ (t : ℝ) * (f - t) / f := div_nonneg (by nlinarith) hf0.le
    calc (t : ℝ) * (f - t) / f * (2 * adjPairs 𝓕) ≤ t * (f - t) / f * (2 * (t - 1) * f) :=
          mul_le_mul_of_nonneg_left he' hx0
      _ = 2 * t * (t - 1) * x := by rw [hx]; field_simp
  have hc2 : ((t.choose 2 : ℕ) : ℝ) = t * (t - 1) / 2 := Nat.cast_choose_two ℝ t
  have hsq : √((t : ℝ) * (f - t) / f * (2 * adjPairs 𝓕)) ≤ x + t * (t - 1) / 2 := by
    refine (Real.sqrt_le_sqrt harg).trans (sqrt_le_of_le_sq (by nlinarith) ?_)
    nlinarith [sq_nonneg (x - t * (t - 1) / 2)]
  rw [hc2]
  have e : (k : ℝ) * t + (x + t * (t - 1) / 2) = f + t * (t - 1) / 2 + ((k : ℝ) - 1) * t := by
    rw [hx]; ring
  linarith

/-- **The small-`f` check at `t = 2`** (computer-assisted part of Theorem `thm:lewcases` (i),
not formalized): every family of `k`-sets with `2e ≤ k f` and `4 ≤ f ≤ fmax` satisfies Lew's
inequality at `t = 2`. The paper checks this by exhaustive enumeration for `(k, fmax) = (3, 5)`
and `(4, 7)` (ridge-connected families; Lew's inequality is preserved by unions without common
`(k-1)`-faces). -/
def LewSmallCheck (k fmax : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V] (Y : Finset (Finset V)),
    (∀ F ∈ Y, #F = k) → 2 * adjPairs Y ≤ k * #Y → 4 ≤ #Y → #Y ≤ fmax → LewAt Y k 2

/-- Lew at `t = 2` from the Gram bound when `2e ≤ c f` and `2 c x ≤ (x + 1)²` for `x = f - 2`, or
when `f = 3` (using `2e ≤ f (f-1)`). -/
lemma lew_two_of (h𝓕 : ∀ F ∈ 𝓕, #F = k) (hk : 1 ≤ k) (c : ℝ) (hc0 : 0 ≤ c)
    (he : 2 * (adjPairs 𝓕 : ℝ) ≤ c * #𝓕)
    (hx : 2 * c * ((#𝓕 : ℝ) - 2) ≤ ((#𝓕 : ℝ) - 2 + 1) ^ 2) : LewAt 𝓕 k 2 := by
  rcases le_or_gt #𝓕 2 with htf | htf
  · exact lew_of_card_le h𝓕 hk htf
  intro ht
  have h1 := gram_bound h𝓕 2 ht htf.le
  set f : ℝ := (#𝓕 : ℝ) with hfdef
  have hf3 : (3 : ℝ) ≤ f := by rw [hfdef]; exact_mod_cast htf
  have harg : (2 : ℝ) * (f - 2) / f * (2 * adjPairs 𝓕) ≤ 2 * c * (f - 2) := by
    have hx0 : 0 ≤ (2 : ℝ) * (f - 2) / f := div_nonneg (by linarith) (by linarith)
    calc (2 : ℝ) * (f - 2) / f * (2 * adjPairs 𝓕) ≤ 2 * (f - 2) / f * (c * f) :=
          mul_le_mul_of_nonneg_left he hx0
      _ = 2 * c * (f - 2) := by field_simp
  have hsq : √((2 : ℝ) * (f - 2) / f * (2 * adjPairs 𝓕)) ≤ f - 2 + 1 :=
    (Real.sqrt_le_sqrt harg).trans (sqrt_le_of_le_sq (by linarith) hx)
  push_cast at h1 ⊢
  norm_num
  linarith

lemma lew_two_f3 (h𝓕 : ∀ F ∈ 𝓕, #F = k) (hk : 1 ≤ k) (hf : #𝓕 = 3) : LewAt 𝓕 k 2 := by
  have h2 := two_adjPairs_le 𝓕
  rw [hf] at h2
  refine lew_two_of h𝓕 hk 2 (by norm_num) ?_ ?_
  · rw [hf]; push_cast at h2 ⊢; linarith
  · rw [hf]; norm_num

/-- **Theorem `thm:lewcases` (i), dimension 2.** Every pure 2-complex with `e ≤ 3f/2` (in
particular every 2-dimensional pseudomanifold) satisfies Lew's conjecture at every `t`, assuming
the small-`f` check `LewSmallCheck 3 5`. -/
theorem lew_dim2 (hsmall : LewSmallCheck 3 5) (h𝓕 : ∀ F ∈ 𝓕, #F = 3)
    (he : 2 * adjPairs 𝓕 ≤ 3 * #𝓕) (t : ℕ) : LewAt 𝓕 3 t := by
  rcases Nat.lt_or_ge t 3 with ht | ht
  · interval_cases t
    · exact lew_zero
    · exact lew_one h𝓕 (by norm_num)
    · rcases Nat.lt_or_ge #𝓕 4 with hf | hf
      · rcases Nat.lt_or_ge #𝓕 3 with hf' | hf'
        · exact lew_of_card_le h𝓕 (by norm_num) (by omega)
        · exact lew_two_f3 h𝓕 (by norm_num) (by omega)
      rcases Nat.lt_or_ge #𝓕 6 with hf6 | hf6
      · exact hsmall V 𝓕 h𝓕 he hf (by omega)
      · refine lew_two_of h𝓕 (by norm_num) 3 (by norm_num) (by exact_mod_cast he) ?_
        have : (6 : ℝ) ≤ #𝓕 := by exact_mod_cast hf6
        nlinarith [mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 this)]
  · exact lew_of_two_adjPairs_le h𝓕 (by norm_num) (by omega) (by
      have : 3 * #𝓕 ≤ 2 * (t - 1) * #𝓕 := Nat.mul_le_mul_right _ (by omega)
      omega)

/-- **Theorem `thm:lewcases` (i), dimension 3.** Every pure 3-complex with `e ≤ 2f` (in particular
every 3-dimensional pseudomanifold) satisfies Lew's conjecture at every `t`, assuming the small-`f`
check `LewSmallCheck 4 7`. -/
theorem lew_dim3 (hsmall : LewSmallCheck 4 7) (h𝓕 : ∀ F ∈ 𝓕, #F = 4)
    (he : 2 * adjPairs 𝓕 ≤ 4 * #𝓕) (t : ℕ) : LewAt 𝓕 4 t := by
  rcases Nat.lt_or_ge t 3 with ht | ht
  · interval_cases t
    · exact lew_zero
    · exact lew_one h𝓕 (by norm_num)
    · rcases Nat.lt_or_ge #𝓕 4 with hf | hf
      · rcases Nat.lt_or_ge #𝓕 3 with hf' | hf'
        · exact lew_of_card_le h𝓕 (by norm_num) (by omega)
        · exact lew_two_f3 h𝓕 (by norm_num) (by omega)
      rcases Nat.lt_or_ge #𝓕 8 with hf8 | hf8
      · exact hsmall V 𝓕 h𝓕 he hf (by omega)
      · refine lew_two_of h𝓕 (by norm_num) 4 (by norm_num) (by exact_mod_cast he) ?_
        have : (8 : ℝ) ≤ #𝓕 := by exact_mod_cast hf8
        nlinarith [mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 this)]
  · exact lew_of_two_adjPairs_le h𝓕 (by norm_num) (by omega) (by
      have : 4 * #𝓕 ≤ 2 * (t - 1) * #𝓕 := Nat.mul_le_mul_right _ (by omega)
      omega)

/-! ### Theorem `thm:lewcases` (ii): coherently orientable complexes -/

/-- A coherent orientation: signs `ε_F = ±1` such that whenever two distinct facets share a
`(k-1)`-face `G`, the induced orientations of `G` are opposite: `ε_F b_F(G) + ε_{F'} b_{F'}(G) = 0`. -/
def CoherentOrientation (𝓕 : Finset (Finset V)) (ε : Finset V → ℝ) : Prop :=
  (∀ F ∈ 𝓕, ε F = 1 ∨ ε F = -1) ∧
    ∀ F ∈ 𝓕, ∀ F' ∈ 𝓕, F ≠ F' → ∀ G, IsCofacet G F → IsCofacet G F' →
      ε F * bdry F G + ε F' * bdry F' G = 0

lemma coherent_gram {ε : Finset V → ℝ} (hε : CoherentOrientation 𝓕 ε) {F F' : Finset V}
    (hF : F ∈ 𝓕) (hF' : F' ∈ 𝓕) (hne : F ≠ F') :
    ε F * ε F' * ((bdryMat 𝓕)ᵀ * bdryMat 𝓕) F F' = -(((bdryMat 𝓕)ᵀ * bdryMat 𝓕) F F') ^ 2 := by
  rw [gram_sq hF hF' hne, gram_of_mem hF hF', mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun G _ => ?_
  have hb := (bdry_isBoundaryLike : IsBoundaryLike (bdry : Finset V → Finset V → ℝ))
  by_cases h1 : IsCofacet G F
  · by_cases h2 : IsCofacet G F'
    · have hc := hε.2 F hF F' hF' hne G h1 h2
      have hεF' : ε F' * ε F' = 1 := by rcases hε.1 F' hF' with h | h <;> rw [h] <;> norm_num
      have hi1 : ind G F = 1 := by unfold ind; rw [if_pos h1]
      have hi2 : ind G F' = 1 := by unfold ind; rw [if_pos h2]
      have hbF' : bdry F' G * bdry F' G = 1 := by rw [b_mul_self hb, hi2]
      have : ε F * bdry F G = -(ε F' * bdry F' G) := by linarith
      rw [hi1, hi2]
      calc ε F * ε F' * (bdry F G * bdry F' G) = (ε F * bdry F G) * (ε F' * bdry F' G) := by ring
        _ = -((ε F' * ε F') * (bdry F' G * bdry F' G)) := by rw [this]; ring
        _ = -(1 * 1) := by rw [hεF', hbF']
    · have : ind G F' = 0 := by unfold ind; rw [if_neg h2]
      rw [this, b_eq_zero hb h2]; ring
  · have : ind G F = 0 := by unfold ind; rw [if_neg h1]
    rw [this, b_eq_zero hb h1]; ring

/-- Eigenvalue facts: `∑ λ_j² = ∑ A_{ij}²`. -/
lemma sum_eigenvalues₀_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) : ∑ j, hA.eigenvalues₀ j ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  obtain ⟨hUU, hUU', hAU⟩ := Brouwer.spectral_real hA
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  have hsym : ∀ i j, A i j = A j i := fun i j => by
    have := congrFun (congrFun hA.eq i) j
    simpa [conjTranspose_apply] using this.symm
  have h1 : (A * A).trace = ∑ i, ∑ j, A i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sq, hsym j i]
  have e1 : A * A = U * (diagonal hA.eigenvalues * diagonal hA.eigenvalues) * Uᵀ := by
    conv_lhs => rw [hAU]
    calc U * diagonal hA.eigenvalues * Uᵀ * (U * diagonal hA.eigenvalues * Uᵀ)
        = U * diagonal hA.eigenvalues * (Uᵀ * U) * diagonal hA.eigenvalues * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal hA.eigenvalues * diagonal hA.eigenvalues) * Uᵀ := by
          rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h2 : (A * A).trace = ∑ m, hA.eigenvalues m ^ 2 := by
    rw [e1, trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, diagonal_mul_diagonal,
      trace_diagonal]
    exact sum_congr rfl fun m _ => by rw [sq]
  rw [← h1, h2]
  set e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _) with he
  rw [← Equiv.sum_comp e (fun m => hA.eigenvalues m ^ 2)]
  exact sum_congr rfl fun j _ => by simp only [he, eigenvalues_equiv]

/-- The smallest eigenvalue is at most every Rayleigh quotient. -/
lemma eigenvalues₀_last_le {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (n : ℕ) (hn : n + 1 = Fintype.card ι) (w : ι → ℝ)
    (hw : ∑ i, w i ^ 2 = 1) : hA.eigenvalues₀ ⟨n, by omega⟩ ≤ qf A w := by
  obtain ⟨hUU, hUU', hAU⟩ := Brouwer.spectral_real hA
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  set c : ι → ℝ := Uᵀ *ᵥ w with hc
  have hq : qf A w = ∑ m, hA.eigenvalues m * c m ^ 2 := by
    have : qf A w = qf (diagonal hA.eigenvalues) c := by
      rw [hc, ← qf_conj, transpose_transpose, ← hAU]
    rw [this, qf_eq_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_eq_single m (fun j _ hj => by rw [diagonal_apply_ne _ (Ne.symm hj)]; ring)
      (by simp), diagonal_apply_eq]
    ring
  have hc1 : ∑ m, c m ^ 2 = 1 := by
    rw [← qf_one, hc, ← qf_conj, transpose_transpose, Matrix.mul_one, hUU', qf_one, hw]
  have hmin : ∀ m, hA.eigenvalues₀ ⟨n, by omega⟩ ≤ hA.eigenvalues m := by
    intro m
    obtain ⟨j, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin _) :
      Fin (Fintype.card ι) ≃ ι).surjective m
    rw [eigenvalues_equiv]
    exact hA.eigenvalues₀_antitone (Fin.le_iff_val_le_val.2 (by have := j.isLt; simp; omega))
  rw [hq]
  calc hA.eigenvalues₀ ⟨n, by omega⟩ = ∑ m, hA.eigenvalues₀ ⟨n, by omega⟩ * c m ^ 2 := by
        rw [← mul_sum, hc1, mul_one]
    _ ≤ ∑ m, hA.eigenvalues m * c m ^ 2 :=
        sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hmin m) (sq_nonneg _)

/-- **Top-`t` sum of a matrix with a very negative direction.** If `B` is symmetric, `w` is a
unit vector with `wᵀ B w ≤ -c ≤ 0`, and `t < n`, then `λ₁ + ⋯ + λ_t ≤ √(t (∑ B_{ij}² - c²))`. -/
lemma topSum_le_of_negative {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ}
    (hB : B.IsHermitian) (c : ℝ) (hc : 0 ≤ c) (w : ι → ℝ) (hw : ∑ i, w i ^ 2 = 1)
    (hBw : qf B w ≤ -c) (t : ℕ) (ht : t < Fintype.card ι) :
    ∑ i : Fin t, hB.eigenvalues₀ (Fin.castLE ht.le i) ≤
      √(t * (∑ i, ∑ j, B i j ^ 2 - c ^ 2)) := by
  obtain ⟨n, hn1⟩ : ∃ n, n + 1 = Fintype.card ι := ⟨Fintype.card ι - 1, by omega⟩
  have hlmin : hB.eigenvalues₀ ⟨n, by omega⟩ ≤ -c :=
    (eigenvalues₀_last_le hB n hn1 w hw).trans hBw
  have hlsq : c ^ 2 ≤ hB.eigenvalues₀ ⟨n, by omega⟩ ^ 2 := by nlinarith
  have hCS : (∑ i : Fin t, hB.eigenvalues₀ (Fin.castLE ht.le i)) ^ 2 ≤
      t * ∑ i : Fin t, hB.eigenvalues₀ (Fin.castLE ht.le i) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin t)))
      (f := fun i => hB.eigenvalues₀ (Fin.castLE ht.le i))
    simpa using this
  have hQ : ∑ i : Fin t, hB.eigenvalues₀ (Fin.castLE ht.le i) ^ 2 +
      hB.eigenvalues₀ ⟨n, by omega⟩ ^ 2 ≤ ∑ j, hB.eigenvalues₀ j ^ 2 := by
    let f : Fin t ↪ Fin (Fintype.card ι) := ⟨Fin.castLE ht.le, Fin.castLE_injective _⟩
    have hnot : (⟨n, by omega⟩ : Fin (Fintype.card ι)) ∉ univ.map f := by
      simp only [mem_map, mem_univ, true_and, not_exists]
      intro i h
      have := congrArg Fin.val h
      simp only [f, Function.Embedding.coeFn_mk, Fin.coe_castLE] at this
      have := i.isLt
      omega
    have := sum_le_sum_of_subset_of_nonneg (subset_univ (insert ⟨n, by omega⟩ (univ.map f)))
      (f := fun j => hB.eigenvalues₀ j ^ 2) (fun j _ _ => sq_nonneg _)
    rw [sum_insert hnot, sum_map] at this
    simp only [f, Function.Embedding.coeFn_mk] at this
    linarith
  rw [sum_eigenvalues₀_sq hB] at hQ
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hQ' : t * ∑ i : Fin t, hB.eigenvalues₀ (Fin.castLE ht.le i) ^ 2 ≤
      t * (∑ i, ∑ j, B i j ^ 2 - c ^ 2) := mul_le_mul_of_nonneg_left (by linarith) ht0
  rcases le_or_gt (∑ i : Fin t, hB.eigenvalues₀ (Fin.castLE ht.le i)) 0 with hS | hS
  · exact hS.trans (Real.sqrt_nonneg _)
  · calc ∑ i : Fin t, hB.eigenvalues₀ (Fin.castLE ht.le i)
        = √((∑ i : Fin t, hB.eigenvalues₀ (Fin.castLE ht.le i)) ^ 2) := (Real.sqrt_sq hS.le).symm
      _ ≤ √(t * (∑ i, ∑ j, B i j ^ 2 - c ^ 2)) := Real.sqrt_le_sqrt (hCS.trans hQ')

lemma proj_diag_nonneg {ι : Type*} [Fintype ι] {R : Matrix ι ι ℝ} (hRs : Rᵀ = R)
    (hRi : R * R = R) (i : ι) : 0 ≤ R i i := by
  have := congrFun (congrFun hRi i) i
  rw [Matrix.mul_apply] at this
  rw [← this]
  refine sum_nonneg fun j _ => ?_
  have h : R j i = R i j := by
    have := congrFun (congrFun hRs i) j; rw [transpose_apply] at this; exact this
  rw [h]; exact mul_self_nonneg _

local notation "𝓜" => (bdryMat 𝓕)ᵀ * bdryMat 𝓕

/-- **Orientation bound** (proof of Theorem `thm:lewcases` (ii)): for a coherently oriented
family and `t < 2^N`, `S_t ≤ k t + √(t (2e - (2e/f)²))`. -/
theorem oriented_bound (h𝓕 : ∀ F ∈ 𝓕, #F = k) {ε : Finset V → ℝ}
    (hε : CoherentOrientation 𝓕 ε) (hne : 𝓕.Nonempty) (t : ℕ)
    (ht : t < Fintype.card (Finset V)) :
    St 𝓕 t ht.le ≤ k * t +
      √(t * (2 * adjPairs 𝓕 - (2 * adjPairs 𝓕 / #𝓕 : ℝ) ^ 2)) := by
  set D : Matrix (Finset V) (Finset V) ℝ :=
    diagonal fun F => if F ∈ 𝓕 then (k : ℝ) else 0 with hD
  have hBs : (𝓜 - D).IsHermitian := (gram_isHermitian 𝓕).sub (isHermitian_diagonal _)
  have hM0 : ∀ F F', F ∉ 𝓕 → (𝓜) F F' = 0 := fun F F' hF => by
    rw [gram_apply']; exact sum_eq_zero fun G _ => by rw [bdryMat_of_notMem hF, zero_mul]
  have hM0' : ∀ F F', F' ∉ 𝓕 → (𝓜) F F' = 0 := fun F F' hF => by
    rw [gram_apply']; exact sum_eq_zero fun G _ => by rw [bdryMat_of_notMem hF, mul_zero]
  have hBoff : ∀ F F', F ≠ F' → (𝓜 - D) F F' = (𝓜) F F' := fun F F' h => by
    rw [Matrix.sub_apply, hD, diagonal_apply_ne _ h, sub_zero]
  have hBdiag : ∀ F, (𝓜 - D) F F = 0 := fun F => by
    rw [Matrix.sub_apply, hD, diagonal_apply_eq]
    by_cases hF : F ∈ 𝓕
    · rw [if_pos hF, gram_of_mem hF hF]
      simp only [b_mul_self bdry_isBoundaryLike, sum_ind, h𝓕 F hF, sub_self]
    · rw [if_neg hF, hM0 F F hF, sub_zero]
  -- `∑ B² = 2e`
  have hrow2 : ∀ F, ∑ F', (𝓜 - D) F F' ^ 2 =
      if F ∈ 𝓕 then ∑ F' ∈ 𝓕.erase F, (𝓜) F F' ^ 2 else 0 := by
    intro F
    by_cases hF : F ∈ 𝓕
    · rw [if_pos hF]
      refine (sum_subset (subset_univ (𝓕.erase F)) (f := fun F' => (𝓜 - D) F F' ^ 2)
        (fun F' _ hF' => ?_)).symm.trans (sum_congr rfl fun F' hF' => ?_)
      · rw [mem_erase, not_and_or, not_not] at hF'
        rcases hF' with h | h
        · rw [h, hBdiag]; ring
        · rw [hBoff F F' (fun h' => h (h' ▸ hF)), hM0' F F' h]; ring
      · rw [hBoff F F' (ne_of_mem_erase hF').symm]
    · rw [if_neg hF]
      exact sum_eq_zero fun F' _ => by
        by_cases h : F = F'
        · rw [← h, hBdiag]; ring
        · rw [hBoff F F' h, hM0 F F' hF]; ring
  have hB2 : ∑ F, ∑ F', (𝓜 - D) F F' ^ 2 = 2 * adjPairs 𝓕 := by
    rw [← offdiag_gram_sq, sum_congr rfl fun F _ => hrow2 F, sum_ite_mem, univ_inter]
  -- the Rayleigh vector `w_F = ε_F / √f`
  set f : ℝ := (#𝓕 : ℝ) with hfdef
  have hf0 : 0 < f := by rw [hfdef]; exact_mod_cast card_pos.2 hne
  have hs : √f * √f = f := Real.mul_self_sqrt hf0.le
  have hsf : √f ≠ 0 := by positivity
  set w : Finset V → ℝ := fun F => if F ∈ 𝓕 then ε F / √f else 0 with hw
  have hεsq : ∀ F ∈ 𝓕, ε F ^ 2 = 1 := fun F hF => by
    rcases hε.1 F hF with h | h <;> rw [h] <;> norm_num
  have hw1 : ∑ F, w F ^ 2 = 1 := by
    have : ∀ F, w F ^ 2 = if F ∈ 𝓕 then 1 / f else 0 := fun F => by
      by_cases hF : F ∈ 𝓕
      · simp only [hw, if_pos hF]
        rw [div_pow, hεsq F hF, Real.sq_sqrt hf0.le]
      · simp only [hw, if_neg hF]; ring
    rw [sum_congr rfl fun F _ => this F, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← hfdef]
    field_simp
  have hrowq : ∀ F, ∑ F', w F * (𝓜 - D) F F' * w F' =
      if F ∈ 𝓕 then ∑ F' ∈ 𝓕.erase F, -((𝓜) F F') ^ 2 / f else 0 := by
    intro F
    by_cases hF : F ∈ 𝓕
    · rw [if_pos hF]
      refine (sum_subset (subset_univ (𝓕.erase F)) (f := fun F' => w F * (𝓜 - D) F F' * w F')
        (fun F' _ hF' => ?_)).symm.trans (sum_congr rfl fun F' hF' => ?_)
      · rw [mem_erase, not_and_or, not_not] at hF'
        rcases hF' with h | h
        · rw [h, hBdiag]; ring
        · simp only [hw, if_neg h]; ring
      · have hF'm := mem_of_mem_erase hF'
        have hne' := (ne_of_mem_erase hF').symm
        simp only [hw, if_pos hF, if_pos hF'm]
        rw [hBoff F F' hne']
        have hc := coherent_gram hε hF hF'm hne'
        calc ε F / √f * (𝓜) F F' * (ε F' / √f) = (ε F * ε F' * (𝓜) F F') / (√f * √f) := by
              ring
          _ = -((𝓜) F F') ^ 2 / f := by rw [hc, hs]
    · rw [if_neg hF]
      exact sum_eq_zero fun F' _ => by simp only [hw, if_neg hF]; ring
  have hBw : qf (𝓜 - D) w = -(2 * adjPairs 𝓕 / f) := by
    rw [qf_eq_sum, sum_congr rfl fun F _ => hrowq F, sum_ite_mem, univ_inter, ← offdiag_gram_sq]
    simp only [neg_div, sum_neg_distrib, ← sum_div]
  -- Ky Fan split `M = D + B`
  have hc0 : 0 ≤ 2 * (adjPairs 𝓕 : ℝ) / f := by positivity
  have htop := topSum_le_of_negative hBs (2 * adjPairs 𝓕 / f) hc0 w hw1 (le_of_eq hBw) t ht
  rw [hB2] at htop
  unfold St
  rw [topSum_laplacian_eq_gram]
  refine sum_eigenvalues₀_le _ t ht.le _ fun R hRs hRi hRt => ?_
  have hsplit : (R * 𝓜).trace = (R * D).trace + (R * (𝓜 - D)).trace := by
    rw [← trace_add, ← Matrix.mul_add, add_sub_cancel]
  have hRD : (R * D).trace ≤ k * t := by
    rw [← hRt]
    simp only [Matrix.trace, Matrix.diag, hD, mul_diagonal, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have := proj_diag_nonneg hRs hRi i
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    split_ifs <;> nlinarith
  have hRB := trace_mul_le_topSum0 hBs R (qf_proj_nonneg hRs hRi) (qf_proj_le hRs hRi) t ht.le hRt
  rw [hsplit]
  linarith

/-- `2e - (2e)²/f² ≤ f²/4`. -/
lemma amgm_quarter (E f : ℝ) (hf : 0 < f) : E - (E / f) ^ 2 ≤ f ^ 2 / 4 := by
  have : E - (E / f) ^ 2 = f ^ 2 / 4 - (E / f - f / 2) ^ 2 := by field_simp; ring
  rw [this]; nlinarith [sq_nonneg (E / f - f / 2)]

/-- **Theorem `thm:lewcases` (ii), `t ≤ 4`.** Every coherently orientable complex satisfies Lew's
inequality at every `t ≤ 4`, in every dimension. -/
theorem lew_oriented_le4 (h𝓕 : ∀ F ∈ 𝓕, #F = k) (hk : 1 ≤ k) {ε : Finset V → ℝ}
    (hε : CoherentOrientation 𝓕 ε) {t : ℕ} (ht4 : t ≤ 4) : LewAt 𝓕 k t := by
  rcases le_or_gt #𝓕 t with htf | htf
  · exact lew_of_card_le h𝓕 hk htf
  rcases Nat.lt_or_ge t 2 with ht2 | ht2
  · interval_cases t
    · exact lew_zero
    · exact lew_one h𝓕 hk
  by_cases h23 : t = 2 ∧ #𝓕 = 3
  · rw [h23.1]; exact lew_two_f3 h𝓕 hk h23.2
  intro ht
  have hne : 𝓕.Nonempty := card_pos.1 (by omega)
  have htlt : t < Fintype.card (Finset V) := by
    have := card_le_univ 𝓕
    omega
  have h1 := oriented_bound h𝓕 hε hne t htlt
  set f : ℝ := (#𝓕 : ℝ) with hfdef
  have hf0 : 0 < f := by rw [hfdef]; exact_mod_cast card_pos.2 hne
  have hft : (t : ℝ) + 1 ≤ f := by rw [hfdef]; exact_mod_cast htf
  have hq := amgm_quarter (2 * adjPairs 𝓕) f hf0
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hsq : √(t * (2 * adjPairs 𝓕 - (2 * adjPairs 𝓕 / f : ℝ) ^ 2)) ≤ √(t * (f ^ 2 / 4)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hq ht0)
  -- `√t f/2 ≤ f - t + C(t,2)`
  have hc2 : ((t.choose 2 : ℕ) : ℝ) = t * (t - 1) / 2 := Nat.cast_choose_two ℝ t
  have hmain : √(t * (f ^ 2 / 4)) ≤ f - t + t * (t - 1) / 2 := by
    refine sqrt_le_of_le_sq ?_ ?_
    · interval_cases t <;> norm_num at hft ⊢ <;> linarith
    · interval_cases t
      · -- `t = 2`, `f ≥ 4`
        have hf4 : (4 : ℝ) ≤ f := by
          have : 4 ≤ #𝓕 := by omega
          rw [hfdef]; exact_mod_cast this
        norm_num; nlinarith [mul_nonneg (sub_nonneg.2 hf4) (sub_nonneg.2 hf4)]
      · norm_num; nlinarith
      · norm_num; nlinarith
  have hSt : St 𝓕 t ht = St 𝓕 t htlt.le := rfl
  rw [hSt, hc2]
  have e : (k : ℝ) * t + (f - t + t * (t - 1) / 2) = f + t * (t - 1) / 2 + ((k : ℝ) - 1) * t := by
    ring
  linarith

/-- **Theorem `thm:lewcases` (ii), dimension `≤ 7`.** Every coherently orientable pseudomanifold
of dimension at most 7 (`k ≤ 8`) satisfies Lew's conjecture at every `t`. -/
theorem lew_oriented_k_le8 (h𝓕 : ∀ F ∈ 𝓕, #F = k) (hk : 1 ≤ k) (hk8 : k ≤ 8)
    {ε : Finset V → ℝ} (hε : CoherentOrientation 𝓕 ε) (hpm : ∀ G, ridgeDeg 𝓕 G ≤ 2) (t : ℕ) :
    LewAt 𝓕 k t := by
  rcases Nat.lt_or_ge t 5 with ht | ht
  · exact lew_oriented_le4 h𝓕 hk hε (by omega)
  · refine lew_of_two_adjPairs_le h𝓕 hk (by omega) ?_
    have := two_adjPairs_le_of_pm h𝓕 hpm
    have : k * #𝓕 ≤ 2 * (t - 1) * #𝓕 := Nat.mul_le_mul_right _ (by omega)
    omega

end Main

end Simplicial
