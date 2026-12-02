import ApproxB

/-!
# Complement duality for simplicial Laplacians

Formalization of `brower/directions/11_second_pass.md` §1
(paper: `paper_simplicial/simplicial_brouwer.tex`, Theorem `thm:dual`).

Let `N = #V`, `Ω = C(V, k)` (all `k`-subsets of `V`) and `T = C(N-1, k-1)`.

* `dd_zero` : `∂∂ = 0`, i.e. `∑_G bdry F G * bdry G H = 0`.
* `up_add_down` : on `(k-1)`-sets, `∂_k ∂_kᵀ + ∂_{k-1}ᵀ ∂_{k-1} = N · I`.
* `complete_laplacian` (Lemma 1.1): `laplacian Ω = N • Π` with `Π` symmetric idempotent of trace
  `C(N-1, k-1)` (so `Π` is the orthogonal projection of rank `C(N-1, k-1)`).
* `dual_eq` (abstract duality): if `A, B ⪰ 0`, `A + B = N • Π`, `Π` an orthogonal projection,
  `Π A Π = A`, `Π B Π = B`, and `t + u = tr Π`, then `S_t(A) = t N - tr B + S_u(B)`.
* `complement_duality` (Theorem 1.2 / `thm:dual`): for `X ⊆ Ω` and `t + u = C(N-1, k-1)`,
  `S_t(L(X)) = k #X - u N + S_u(L(Ω \ X))`.

`S_t` is `λ₁ + ⋯ + λ_t` with Mathlib's antitone `eigenvalues₀`, of matrices indexed by all of
`Finset V` (as in `Abebe.lean`).
-/

open Finset Matrix

namespace Simplicial

/-! ### Abstract duality -/

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sum_castLE_eq {n u : ℕ} (hu : u ≤ n) (f : Fin n → ℝ) :
    ∑ i : Fin u, f (Fin.castLE hu i) = ∑ j : Fin n, if (j : ℕ) < u then f j else 0 := by
  rw [sum_ite, sum_const_zero, add_zero]
  refine Finset.sum_bij (fun i _ => Fin.castLE hu i) (fun i _ => ?_) (fun a _ b _ h => ?_)
    (fun j hj => ?_) (fun i _ => rfl)
  · simp [i.isLt]
  · exact Fin.castLE_injective hu h
  · exact ⟨⟨j, (mem_filter.1 hj).2⟩, mem_univ _, Fin.ext rfl⟩

/-- Exchange lemma with a real total mass: `[0,1]`-weights `W` of total `u + s` against an
antitone sequence bounded by `Nb` give at most the top-`u` sum plus `s · Nb`. -/
lemma exchange_antitone {n : ℕ} (β W : Fin n → ℝ) (hβ : Antitone β) (hW0 : ∀ j, 0 ≤ W j)
    (hW1 : ∀ j, W j ≤ 1) (u : ℕ) (hu : u ≤ n) (s : ℝ) (hs : 0 ≤ s) (hWs : ∑ j, W j = u + s)
    (Nb : ℝ) (hβN : ∀ j, β j ≤ Nb) :
    ∑ j, W j * β j ≤ ∑ i : Fin u, β (Fin.castLE hu i) + s * Nb := by
  rcases Nat.eq_zero_or_pos u with hu0 | hupos
  · subst hu0
    simp only [Nat.cast_zero, zero_add] at hWs
    rw [Fin.sum_univ_zero, zero_add]
    calc ∑ j, W j * β j ≤ ∑ j, W j * Nb :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hβN j) (hW0 j)
      _ = s * Nb := by rw [← sum_mul, hWs]
  · set c := β ⟨u - 1, by omega⟩ with hc
    have hpt : ∀ j, W j * β j ≤ (if (j : ℕ) < u then β j else 0) +
        c * (W j - if (j : ℕ) < u then 1 else 0) := by
      intro j
      split_ifs with hj
      · have : c ≤ β j := hβ (Fin.le_iff_val_le_val.2 (show (j : ℕ) ≤ u - 1 by omega))
        nlinarith [mul_nonneg (sub_nonneg.2 (hW1 j)) (sub_nonneg.2 this)]
      · have : β j ≤ c := hβ (Fin.le_iff_val_le_val.2 (show u - 1 ≤ (j : ℕ) by omega))
        nlinarith [mul_nonneg (hW0 j) (sub_nonneg.2 this)]
    have h1 := sum_le_sum fun j (_ : j ∈ univ) => hpt j
    have hS := sum_castLE_eq hu β
    have hS1 := sum_castLE_eq hu (fun _ => (1 : ℝ))
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hS1
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hWs, ← hS, ← hS1] at h1
    have hcN : c ≤ Nb := hβN _
    nlinarith [mul_le_mul_of_nonneg_left hcN hs]

/-- **Generalized Ky Fan bound.** If `0 ≤ xᵀ K x ≤ ‖x‖²` and `tr K = u + s` with `s ≥ 0`, and all
eigenvalues of `B` are at most `Nb`, then `tr (K B) ≤ S_u(B) + s · Nb`. -/
lemma trace_mul_le_topSum {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (K : Matrix ι ι ℝ)
    (hK0 : ∀ x, 0 ≤ qf K x) (hK1 : ∀ x, qf K x ≤ ∑ i, x i ^ 2)
    (u : ℕ) (hu : u ≤ Fintype.card ι) (s : ℝ) (hs : 0 ≤ s) (hKt : K.trace = u + s)
    (Nb : ℝ) (hev : ∀ j, hB.eigenvalues₀ j ≤ Nb) :
    (K * B).trace ≤ ∑ i : Fin u, hB.eigenvalues₀ (Fin.castLE hu i) + s * Nb := by
  obtain ⟨hUU, hUU', hBU⟩ := Brouwer.spectral_real hB
  set U : Matrix ι ι ℝ := (hB.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  set W : ι → ℝ := fun m => qf K (fun G => U G m) with hW
  have hWdiag : ∀ m, (Uᵀ * K * U) m m = W m := by
    intro m
    simp only [hW, qf_eq_sum, Matrix.mul_apply, transpose_apply, sum_mul]
    exact sum_comm
  have hW0 : ∀ m, 0 ≤ W m := fun m => hK0 _
  have hW1 : ∀ m, W m ≤ 1 := by
    intro m
    have h := congrFun (congrFun hUU m) m
    rw [Matrix.mul_apply, one_apply_eq] at h
    simp only [transpose_apply] at h
    refine (hK1 _).trans (le_of_eq ?_)
    simp only [sq]; exact h
  have hWsum : ∑ m, W m = u + s := by
    rw [← hKt]
    simp only [← hWdiag]
    change (Uᵀ * K * U).trace = K.trace
    rw [trace_mul_cycle, hUU', Matrix.one_mul]
  have htr : (K * B).trace = ∑ m, W m * hB.eigenvalues m := by
    conv_lhs => rw [hBU]
    rw [show K * (U * diagonal hB.eigenvalues * Uᵀ) = (K * (U * diagonal hB.eigenvalues)) * Uᵀ by
        simp only [Matrix.mul_assoc], trace_mul_comm,
      show Uᵀ * (K * (U * diagonal hB.eigenvalues)) = Uᵀ * K * U * diagonal hB.eigenvalues by
        simp only [Matrix.mul_assoc]]
    simp only [Matrix.trace, Matrix.diag, mul_diagonal, hWdiag]
  set e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _) with he
  have hre : ∑ m, W m * hB.eigenvalues m = ∑ j, W (e j) * hB.eigenvalues₀ j := by
    rw [← Equiv.sum_comp e (fun m => W m * hB.eigenvalues m)]
    exact sum_congr rfl fun j _ => by simp only [he, eigenvalues_equiv]
  have hWs' : ∑ j, W (e j) = u + s := by rw [Equiv.sum_comp e W, hWsum]
  rw [htr, hre]
  exact exchange_antitone hB.eigenvalues₀ (fun j => W (e j)) hB.eigenvalues₀_antitone
    (fun j => hW0 _) (fun j => hW1 _) u hu s hs hWs' Nb hev

lemma trace_conj (S M : Matrix ι ι ℝ) : (Sᵀ * M * S).trace = ∑ i, qf M (fun a => S a i) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply, qf_eq_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

/-- **Duality, one inequality.** -/
theorem dual_le {A B E : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (N : ℝ)
    (hN : 0 ≤ N) (hsum : A + B = N • E) (hEs : Eᵀ = E) (hEi : E * E = E)
    (hBE : E * B * E = B) (hApsd : ∀ x, 0 ≤ qf A x) (t u : ℕ) (htu : E.trace = t + u)
    (ht : t ≤ Fintype.card ι) (hu : u ≤ Fintype.card ι) :
    ∑ i : Fin t, hA.eigenvalues₀ (Fin.castLE ht i) ≤
      t * N - B.trace + ∑ i : Fin u, hB.eigenvalues₀ (Fin.castLE hu i) := by
  have hA' : A = N • E - B := by rw [← hsum]; abel
  have hB' : B = N • E - A := by rw [← hsum]; abel
  have hEle : ∀ x, qf E x ≤ ∑ i, x i ^ 2 := qf_proj_le hEs hEi
  have hev : ∀ j, hB.eigenvalues₀ j ≤ N := by
    intro j
    obtain ⟨v, hv, hj⟩ := eigenvalues₀_eq_quad hB j
    rw [hj, ← qf_eq_sum]
    conv_lhs => rw [hB']
    rw [qf_sub, qf_smul]
    have h1 := hEle v
    rw [hv] at h1
    nlinarith [hApsd v]
  refine sum_eigenvalues₀_le hA t ht _ fun P hPs hPi hPt => ?_
  obtain ⟨hQs, hQi⟩ := one_sub_proj hPs hPi
  obtain ⟨hFs, hFi⟩ := one_sub_proj hEs hEi
  set K := E * (1 - P) * E with hK
  have hKc : K = Eᵀ * (1 - P) * E := by rw [hEs]
  have hK0 : ∀ x, 0 ≤ qf K x := fun x => by
    rw [hKc, qf_conj]; exact qf_proj_nonneg hQs hQi _
  have hK1 : ∀ x, qf K x ≤ ∑ i, x i ^ 2 := fun x => by
    rw [hKc, qf_conj]
    calc qf (1 - P) (E *ᵥ x) ≤ ∑ i, (E *ᵥ x) i ^ 2 := qf_proj_le hQs hQi _
      _ = qf E x := (qf_proj hEs hEi x).symm
      _ ≤ _ := hEle x
  set s : ℝ := t - (P * E).trace with hsdef
  have hs : 0 ≤ s := by
    have h1 : ((1 - E)ᵀ * P * (1 - E)).trace = t - (P * E).trace := by
      rw [hFs, trace_mul_cycle, hFi, sub_mul, Matrix.one_mul, trace_sub, hPt, trace_mul_comm E P]
    have h2 : 0 ≤ ((1 - E)ᵀ * P * (1 - E)).trace := by
      rw [trace_conj]; exact sum_nonneg fun i _ => qf_proj_nonneg hPs hPi _
    rw [hsdef]; linarith
  have hKt : K.trace = u + s := by
    rw [hK, trace_mul_cycle, hEi, mul_sub, Matrix.mul_one, trace_sub, htu, trace_mul_comm E P,
      hsdef]
    ring
  have hKB : (K * B).trace = B.trace - (P * B).trace := by
    calc (K * B).trace = (E * ((1 - P) * E * B)).trace := by simp only [hK, Matrix.mul_assoc]
      _ = ((1 - P) * E * B * E).trace := trace_mul_comm _ _
      _ = ((1 - P) * B).trace := by
          rw [show (1 - P) * E * B * E = (1 - P) * (E * B * E) by simp only [Matrix.mul_assoc], hBE]
      _ = B.trace - (P * B).trace := by rw [sub_mul, Matrix.one_mul, trace_sub]
  have hPA : (P * A).trace = N * (P * E).trace - (P * B).trace := by
    rw [hA', mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul]
  have hGKF := trace_mul_le_topSum hB K hK0 hK1 u hu s hs hKt N hev
  rw [hKB] at hGKF
  rw [hPA]
  rw [hsdef] at hGKF
  nlinarith [hGKF]

/-- **Abstract duality.** If `A, B ⪰ 0`, `A + B = N • E` for an orthogonal projection `E`,
`E A E = A`, `E B E = B` and `t + u = tr E`, then `S_t(A) = t N - tr B + S_u(B)`. -/
theorem dual_eq {A B E : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (N : ℝ)
    (hN : 0 ≤ N) (hsum : A + B = N • E) (hEs : Eᵀ = E) (hEi : E * E = E)
    (hAE : E * A * E = A) (hBE : E * B * E = B) (hApsd : ∀ x, 0 ≤ qf A x)
    (hBpsd : ∀ x, 0 ≤ qf B x) (t u : ℕ) (htu : E.trace = t + u)
    (ht : t ≤ Fintype.card ι) (hu : u ≤ Fintype.card ι) :
    ∑ i : Fin t, hA.eigenvalues₀ (Fin.castLE ht i) =
      t * N - B.trace + ∑ i : Fin u, hB.eigenvalues₀ (Fin.castLE hu i) := by
  have h1 := dual_le hA hB N hN hsum hEs hEi hBE hApsd t u htu ht hu
  have h2 := dual_le hB hA N hN (by rw [add_comm]; exact hsum) hEs hEi hAE hBpsd u t
    (by rw [htu]; ring) hu ht
  have htr : A.trace + B.trace = N * (t + u) := by
    rw [← trace_add, hsum, trace_smul, htu, smul_eq_mul]
  linarith

end Abstract

/-! ### The complete complex -/

section Complete

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The down-Laplacian `∂_{k-1}ᵀ ∂_{k-1}` (indexed by all of `Finset V`). -/
noncomputable def downLap : Matrix (Finset V) (Finset V) ℝ :=
  Matrix.of fun G G' => ∑ H, bdry G H * bdry G' H

lemma bdry_eq_zero_of_card {F G : Finset V} (h : #G + 1 ≠ #F) : bdry F G = 0 := by
  unfold bdry; rw [if_neg]; rintro ⟨_, h'⟩; exact h h'

lemma card_filter_insert_lt {s : Finset V} {a : V} (ha : a ∉ s) (x : V) :
    #((insert a s).filter (· < x)) = #(s.filter (· < x)) + if a < x then 1 else 0 := by
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun hm => ha (mem_filter.1 hm).1)]
  · rw [add_zero]

/-- `∂∂ = 0`. -/
lemma dd_zero (F H : Finset V) : ∑ G, bdry F G * bdry G H = 0 := by
  by_cases hc : H ⊆ F ∧ #H + 2 = #F
  · obtain ⟨hHF, hcard⟩ := hc
    have h2 : #(F \ H) = 2 := by rw [card_sdiff_of_subset hHF]; omega
    obtain ⟨a, b, hab, hFH⟩ := card_eq_two.1 h2
    have hmem : ∀ x, x ∈ F \ H ↔ x = a ∨ x = b := fun x => by rw [hFH]; simp
    have haF : a ∈ F := (mem_sdiff.1 ((hmem a).2 (Or.inl rfl))).1
    have hbF : b ∈ F := (mem_sdiff.1 ((hmem b).2 (Or.inr rfl))).1
    have haH : a ∉ H := (mem_sdiff.1 ((hmem a).2 (Or.inl rfl))).2
    have hbH : b ∉ H := (mem_sdiff.1 ((hmem b).2 (Or.inr rfl))).2
    have hpair : ∀ G, bdry F G * bdry G H ≠ 0 → G = F.erase a ∨ G = F.erase b := by
      intro G hG
      have h1 : bdry F G ≠ 0 := left_ne_zero_of_mul hG
      have h2 := cofacet_of_b_ne_zero bdry_isBoundaryLike (right_ne_zero_of_mul hG)
      obtain ⟨x, hxF, hGx⟩ : ∃ x ∈ F, G = F.erase x := by
        by_contra hn; exact h1 (bdry_eq_zero hn)
      have hxH : x ∉ H := fun hx => by
        have := h2.1 hx; rw [hGx] at this; simp at this
      rcases (hmem x).1 (mem_sdiff.2 ⟨hxF, hxH⟩) with rfl | rfl
      · exact Or.inl hGx
      · exact Or.inr hGx
    have hne : F.erase a ≠ F.erase b := fun h => by
      have : b ∈ F.erase a := mem_erase.2 ⟨Ne.symm hab, hbF⟩
      rw [h] at this; simp at this
    have hzero : ∀ G ∈ (univ : Finset (Finset V)), G ∉ ({F.erase a, F.erase b} : Finset _) →
        bdry F G * bdry G H = 0 := by
      intro G _ hG
      by_contra h0
      rcases hpair G h0 with h | h <;> simp [h] at hG
    rw [← sum_subset (subset_univ _) hzero, sum_pair hne]
    have hHa : H = (F.erase a).erase b := by
      ext x; simp only [mem_erase]; constructor
      · intro hx; exact ⟨fun h => hbH (h ▸ hx), fun h => haH (h ▸ hx), hHF hx⟩
      · rintro ⟨hxb, hxa, hxF⟩
        by_contra hxH
        rcases (hmem x).1 (mem_sdiff.2 ⟨hxF, hxH⟩) with h | h <;> contradiction
    have hHb : H = (F.erase b).erase a := by rw [hHa, erase_right_comm]
    have e1 : bdry (F.erase a) H = (-1) ^ #((F.erase a).filter (· < b)) :=
      (congrArg (bdry (F.erase a)) hHa).trans (bdry_erase (mem_erase.2 ⟨Ne.symm hab, hbF⟩))
    have e2 : bdry (F.erase b) H = (-1) ^ #((F.erase b).filter (· < a)) :=
      (congrArg (bdry (F.erase b)) hHb).trans (bdry_erase (mem_erase.2 ⟨hab, haF⟩))
    have c1 : #(F.filter (· < b)) = #((F.erase a).filter (· < b)) + if a < b then 1 else 0 := by
      conv_lhs => rw [← insert_erase haF]
      exact card_filter_insert_lt (notMem_erase a F) b
    have c2 : #(F.filter (· < a)) = #((F.erase b).filter (· < a)) + if b < a then 1 else 0 := by
      conv_lhs => rw [← insert_erase hbF]
      exact card_filter_insert_lt (notMem_erase b F) a
    rw [bdry_erase haF, bdry_erase hbF, e1, e2, c1, c2]
    rcases lt_or_gt_of_ne hab with h | h
    · simp only [h, lt_asymm h, ↓reduceIte, add_zero, pow_succ]; ring
    · simp only [h, lt_asymm h, ↓reduceIte, add_zero, pow_succ]; ring
  · refine sum_eq_zero fun G _ => ?_
    by_contra h0
    have h1 := cofacet_of_b_ne_zero bdry_isBoundaryLike (left_ne_zero_of_mul h0)
    have h2 := cofacet_of_b_ne_zero bdry_isBoundaryLike (right_ne_zero_of_mul h0)
    exact hc ⟨h2.1.trans h1.1, by have := h1.2; have := h2.2; omega⟩

/-- The sign identity behind `∂_k ∂_kᵀ + ∂_{k-1}ᵀ ∂_{k-1} = N I` off the diagonal. -/
lemma offdiag_cancel {G G' : Finset V} (hne : G ≠ G') (hcard : #G = #G') :
    bdry (G ∪ G') G * bdry (G ∪ G') G' + bdry G (G ∩ G') * bdry G' (G ∩ G') = 0 := by
  by_cases hc : #(G ∩ G') + 1 = #G
  · have h1 : #(G \ G') = 1 := by have := card_sdiff_add_card_inter G G'; omega
    have h2 : #(G' \ G) = 1 := by
      have := card_sdiff_add_card_inter G' G; rw [inter_comm] at this; omega
    obtain ⟨a, ha⟩ := card_eq_one.1 h1
    obtain ⟨b, hb⟩ := card_eq_one.1 h2
    have haG : a ∈ G ∧ a ∉ G' := by rw [← mem_sdiff, ha]; exact mem_singleton_self a
    have hbG : b ∈ G' ∧ b ∉ G := by rw [← mem_sdiff, hb]; exact mem_singleton_self b
    have hab : a ≠ b := fun h => haG.2 (h ▸ hbG.1)
    have hmemA : ∀ x, x ∈ G → x ∉ G' → x = a := fun x hx hx' => by
      have : x ∈ G \ G' := mem_sdiff.2 ⟨hx, hx'⟩; rw [ha] at this; exact mem_singleton.1 this
    have hmemB : ∀ x, x ∈ G' → x ∉ G → x = b := fun x hx hx' => by
      have : x ∈ G' \ G := mem_sdiff.2 ⟨hx, hx'⟩; rw [hb] at this; exact mem_singleton.1 this
    obtain ⟨F, hF⟩ : ∃ F, F = G ∪ G' := ⟨_, rfl⟩
    rw [← hF]
    have hU1 : F = insert a G' := by
      rw [hF]; ext x; simp only [mem_union, mem_insert]; constructor
      · rintro (hx | hx)
        · by_cases hx' : x ∈ G'
          · exact Or.inr hx'
          · exact Or.inl (hmemA x hx hx')
        · exact Or.inr hx
      · rintro (rfl | hx)
        · exact Or.inl haG.1
        · exact Or.inr hx
    have hU2 : F = insert b G := by
      rw [hF]; ext x; simp only [mem_union, mem_insert]; constructor
      · rintro (hx | hx)
        · exact Or.inr hx
        · by_cases hx' : x ∈ G
          · exact Or.inr hx'
          · exact Or.inl (hmemB x hx hx')
      · rintro (rfl | hx)
        · exact Or.inr hbG.1
        · exact Or.inl hx
    have haF : a ∈ F := by rw [hU1]; exact mem_insert_self a G'
    have hbF : b ∈ F := by rw [hU2]; exact mem_insert_self b G
    have hGe : G = F.erase b := by rw [hU2, erase_insert hbG.2]
    have hG'e : G' = F.erase a := by rw [hU1, erase_insert haG.2]
    have hI1 : G ∩ G' = G.erase a := by
      ext x; simp only [mem_inter, mem_erase]; constructor
      · rintro ⟨hx, hx'⟩; exact ⟨fun h => haG.2 (h ▸ hx'), hx⟩
      · rintro ⟨hxa, hx⟩
        refine ⟨hx, ?_⟩
        by_contra hx'; exact hxa (hmemA x hx hx')
    have hI2 : G ∩ G' = G'.erase b := by
      ext x; simp only [mem_inter, mem_erase]; constructor
      · rintro ⟨hx, hx'⟩; exact ⟨fun h => hbG.2 (h ▸ hx), hx'⟩
      · rintro ⟨hxb, hx'⟩
        refine ⟨?_, hx'⟩
        by_contra hx; exact hxb (hmemB x hx' hx)
    have e1 : bdry F G = (-1) ^ #(F.filter (· < b)) :=
      (congrArg (bdry F) hGe).trans (bdry_erase hbF)
    have e2 : bdry F G' = (-1) ^ #(F.filter (· < a)) :=
      (congrArg (bdry F) hG'e).trans (bdry_erase haF)
    have e3 : bdry G (G ∩ G') = (-1) ^ #(G.filter (· < a)) :=
      (congrArg (bdry G) hI1).trans (bdry_erase haG.1)
    have e4 : bdry G' (G ∩ G') = (-1) ^ #(G'.filter (· < b)) :=
      (congrArg (bdry G') hI2).trans (bdry_erase hbG.1)
    have c1 : #(F.filter (· < b)) = #(G'.filter (· < b)) + if a < b then 1 else 0 := by
      rw [hU1]; exact card_filter_insert_lt haG.2 b
    have c2 : #(F.filter (· < a)) = #(G.filter (· < a)) + if b < a then 1 else 0 := by
      rw [hU2]; exact card_filter_insert_lt hbG.2 a
    rw [e1, e2, e3, e4, c1, c2]
    rcases lt_or_gt_of_ne hab with h | h
    · simp only [h, lt_asymm h, ↓reduceIte, add_zero, pow_succ]; ring
    · simp only [h, lt_asymm h, ↓reduceIte, add_zero, pow_succ]; ring
  · have hc' : #G + 1 ≠ #(G ∪ G') := by have := card_union_add_card_inter G G'; omega
    rw [bdry_eq_zero_of_card hc', bdry_eq_zero_of_card hc]
    ring

variable (m : ℕ)

/-- Diagonal and off-diagonal entries of `∂_k ∂_kᵀ + ∂_{k-1}ᵀ ∂_{k-1}` on `(k-1)`-sets
(`k = m + 1`). -/
lemma up_add_down {G G' : Finset V} (hG : #G = m) (hG' : #G' = m) :
    laplacian (powersetCard (m + 1) (univ : Finset V)) G G' + downLap G G' =
      if G = G' then (Fintype.card V : ℝ) else 0 := by
  split_ifs with hGG
  · subst hGG
    have hup : laplacian (powersetCard (m + 1) (univ : Finset V)) G G =
        ((Fintype.card V - m : ℕ) : ℝ) := by
      rw [laplacian_apply]
      simp only [b_mul_self bdry_isBoundaryLike]
      unfold ind
      rw [sum_boole]
      congr 1
      have : (powersetCard (m + 1) univ).filter (fun F => IsCofacet G F) =
          (univ \ G).image (fun x => insert x G) := by
        ext F
        rw [mem_filter, mem_image]
        constructor
        · rintro ⟨_, hc⟩
          obtain ⟨a, ha, rfl⟩ := exists_eq_insert_iff.2 hc
          exact ⟨a, mem_sdiff.2 ⟨mem_univ _, ha⟩, rfl⟩
        · rintro ⟨a, ha, rfl⟩
          have hc : IsCofacet G (insert a G) :=
            exists_eq_insert_iff.1 ⟨a, (mem_sdiff.1 ha).2, rfl⟩
          exact ⟨mem_powersetCard.2 ⟨subset_univ _, by rw [← hc.2, hG]⟩, hc⟩
      rw [this, card_image_of_injOn, card_univ_diff, hG]
      intro x hx y hy hxy
      have : x ∈ insert y G := by
        have h := mem_insert_self x G; simp only at hxy; rwa [hxy] at h
      rcases mem_insert.1 this with h | h
      · exact h
      · exact absurd h (mem_sdiff.1 hx).2
    have hdown : downLap G G = (m : ℝ) := by
      simp only [downLap, of_apply, b_mul_self bdry_isBoundaryLike, sum_ind, hG]
    have hmV : m ≤ Fintype.card V := hG ▸ card_le_univ G
    rw [hup, hdown, Nat.cast_sub hmV]; ring
  · have hup : laplacian (powersetCard (m + 1) (univ : Finset V)) G G' =
        bdry (G ∪ G') G * bdry (G ∪ G') G' := by
      rw [laplacian_apply]
      refine sum_eq_single (G ∪ G') (fun F _ hF => ?_) (fun hnot => ?_)
      · by_contra h0
        exact hF (cofacet_union (cofacet_of_b_ne_zero bdry_isBoundaryLike (left_ne_zero_of_mul h0))
          (cofacet_of_b_ne_zero bdry_isBoundaryLike (right_ne_zero_of_mul h0)) hGG)
      · by_contra h0
        have hc := cofacet_of_b_ne_zero bdry_isBoundaryLike (left_ne_zero_of_mul h0)
        exact hnot (mem_powersetCard.2 ⟨subset_univ _, by rw [← hc.2, hG]⟩)
    have hdown : downLap G G' = bdry G (G ∩ G') * bdry G' (G ∩ G') := by
      simp only [downLap, of_apply]
      refine sum_eq_single (G ∩ G') (fun H _ hH => ?_) (fun h => absurd (mem_univ _) h)
      by_contra h0
      have h1 := cofacet_of_b_ne_zero bdry_isBoundaryLike (left_ne_zero_of_mul h0)
      have h2 := cofacet_of_b_ne_zero bdry_isBoundaryLike (right_ne_zero_of_mul h0)
      have hlt : #(G ∩ G') < #G := by
        by_contra hle
        have e : G ∩ G' = G := eq_of_subset_of_card_le inter_subset_left (by omega)
        have hsub : G ⊆ G' := by rw [← e]; exact inter_subset_right
        exact hGG (eq_of_subset_of_card_le hsub (by omega))
      exact hH (eq_of_subset_of_card_le (subset_inter h1.1 h2.1) (by have := h1.2; omega))
    rw [hup, hdown]
    exact offdiag_cancel hGG (hG.trans hG'.symm)

/-- Every facet boundary vector is an eigenvector of the complete Laplacian with eigenvalue `N`. -/
lemma complete_mulVec_bdry {F : Finset V} (hF : #F = m + 1) :
    laplacian (powersetCard (m + 1) (univ : Finset V)) *ᵥ bdry F =
      (Fintype.card V : ℝ) • bdry F := by
  funext G
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  by_cases hG : #G = m
  · have hterm : ∀ G', laplacian (powersetCard (m + 1) (univ : Finset V)) G G' * bdry F G' =
        (if G = G' then (Fintype.card V : ℝ) else 0) * bdry F G' - downLap G G' * bdry F G' := by
      intro G'
      by_cases hG' : #G' = m
      · rw [← up_add_down m hG hG']; ring
      · rw [bdry_eq_zero_of_card (F := F) (G := G') (by omega)]; ring
    rw [sum_congr rfl fun G' _ => hterm G', sum_sub_distrib]
    have hdd : ∑ G', downLap G G' * bdry F G' = 0 := by
      simp only [downLap, of_apply, sum_mul]
      rw [sum_comm]
      refine sum_eq_zero fun H _ => ?_
      calc ∑ G', bdry G H * bdry G' H * bdry F G' = bdry G H * ∑ G', bdry F G' * bdry G' H := by
            rw [mul_sum]; exact sum_congr rfl fun G' _ => by ring
        _ = 0 := by rw [dd_zero, mul_zero]
    rw [hdd, sub_zero]
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  · have h1 : ∀ G', laplacian (powersetCard (m + 1) (univ : Finset V)) G G' = 0 := by
      intro G'
      rw [laplacian_apply]
      refine sum_eq_zero fun F' hF' => ?_
      rw [bdry_eq_zero_of_card (F := F') (G := G) (by rw [(mem_powersetCard.1 hF').2]; omega),
        zero_mul]
    rw [bdry_eq_zero_of_card (F := F) (G := G) (by omega)]
    simp [h1]

lemma mul_vecMulVec_eq (L : Matrix (Finset V) (Finset V) ℝ) (b : Finset V → ℝ) :
    L * vecMulVec b b = vecMulVec (L *ᵥ b) b := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, sum_mul]
  exact sum_congr rfl fun x _ => by ring

lemma laplacian_transpose (X : Finset (Finset V)) : (laplacian X)ᵀ = laplacian X := by
  ext i j; simp only [transpose_apply, laplacian_apply, mul_comm]

/-- `L(Ω) L(X) = N L(X)` for every family `X` of `k`-sets. -/
lemma complete_mul_laplacian (X : Finset (Finset V)) (hX : ∀ F ∈ X, #F = m + 1) :
    laplacian (powersetCard (m + 1) (univ : Finset V)) * laplacian X =
      (Fintype.card V : ℝ) • laplacian X := by
  rw [laplacian_eq_sum X, mul_sum, smul_sum]
  refine sum_congr rfl fun F hF => ?_
  rw [mul_vecMulVec_eq, complete_mulVec_bdry m (hX F hF)]
  ext i j; simp only [vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma laplacian_mul_complete (X : Finset (Finset V)) (hX : ∀ F ∈ X, #F = m + 1) :
    laplacian X * laplacian (powersetCard (m + 1) (univ : Finset V)) =
      (Fintype.card V : ℝ) • laplacian X := by
  have := congrArg transpose (complete_mul_laplacian m X hX)
  rwa [transpose_mul, transpose_smul, laplacian_transpose, laplacian_transpose] at this

lemma trace_laplacian (X : Finset (Finset V)) {k : ℕ} (hX : ∀ F ∈ X, #F = k) :
    (laplacian X).trace = k * #X := by
  simp only [Matrix.trace, Matrix.diag, laplacian_apply, b_mul_self bdry_isBoundaryLike]
  rw [sum_comm]
  simp only [sum_ind]
  have : ∀ F ∈ X, ((#F : ℕ) : ℝ) = k := fun F hF => by rw [hX F hF]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  ring

lemma qf_laplacian (X : Finset (Finset V)) (x : Finset V → ℝ) :
    qf (laplacian X) x = ∑ F ∈ X, (∑ G, bdry F G * x G) ^ 2 := by
  calc qf (laplacian X) x = ∑ i, ∑ j, ∑ F ∈ X, (bdry F i * x i) * (bdry F j * x j) := by
        rw [qf_eq_sum]; simp only [laplacian_apply, mul_sum, sum_mul]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun F _ => by ring
    _ = ∑ F ∈ X, ∑ i, ∑ j, (bdry F i * x i) * (bdry F j * x j) :=
        (sum_congr rfl fun i _ => sum_comm).trans sum_comm
    _ = _ := by simp only [sq, sum_mul_sum]

lemma qf_laplacian_nonneg (X : Finset (Finset V)) (x : Finset V → ℝ) :
    0 ≤ qf (laplacian X) x := by
  rw [qf_laplacian]; exact sum_nonneg fun _ _ => sq_nonneg _

/-- The projection `Π = N⁻¹ L(Ω)`. -/
noncomputable def completeProj (k : ℕ) : Matrix (Finset V) (Finset V) ℝ :=
  (Fintype.card V : ℝ)⁻¹ • laplacian (powersetCard k (univ : Finset V))

lemma completeProj_props (hmN : m + 1 ≤ Fintype.card V) :
    (completeProj (V := V) (m + 1))ᵀ = completeProj (m + 1) ∧
    completeProj (V := V) (m + 1) * completeProj (m + 1) = completeProj (m + 1) ∧
    (completeProj (V := V) (m + 1)).trace = (((Fintype.card V - 1).choose m : ℕ) : ℝ) ∧
    laplacian (powersetCard (m + 1) (univ : Finset V)) =
      (Fintype.card V : ℝ) • completeProj (m + 1) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by
    have : (0 : ℝ) < Fintype.card V := by exact_mod_cast (show 0 < Fintype.card V by omega)
    exact this.ne'
  have hΩ : ∀ F ∈ powersetCard (m + 1) (univ : Finset V), #F = m + 1 :=
    fun F hF => (mem_powersetCard.1 hF).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [completeProj, transpose_smul, laplacian_transpose]
  · rw [completeProj, Matrix.smul_mul, Matrix.mul_smul, complete_mul_laplacian m _ hΩ, smul_smul,
      smul_smul]
    congr 1
    field_simp
  · obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 1 := ⟨Fintype.card V - 1, by omega⟩
    have keyN : Fintype.card V * (Fintype.card V - 1).choose m =
        (Fintype.card V).choose (m + 1) * (m + 1) := by
      rw [hn, Nat.add_sub_cancel]; exact Nat.add_one_mul_choose_eq n m
    have key : (Fintype.card V : ℝ) * (((Fintype.card V - 1).choose m : ℕ) : ℝ) =
        (((Fintype.card V).choose (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast keyN
    rw [completeProj, trace_smul, trace_laplacian _ hΩ, card_powersetCard, card_univ, smul_eq_mul]
    field_simp
    push_cast at key ⊢
    linarith
  · rw [completeProj, smul_smul, mul_inv_cancel₀ hN, one_smul]

lemma completeProj_conj (hmN : m + 1 ≤ Fintype.card V) (Y : Finset (Finset V))
    (hY : ∀ F ∈ Y, #F = m + 1) :
    completeProj (V := V) (m + 1) * laplacian Y * completeProj (m + 1) = laplacian Y := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by
    have : (0 : ℝ) < Fintype.card V := by exact_mod_cast (show 0 < Fintype.card V by omega)
    exact this.ne'
  rw [completeProj, Matrix.smul_mul, complete_mul_laplacian m Y hY, smul_smul, Matrix.smul_mul,
    Matrix.mul_smul, laplacian_mul_complete m Y hY, smul_smul, smul_smul]
  convert one_smul ℝ (laplacian Y) using 2
  field_simp

/-- **Lemma 1.1 (complete complex).** For `1 ≤ k ≤ N = #V`, `L(C(V,k)) = N • Π` where `Π` is an
orthogonal projection (symmetric idempotent) of trace `C(N-1, k-1)`. -/
theorem complete_laplacian (k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ Fintype.card V) :
    ∃ P : Matrix (Finset V) (Finset V) ℝ, Pᵀ = P ∧ P * P = P ∧
      P.trace = ((Fintype.card V - 1).choose (k - 1) : ℕ) ∧
      laplacian (powersetCard k (univ : Finset V)) = (Fintype.card V : ℝ) • P := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  refine ⟨completeProj (m + 1), ?_⟩
  simpa only [Nat.add_sub_cancel] using completeProj_props m hkN

/-- **Theorem 1.2 (complement duality, `thm:dual`).** Let `N = #V`, `1 ≤ k ≤ N`,
`X ⊆ C(V, k)` with complement `Xᶜ = C(V, k) \ X`, and `t + u = C(N-1, k-1)`. Then
`λ₁(X) + ⋯ + λ_t(X) = k #X - u N + λ₁(Xᶜ) + ⋯ + λ_u(Xᶜ)`. -/
theorem complement_duality (k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ Fintype.card V)
    (X : Finset (Finset V)) (hX : X ⊆ powersetCard k univ) (t u : ℕ)
    (htu : t + u = (Fintype.card V - 1).choose (k - 1))
    (ht : t ≤ Fintype.card (Finset V)) (hu : u ≤ Fintype.card (Finset V)) :
    ∑ i : Fin t, (laplacian_isHermitian X).eigenvalues₀ (Fin.castLE ht i) =
      k * #X - u * Fintype.card V +
        ∑ i : Fin u, (laplacian_isHermitian (powersetCard k univ \ X)).eigenvalues₀
          (Fin.castLE hu i) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at htu
  have hΩ : ∀ F ∈ powersetCard (m + 1) (univ : Finset V), #F = m + 1 :=
    fun F hF => (mem_powersetCard.1 hF).2
  have hXk : ∀ F ∈ X, #F = m + 1 := fun F hF => hΩ F (hX hF)
  have hXck : ∀ F ∈ powersetCard (m + 1) univ \ X, #F = m + 1 :=
    fun F hF => hΩ F (mem_sdiff.1 hF).1
  obtain ⟨hEs, hEi, hEt, hLE⟩ := completeProj_props (V := V) m hkN
  have hNpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have hsum : laplacian X + laplacian (powersetCard (m + 1) univ \ X) =
      (Fintype.card V : ℝ) • completeProj (m + 1) := by
    rw [← hLE, laplacian_eq_sum, laplacian_eq_sum, laplacian_eq_sum, add_comm, sum_sdiff hX]
  have htu' : (completeProj (V := V) (m + 1)).trace = t + u := by
    rw [hEt, ← htu, Nat.cast_add]
  have hd := dual_eq (laplacian_isHermitian X)
    (laplacian_isHermitian (powersetCard (m + 1) univ \ X)) _ hNpos.le hsum hEs hEi
    (completeProj_conj m hkN X hXk) (completeProj_conj m hkN _ hXck) (qf_laplacian_nonneg X)
    (qf_laplacian_nonneg _) t u htu' ht hu
  rw [hd, trace_laplacian _ hXck, card_sdiff_of_subset hX, card_powersetCard, card_univ]
  have hXle : #X ≤ (Fintype.card V).choose (m + 1) := by
    have := card_le_card hX; rwa [card_powersetCard, card_univ] at this
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 1 := ⟨Fintype.card V - 1, by omega⟩
  have keyN : (t + u) * Fintype.card V = (Fintype.card V).choose (m + 1) * (m + 1) := by
    rw [htu, hn, Nat.add_sub_cancel, mul_comm]; exact Nat.add_one_mul_choose_eq n m
  have key : ((t : ℝ) + u) * Fintype.card V =
      ((Fintype.card V).choose (m + 1) : ℝ) * ((m : ℝ) + 1) := by
    exact_mod_cast keyN
  rw [Nat.cast_sub hXle]
  push_cast
  linarith [key]

end Complete

end Simplicial
