import RankShift
import ConjB

/-!
# Combinatorial shifting does not increase the boundary rank; Theorem `thm:rank`

* `shiftRank_mono` (`ShiftRankMono`): for `i < j` and any family `Y` of sets,
  `rank{b_S : S ∈ S_{ij}(Y)} ≤ rank{b_S : S ∈ Y}`.
* `rankBound` (**Theorem `thm:rank`**): `#Y ≤ g_k(rank{b_S : S ∈ Y})` for every family `Y` of
  `k`-subsets of `Fin n` (`k ≥ 2`); `rankTheorem` is the same statement as `ConjB.RankTheorem`,
  `rank_bound_general` the version on any finite linearly ordered vertex type.
* `B_of_rank_le_uncond` (**Theorem B(c), `t ≥ rk L`**, unconditional).

## Proof of `ShiftRankMono` (deformation)

Let `θ` be the linear map on chains induced by the substitution `e_j ↦ e_i` (matrix `thetaMat`):
`θ e_G = e_G` if `j ∉ G`, `θ e_G = 0` if `i, j ∈ G`, and `θ e_G = s_G e_{G-j+i}` otherwise, with
the sign `s_G = b_G(G-j) b_{G-j+i}(G-j)`. Then `∂ θ = θ ∂` (`bdM_mul_theta`), proved from the
sign rule `∂∂ = 0` on squares (`sq_rel`) via a cube identity (`cube`). Hence for every `μ`,
`dim ∂((1 + μθ) W) ≤ dim ∂ W = rank Y`, `W = span{e_F : F ∈ Y}`. For `μ ≠ 0, -1` and `ε = 1/μ`
the space `(1 + μθ) W` contains the vectors `u_ε(F)`: `e_F` for unmoved `F`, and
`ε e_F + s_F e_{F-j+i}` for moved `F`. At `ε = 0` these span the chains of `S_{ij}(Y)`, and the
rank of `∂ u_ε` can only drop at finitely many `ε` (`finrank_span_perturb`: a Gram determinant
that is a nonzero polynomial in `ε`).
-/

open Finset Matrix Polynomial

namespace Simplicial

open Cascade

namespace ShiftRank

/-! ### Lower semicontinuity of rank -/

section Semi

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma linIndep_of_gram_det {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (f : ι' → κ → ℝ)
    (h : ((Matrix.of fun k l => f l k)ᵀ * Matrix.of fun k l => f l k).det ≠ 0) :
    LinearIndependent ℝ f := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hM : (Matrix.of fun k l => f l k) *ᵥ g = 0 := by
    funext k
    have := congrFun hg k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [mulVec, dotProduct, of_apply, Pi.zero_apply]
    rw [← this]
    exact sum_congr rfl fun l _ => mul_comm _ _
  have hg0 : g = 0 := eq_zero_of_mulVec_eq_zero h (by rw [← mulVec_mulVec, hM, mulVec_zero])
  intro l
  rw [hg0]
  rfl

lemma gram_det_ne_zero {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (f : ι' → κ → ℝ)
    (hf : LinearIndependent ℝ f) :
    ((Matrix.of fun k l => f l k)ᵀ * Matrix.of fun k l => f l k).det ≠ 0 := by
  set M : Matrix κ ι' ℝ := Matrix.of fun k l => f l k with hMdef
  intro h0
  obtain ⟨g, hg0, hg⟩ := exists_mulVec_eq_zero_iff.2 h0
  have h1 : M *ᵥ g = 0 := by
    have e : g ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ g)) = (M *ᵥ g) ⬝ᵥ (M *ᵥ g) := by
      rw [dotProduct_mulVec, vecMul_transpose]
    have h2 : (M *ᵥ g) ⬝ᵥ (M *ᵥ g) = 0 := by
      rw [← e, mulVec_mulVec, hg, dotProduct_zero]
    exact dotProduct_self_eq_zero.1 h2
  apply hg0
  funext l
  refine (Fintype.linearIndependent_iff.1 hf g ?_) l
  funext k
  have := congrFun h1 k
  simp only [hMdef, mulVec, dotProduct, of_apply, Pi.zero_apply] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← this]
  exact sum_congr rfl fun l _ => mul_comm _ _

/-- **Lower semicontinuity of rank.** For all but finitely many `ε`,
`dim span(v) ≤ dim span(v + ε w)`. -/
lemma finrank_span_perturb {ι : Type*} [Finite ι] (v w : ι → κ → ℝ) : ∃ Bad : Finset ℝ, ∀ ε ∉ Bad,
    Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun l => v l + ε • w l)) := by
  classical
  obtain ⟨κ', a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ v
  have : Finite κ' := Finite.of_injective a ha
  let _ : Fintype κ' := Fintype.ofFinite κ'
  set A : Matrix κ κ' ℝ := Matrix.of fun k l => v (a l) k with hA
  set B : Matrix κ κ' ℝ := Matrix.of fun k l => w (a l) k with hB
  set Mp : Matrix κ κ' ℝ[X] := A.map C + (X : ℝ[X]) • B.map C with hMp
  set p : ℝ[X] := (Mpᵀ * Mp).det with hp
  have heval : ∀ ε : ℝ, p.eval ε =
      ((Matrix.of fun k l => (v (a l) + ε • w (a l)) k)ᵀ *
        Matrix.of fun k l => (v (a l) + ε • w (a l)) k).det := by
    intro ε
    have hm : Mp.map (eval ε) = Matrix.of fun k l => (v (a l) + ε • w (a l)) k := by
      ext k l
      simp [hMp, hA, hB]
      ring
    have := RingHom.map_det (evalRingHom ε) (Mpᵀ * Mp)
    rw [coe_evalRingHom, RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map] at this
    simp only [coe_evalRingHom] at this
    rw [hp, this, hm]
  have hp0 : p ≠ 0 := by
    intro h
    have h0 := heval 0
    rw [h, eval_zero] at h0
    apply gram_det_ne_zero (fun l => v (a l)) hli
    simpa using h0.symm
  refine ⟨p.roots.toFinset, fun ε hε => ?_⟩
  have hne : p.eval ε ≠ 0 := fun h => hε (Multiset.mem_toFinset.2 ((mem_roots hp0).2 h))
  rw [heval] at hne
  have hli' := linIndep_of_gram_det (fun l => v (a l) + ε • w (a l)) hne
  calc Module.finrank ℝ (Submodule.span ℝ (Set.range v))
      = Module.finrank ℝ (Submodule.span ℝ (Set.range (v ∘ a))) := by rw [hsp]
    _ = Fintype.card κ' := finrank_span_eq_card hli
    _ = Module.finrank ℝ (Submodule.span ℝ (Set.range fun l => v (a l) + ε • w (a l))) :=
        (finrank_span_eq_card hli').symm
    _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono (by
        rintro _ ⟨l, rfl⟩
        exact ⟨a l, rfl⟩))

lemma finrank_span_mulVec_le {ι : Type*} (M : Matrix κ κ ℝ) (f : ι → κ → ℝ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun l => M *ᵥ f l)) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range f)) := by
  have : Submodule.span ℝ (Set.range fun l => M *ᵥ f l) =
      (Submodule.span ℝ (Set.range f)).map M.mulVecLin := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [this]
  exact Submodule.finrank_map_le _ _

end Semi

/-! ### Signs -/

section Signs

variable {V : Type*} [Fintype V] [LinearOrder V]

lemma face_sq {X : Finset V} {x : V} (hx : x ∈ X) : bdry X (X.erase x) ^ 2 = 1 := by
  rw [bdry_erase hx, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

lemma card_filter_erase_lt {Q : Finset V} {a : V} (ha : a ∈ Q) (b : V) :
    #((Q.erase a).filter (· < b)) + (if a < b then 1 else 0) = #(Q.filter (· < b)) := by
  rw [filter_erase]
  split_ifs with h
  · have hm : a ∈ Q.filter (· < b) := mem_filter.2 ⟨ha, h⟩
    rw [card_erase_of_mem hm]
    have := card_pos.2 ⟨a, hm⟩
    omega
  · have hm : a ∉ Q.filter (· < b) := fun hm => h (mem_filter.1 hm).2
    rw [erase_eq_of_notMem hm, add_zero]

/-- The sign rule `∂∂ = 0` on one square. -/
lemma sq_rel {Q : Finset V} {a b : V} (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b) :
    bdry Q (Q.erase a) * bdry (Q.erase a) ((Q.erase a).erase b) +
      bdry Q (Q.erase b) * bdry (Q.erase b) ((Q.erase a).erase b) = 0 := by
  rw [bdry_erase ha, bdry_erase hb, bdry_erase (mem_erase.2 ⟨hab.symm, hb⟩), erase_right_comm,
    bdry_erase (mem_erase.2 ⟨hab, ha⟩)]
  have h1 := card_filter_erase_lt ha b
  have h2 := card_filter_erase_lt hb a
  rcases lt_or_gt_of_ne hab with h | h
  · rw [if_pos h] at h1
    rw [if_neg (not_lt.2 h.le), add_zero] at h2
    rw [← h1, h2, pow_succ]
    ring
  · rw [if_neg (not_lt.2 h.le), add_zero] at h1
    rw [if_pos h] at h2
    rw [← h2, h1, pow_succ]
    ring

lemma cube_alg (α β γ p q r u v w A B : ℝ) (S1 : α * p + β * q = 0) (S2 : α * r + γ * u = 0)
    (S3 : β * v + γ * w = 0) (S4 : u * A + w * B = 0) (hα : α ^ 2 = 1) (hβ : β ^ 2 = 1)
    (hq : q ^ 2 = 1) (hu : u ^ 2 = 1) (hB : B ^ 2 = 1) : p * q * v = r * A * B := by
  have h1 : p = -α * β * q := by linear_combination α * S1 - p * hα
  have h2 : r = -α * γ * u := by linear_combination α * S2 - r * hα
  have h3 : v = -β * γ * w := by linear_combination β * S3 - v * hβ
  have h4 : A = -u * w * B := by linear_combination u * S4 - A * hu
  rw [h1, h2, h3, h4]
  linear_combination α * γ * w * q ^ 2 * hβ + α * γ * w * hq - α * γ * w * B ^ 2 * hu -
    α * γ * w * hB

/-- The cube identity among boundary signs. -/
lemma cube {Q : Finset V} {a b c : V} (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    bdry (Q.erase a) ((Q.erase a).erase b) * bdry (Q.erase b) ((Q.erase a).erase b) *
        bdry (Q.erase b) ((Q.erase b).erase c) =
      bdry (Q.erase a) ((Q.erase a).erase c) *
          bdry ((Q.erase a).erase c) (((Q.erase a).erase c).erase b) *
        bdry ((Q.erase b).erase c) (((Q.erase a).erase c).erase b) := by
  have S1 := sq_rel ha hb hab
  have S2 := sq_rel ha hc hac
  have S3 := sq_rel hb hc hbc
  have S4 := sq_rel (Q := Q.erase c) (mem_erase.2 ⟨hac, ha⟩) (mem_erase.2 ⟨hbc, hb⟩) hab
  rw [erase_right_comm (s := Q) (a := c) (b := a), erase_right_comm (s := Q) (a := c) (b := b)]
    at S4
  have hq : bdry (Q.erase b) ((Q.erase a).erase b) ^ 2 = 1 := by
    rw [erase_right_comm]; exact face_sq (mem_erase.2 ⟨hab, ha⟩)
  have hu : bdry (Q.erase c) ((Q.erase a).erase c) ^ 2 = 1 := by
    rw [erase_right_comm]; exact face_sq (mem_erase.2 ⟨hac, ha⟩)
  have hB : bdry ((Q.erase b).erase c) (((Q.erase a).erase c).erase b) ^ 2 = 1 := by
    have e : ((Q.erase a).erase c).erase b = ((Q.erase b).erase c).erase a := by
      ext y; simp only [mem_erase]; tauto
    rw [e]
    exact face_sq (mem_erase.2 ⟨hac, mem_erase.2 ⟨hab, ha⟩⟩)
  exact cube_alg _ _ _ _ _ _ _ _ _ _ _ S1 S2 S3 S4 (face_sq ha) (face_sq hb) hq hu hB

end Signs

/-! ### The substitution `e_j ↦ e_i` commutes with `∂` -/

section Theta

variable {V : Type*} [Fintype V] [LinearOrder V] (i j : V)

/-- The sign `s_G = b_G(G - j) · b_{G-j+i}(G - j)`. -/
noncomputable def sgnS (G : Finset V) : ℝ :=
  bdry G (G.erase j) * bdry (insert i (G.erase j)) (G.erase j)

/-- `θ e_G`. -/
noncomputable def thetaVec (G : Finset V) : Finset V → ℝ :=
  if j ∈ G then (if i ∈ G then 0 else sgnS i j G • Pi.single (insert i (G.erase j)) 1)
  else Pi.single G 1

noncomputable def thetaMat : Matrix (Finset V) (Finset V) ℝ :=
  Matrix.of fun H G => thetaVec i j G H

/-- The full boundary matrix `∂`, `∂_{H,G} = b_G(H)`. -/
noncomputable def bdM : Matrix (Finset V) (Finset V) ℝ := Matrix.of fun H G => bdry G H

lemma bdM_single (A : Finset V) : bdM *ᵥ (Pi.single A 1 : Finset V → ℝ) = bdry A := by
  rw [mulVec_single_one]; rfl

lemma theta_single (A : Finset V) :
    thetaMat i j *ᵥ (Pi.single A 1 : Finset V → ℝ) = thetaVec i j A := by
  rw [mulVec_single_one]; rfl

lemma sum_bdry_single (G : Finset V) :
    ∑ K, bdry G K • (Pi.single K (1 : ℝ) : Finset V → ℝ) = bdry G := by
  funext H
  simp [Finset.sum_apply, Pi.single_apply]

lemma sum_bdry_smul (G : Finset V) (f : Finset V → (Finset V → ℝ)) :
    ∑ K, bdry G K • f K = ∑ x ∈ G, bdry G (G.erase x) • f (G.erase x) := by
  have hinj : Set.InjOn (fun x => G.erase x) (G : Set V) := by
    intro x hx y hy h
    simp only [mem_coe] at hx hy
    by_contra hne
    have hxy : x ∈ G.erase y := mem_erase.2 ⟨hne, hx⟩
    rw [← show G.erase x = G.erase y from h] at hxy
    exact notMem_erase x G hxy
  have e := sum_image (f := fun K => bdry G K • f K) hinj
  rw [← e]
  symm
  apply sum_subset (subset_univ _)
  intro K _ hK
  rw [bdry_eq_zero, zero_smul]
  rintro ⟨x, hx, rfl⟩
  exact hK (mem_image_of_mem _ hx)

lemma sgnS_sq {G : Finset V} (hj : j ∈ G) (hi : i ∉ G) : sgnS i j G ^ 2 = 1 := by
  have hi' : i ∉ G.erase j := fun h => hi (mem_of_mem_erase h)
  have h2 := face_sq (mem_insert_self i (G.erase j))
  rw [erase_insert hi'] at h2
  unfold sgnS
  rw [mul_pow, face_sq hj, h2, one_mul]

/-- **`∂ θ = θ ∂`**, column by column. -/
lemma bd_theta (hij : i ≠ j) (G : Finset V) :
    bdM *ᵥ thetaVec i j G = ∑ K, bdry G K • thetaVec i j K := by
  by_cases hj : j ∈ G
  · by_cases hi : i ∈ G
    · -- `i, j ∈ G`: both sides vanish
      have hL : thetaVec i j G = 0 := by rw [thetaVec, if_pos hj, if_pos hi]
      rw [hL, mulVec_zero, sum_bdry_smul]
      have hjG' : j ∈ G.erase i := mem_erase.2 ⟨hij.symm, hj⟩
      rw [← add_sum_erase G _ hi, ← add_sum_erase (G.erase i) _ hjG']
      have hrest : ∑ x ∈ (G.erase i).erase j, bdry G (G.erase x) • thetaVec i j (G.erase x) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        obtain ⟨hxj, hx'⟩ := mem_erase.1 hx
        obtain ⟨hxi, hxG⟩ := mem_erase.1 hx'
        rw [thetaVec, if_pos (mem_erase.2 ⟨hxj.symm, hj⟩), if_pos (mem_erase.2 ⟨hxi.symm, hi⟩),
          smul_zero]
      rw [hrest, add_zero]
      have hTi : thetaVec i j (G.erase i) =
          sgnS i j (G.erase i) • Pi.single (G.erase j) 1 := by
        have hsh : insert i ((G.erase i).erase j) = G.erase j := by
          rw [erase_right_comm, insert_erase (mem_erase.2 ⟨hij, hi⟩)]
        rw [thetaVec, if_pos hjG', if_neg (notMem_erase i G), hsh]
      have hTj : thetaVec i j (G.erase j) = Pi.single (G.erase j) 1 := by
        rw [thetaVec, if_neg (notMem_erase j G)]
      rw [hTi, hTj, smul_smul, ← add_smul]
      have hcoef : bdry G (G.erase i) * sgnS i j (G.erase i) + bdry G (G.erase j) = 0 := by
        have S := sq_rel hi hj hij
        have hsh : insert i ((G.erase i).erase j) = G.erase j := by
          rw [erase_right_comm, insert_erase (mem_erase.2 ⟨hij, hi⟩)]
        have hq : bdry (G.erase j) ((G.erase i).erase j) ^ 2 = 1 := by
          rw [erase_right_comm]; exact face_sq (mem_erase.2 ⟨hij, hi⟩)
        unfold sgnS
        rw [hsh]
        linear_combination bdry (G.erase j) ((G.erase i).erase j) * S -
          bdry G (G.erase j) * hq
      rw [hcoef, zero_smul]
    · -- `j ∈ G`, `i ∉ G`
      have hL : thetaVec i j G = sgnS i j G • Pi.single (insert i (G.erase j)) 1 := by
        rw [thetaVec, if_pos hj, if_neg hi]
      have hiG' : i ∉ G.erase j := fun h => hi (mem_of_mem_erase h)
      have e1 : bdry (insert i (G.erase j)) = ∑ y ∈ insert i (G.erase j),
          bdry (insert i (G.erase j)) ((insert i (G.erase j)).erase y) •
            (Pi.single ((insert i (G.erase j)).erase y) 1 : Finset V → ℝ) := by
        have h := sum_bdry_smul (insert i (G.erase j)) fun K => (Pi.single K (1 : ℝ) : Finset V → ℝ)
        beta_reduce at h
        rw [sum_bdry_single] at h
        exact h
      rw [hL, mulVec_smul, bdM_single, e1, sum_insert hiG', erase_insert hiG',
        sum_bdry_smul G, ← add_sum_erase G _ hj, smul_add, smul_sum]
      congr 1
      · have hTj : thetaVec i j (G.erase j) = Pi.single (G.erase j) 1 := by
          rw [thetaVec, if_neg (notMem_erase j G)]
        rw [hTj, smul_smul]
        congr 1
        have h2 : bdry (insert i (G.erase j)) (G.erase j) ^ 2 = 1 := by
          have := face_sq (mem_insert_self i (G.erase j))
          rwa [erase_insert hiG'] at this
        unfold sgnS
        linear_combination bdry G (G.erase j) * h2
      · refine sum_congr rfl fun x hx => ?_
        obtain ⟨hxj, hxG⟩ := mem_erase.1 hx
        have hxi : x ≠ i := fun h => hi (h ▸ hxG)
        have hshx : insert i ((G.erase x).erase j) = (insert i (G.erase j)).erase x := by
          rw [erase_insert_of_ne (Ne.symm hxi), erase_right_comm]
        have hTx : thetaVec i j (G.erase x) =
            sgnS i j (G.erase x) • Pi.single ((insert i (G.erase j)).erase x) 1 := by
          rw [thetaVec, if_pos (mem_erase.2 ⟨Ne.symm hxj, hj⟩),
            if_neg (fun h => hi (mem_of_mem_erase h)), hshx]
        rw [hTx, smul_smul, smul_smul]
        congr 1
        -- the cube identity with `Q = G ∪ {i}`, `a = i`, `b = j`, `c = x`
        have hc := cube (Q := insert i G) (a := i) (b := j) (c := x) (mem_insert_self i G)
          (mem_insert_of_mem hj) (mem_insert_of_mem hxG) hij (Ne.symm hxi) (Ne.symm hxj)
        rw [erase_insert hi, erase_insert_of_ne hij] at hc
        unfold sgnS
        rw [hshx]
        linear_combination hc
  · -- `j ∉ G`
    have hL : thetaVec i j G = Pi.single G 1 := by rw [thetaVec, if_neg hj]
    rw [hL, bdM_single]
    have hpt : ∀ K, bdry G K • thetaVec i j K = bdry G K • (Pi.single K 1 : Finset V → ℝ) := by
      intro K
      by_cases h0 : bdry G K = 0
      · rw [h0, zero_smul, zero_smul]
      · obtain ⟨x, hx, rfl⟩ := exists_of_bdry_ne_zero h0
        rw [thetaVec, if_neg (fun h => hj (mem_of_mem_erase h))]
    rw [sum_congr rfl fun K _ => hpt K, sum_bdry_single]

lemma bdM_mul_theta (hij : i ≠ j) :
    (bdM : Matrix (Finset V) (Finset V) ℝ) * thetaMat i j = thetaMat i j * bdM := by
  ext H G
  have h := congrFun (bd_theta i j hij G) H
  simp only [mulVec, dotProduct, bdM, of_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  simp only [Matrix.mul_apply, bdM, thetaMat, of_apply]
  rw [h]
  exact sum_congr rfl fun K _ => mul_comm _ _

end Theta

/-! ### `ShiftRankMono` -/

section Mono

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- `e_F` if `F ∈ Y`, else `0`. -/
noncomputable def colY (Y : Finset (Finset V)) (F : Finset V) : Finset V → ℝ :=
  if F ∈ Y then Pi.single F 1 else 0

lemma rank_eq_span (Y : Finset (Finset V)) :
    (bdryMat Y).rank =
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun F => bdM *ᵥ colY Y F)) := by
  rw [← finrank_span_range_col]
  have e : (bdryMat Y).col = fun F => bdM *ᵥ colY Y F := by
    funext F H
    unfold colY
    split_ifs with hF
    · rw [bdM_single]
      show bdryMat Y H F = bdry F H
      simp [bdryMat, hF]
    · rw [mulVec_zero]
      show bdryMat Y H F = 0
      simp [bdryMat, hF]
  rw [e]

/-- **Combinatorial shifting does not increase the boundary rank.** -/
theorem shiftRank_mono (i j : V) (hij : i < j) (Y : Finset (Finset V)) :
    (bdryMat (shiftOp i j Y)).rank ≤ (bdryMat Y).rank := by
  classical
  have hne : i ≠ j := ne_of_lt hij
  -- moved sets and the deformed vectors
  let mv : Finset V → Prop := fun F => j ∈ F ∧ i ∉ F ∧ insert i (F.erase j) ∉ Y
  let u : ℝ → Finset V → Finset V → ℝ := fun ε F =>
    if F ∈ Y then (if mv F then ε • Pi.single F 1 + sgnS i j F • Pi.single (insert i (F.erase j)) 1
      else Pi.single F 1) else 0
  let w : Finset V → Finset V → ℝ := fun F => if F ∈ Y ∧ mv F then Pi.single F 1 else 0
  let v0 : Finset V → Finset V → ℝ := fun F => bdM *ᵥ u 0 F
  let w' : Finset V → Finset V → ℝ := fun F => bdM *ᵥ w F
  have hdec : ∀ ε F, bdM *ᵥ u ε F = v0 F + ε • w' F := by
    intro ε F
    simp only [v0, w', u, w]
    by_cases hF : F ∈ Y
    · by_cases hm : mv F
      · simp only [hF, hm, and_self, if_true, mulVec_add, mulVec_smul, zero_smul, zero_add]
        try abel
      · simp only [hF, hm, and_false, if_true, if_false, mulVec_zero, smul_zero, add_zero]
    · simp only [hF, false_and, if_false, mulVec_zero, smul_zero, add_zero]
  obtain ⟨Bad, hBad⟩ := finrank_span_perturb v0 w'
  obtain ⟨ε, hε⟩ := Infinite.exists_notMem_finset (insert 0 (insert (-1) Bad))
  simp only [mem_insert, not_or] at hε
  obtain ⟨hε0, hε1, hεB⟩ := hε
  set μ : ℝ := ε⁻¹ with hμ
  have hεμ : ε * μ = 1 := mul_inv_cancel₀ hε0
  have hμ1 : 1 + μ ≠ 0 := by
    intro h
    have : μ = -1 := by linarith
    rw [hμ, inv_eq_iff_eq_inv, inv_neg, inv_one] at this
    exact hε1 this
  set ψ : Matrix (Finset V) (Finset V) ℝ := 1 + μ • thetaMat i j with hψ
  have hψc : bdM * ψ = ψ * bdM := by
    rw [hψ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, bdM_mul_theta i j hne]
  have hψs : ∀ F, ψ *ᵥ (Pi.single F 1 : Finset V → ℝ) = Pi.single F 1 + μ • thetaVec i j F := by
    intro F
    rw [hψ, add_mulVec, one_mulVec, smul_mulVec, theta_single]
  set S := Submodule.span ℝ (Set.range fun F => ψ *ᵥ colY Y F) with hS
  have hmemS : ∀ F ∈ Y, ψ *ᵥ (Pi.single F 1 : Finset V → ℝ) ∈ S := by
    intro F hF
    have : ψ *ᵥ colY Y F = ψ *ᵥ Pi.single F 1 := by simp [colY, hF]
    rw [← this]
    exact Submodule.subset_span ⟨F, rfl⟩
  have hfix : ∀ F ∈ Y, j ∉ F → (Pi.single F 1 : Finset V → ℝ) ∈ S := by
    intro F hF hj
    have h1 := hmemS F hF
    have e : (Pi.single F 1 : Finset V → ℝ) + μ • Pi.single F 1 = (1 + μ) • Pi.single F 1 := by
      rw [add_smul, one_smul]
    rw [hψs, thetaVec, if_neg hj, e] at h1
    have := S.smul_mem (1 + μ)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hμ1, one_smul] at this
  -- every `u ε F` lies in `S`
  have hu : ∀ F, u ε F ∈ S := by
    intro F
    dsimp only [u]
    by_cases hF : F ∈ Y
    · rw [if_pos hF]
      by_cases hm : mv F
      · rw [if_pos hm]
        have h1 := S.smul_mem ε (hmemS F hF)
        rw [hψs, thetaVec, if_pos hm.1, if_neg hm.2.1, smul_add, smul_smul ε μ, hεμ,
          one_smul] at h1
        exact h1
      · rw [if_neg hm]
        by_cases hj : j ∈ F
        · by_cases hi : i ∈ F
          · have h1 := hmemS F hF
            rwa [hψs, thetaVec, if_pos hj, if_pos hi, smul_zero, add_zero] at h1
          · have hshY : insert i (F.erase j) ∈ Y := by
              by_contra h; exact hm ⟨hj, hi, h⟩
            have hjsh : j ∉ insert i (F.erase j) := by
              rw [mem_insert, mem_erase]
              rintro (h | ⟨h, _⟩)
              · exact hne h.symm
              · exact h rfl
            have h1 := hmemS F hF
            rw [hψs, thetaVec, if_pos hj, if_neg hi] at h1
            have h2 := S.smul_mem (μ * sgnS i j F) (hfix _ hshY hjsh)
            have := S.sub_mem h1 h2
            rwa [smul_smul, add_sub_cancel_right] at this
        · exact hfix F hF hj
    · rw [if_neg hF]
      exact S.zero_mem
  -- Step A: `rank(S_ij Y) ≤ dim span ∂ u_0`
  have hA : (bdryMat (shiftOp i j Y)).rank ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range v0)) := by
    rw [rank_eq_span]
    refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨T, rfl⟩
    simp only [colY]
    by_cases hT : T ∈ shiftOp i j Y
    · rw [if_pos hT, bdM_single]
      rw [shiftOp, mem_image] at hT
      obtain ⟨F, hF, hFT⟩ := hT
      by_cases hm : mv F
      · have hT' : T = insert i (F.erase j) := by
          rw [← hFT, shiftStep, if_pos hm]
        have hv : v0 F = sgnS i j F • bdry (insert i (F.erase j)) := by
          dsimp only [v0, u]
          rw [if_pos hF, if_pos hm, zero_smul, zero_add, mulVec_smul, bdM_single]
        have hsq := sgnS_sq i j hm.1 hm.2.1
        have : bdry T = sgnS i j F • v0 F := by
          rw [hv, smul_smul, ← pow_two, hsq, one_smul, hT']
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F, rfl⟩)
      · have hT' : T = F := by rw [← hFT, shiftStep, if_neg hm]
        have hv : v0 F = bdry F := by
          dsimp only [v0, u]
          rw [if_pos hF, if_neg hm, bdM_single]
        rw [hT', ← hv]
        exact Submodule.subset_span ⟨F, rfl⟩
    · rw [if_neg hT, mulVec_zero]
      exact Submodule.zero_mem _
  -- Step B: semicontinuity
  have hB := hBad ε hεB
  have hrange : (Set.range fun l => v0 l + ε • w' l) = Set.range fun F => bdM *ᵥ u ε F := by
    congr 1
    funext F
    rw [hdec]
  rw [hrange] at hB
  -- Step C: `dim span ∂ u_ε ≤ dim ∂ ψ W = dim ψ ∂ W ≤ dim ∂ W`
  have hC1 : Module.finrank ℝ (Submodule.span ℝ (Set.range fun F => bdM *ᵥ u ε F)) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun F => bdM *ᵥ (ψ *ᵥ colY Y F))) := by
    refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨F, rfl⟩
    have hmap : Submodule.span ℝ (Set.range fun F => bdM *ᵥ (ψ *ᵥ colY Y F)) =
        S.map (bdM : Matrix (Finset V) (Finset V) ℝ).mulVecLin := by
      rw [hS, Submodule.map_span, ← Set.range_comp]
      rfl
    rw [hmap]
    exact Submodule.mem_map_of_mem (hu F)
  have hC2 : Module.finrank ℝ (Submodule.span ℝ
      (Set.range fun F => bdM *ᵥ (ψ *ᵥ colY Y F))) ≤ (bdryMat Y).rank := by
    have e : (fun F => bdM *ᵥ (ψ *ᵥ colY Y F)) = fun F => ψ *ᵥ (bdM *ᵥ colY Y F) := by
      funext F
      rw [mulVec_mulVec, hψc, ← mulVec_mulVec]
    rw [e, rank_eq_span]
    exact finrank_span_mulVec_le ψ _
  exact hA.trans (hB.trans (hC1.trans hC2))

end Mono

end ShiftRank

open ShiftRank

/-- **`ShiftRankMono`** holds. -/
theorem shiftRankMono : ShiftRankMono := fun _ Y i j hij => shiftRank_mono i j hij Y

/-- **Theorem `thm:rank`.** For every family `Y` of `k`-subsets of `Fin n` (`k ≥ 2`),
`#Y ≤ g_k(rank{b_S : S ∈ Y})`. -/
theorem rankBound (k : ℕ) (hk : 2 ≤ k) : RankBound k :=
  rankBound_of_shiftRankMono k hk shiftRankMono

/-- `ConjB.RankTheorem k` (the same statement as `RankBound k`). -/
theorem rankTheorem (k : ℕ) (hk : 2 ≤ k) : RankTheorem k := rankBound k hk

/-- **Theorem `thm:rank` on any finite linearly ordered vertex type.** -/
theorem rank_bound_general {V : Type} [Fintype V] [LinearOrder V] (k : ℕ) (hk : 2 ≤ k)
    (Y : Finset (Finset V)) (hYk : ∀ S ∈ Y, #S = k) : #Y ≤ g k (bdryMat Y).rank := by
  set e : V ≃o Fin (Fintype.card V) := (Fintype.orderIsoFinOfCardEq V rfl).symm
  set Y' := Y.map e.toEquiv.finsetCongr.toEmbedding
  have hY' : ∀ S ∈ Y', #S = k := by
    intro S hS
    obtain ⟨F, hF, rfl⟩ := mem_map.1 hS
    simp only [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, card_map, hYk F hF]
  have h1 := rankBound k hk _ Y' hY'
  rwa [rank_bdryMat_map, card_map] at h1

/-- **Theorem B(c), `t ≥ rk L`, unconditional.** -/
theorem B_of_rank_le_uncond {V : Type} [Fintype V] [LinearOrder V] {𝓕 : Finset (Finset V)}
    {k : ℕ} (hk : 2 ≤ k) (h𝓕 : ∀ F ∈ 𝓕, #F = k) (t : ℕ) (ht : (laplacian 𝓕).rank ≤ t) :
    BAt 𝓕 k t :=
  B_of_rank_le hk (rankTheorem k hk) h𝓕 t ht

end Simplicial
