import DuvalReiner
import Cascade

/-!
# Lew's conjecture for shifted complexes

Formalization of Corollary `cor:lewshift` and Lemma `lem:ell` of
`paper_simplicial/simplicial_brouwer.tex`.

* `ell_eq_nat` (Lemma `lem:ell`, identity part): for `k ≥ 2`, `N ≥ k + 1`, `1 ≤ u ≤ N - k + 1`,
  `u N + g_k(C(N-1, k-1) - u) = C(N, k) + C(u, 2) + (k-1) u`, i.e.
  `ℓ_N(u) = C(u,2) + (k-1) u`.
* `lew_comb` (combinatorial complement duality): for a shifted family `Y` of `k`-subsets of
  `Fin N`, `∑_v min(d_v, u) ≤ #Y + C(u,2) + (k-1) u`. The complement of `Y` in `C([N], k)`,
  reflected by `i ↦ N-1-i`, is shifted, and Steps 2–4 (`shifted_capSum_le`) with
  Kruskal–Katona (`card_le_g_sub`) bound its capped degree sum by `(k-1) f + g_k(t)` at
  `t = C(N-1,k-1) - u`; `d_v(Yᶜ) = C(N-1,k-1) - d_v(Y)` turns this into the claim.
  This is the combinatorial shadow of the paper's proof (Theorem `thm:dual` + Theorem B(a)).
* `lew_shifted` (**Corollary `cor:lewshift`**): for a shifted family `Y` of `k`-subsets of
  `Fin n` (`k ≥ 2`) and every `u ≤ #(Finset (Fin n))`,
  `λ₁ + ⋯ + λ_u ≤ f + C(u,2) + (k-1) u`, via `duvalReiner_le` and `lew_comb` on
  `Fin (n + u + k)`.
-/

open Finset
open scoped FinsetFamily

namespace Simplicial

open Cascade

/-! ### Lemma `lem:ell`: evaluating `g_k(C(N-1,k-1) - u)` -/

/-- `cA M j = ∑_{i=2}^{j+1} C(M+i, i)`. -/
def cA (M j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | j + 1 => cA M j + (M + j + 2).choose (j + 2)

/-- `cB M j = ∑_{i=2}^{j+1} C(M+i+1, i+1)`. -/
def cB (M j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | j + 1 => cB M j + (M + j + 3).choose (j + 3)

lemma cA_zero (M : ℕ) : cA M 0 = 0 := rfl

lemma cA_succ (M j : ℕ) : cA M (j + 1) = cA M j + (M + j + 2).choose (j + 2) := rfl

lemma cB_zero (M : ℕ) : cB M 0 = 0 := rfl

lemma cB_succ (M j : ℕ) : cB M (j + 1) = cB M j + (M + j + 3).choose (j + 3) := rfl

lemma cA_add (M j : ℕ) : cA M j + M + 2 = (M + j + 2).choose (j + 1) := by
  induction j with
  | zero => simp [cA_zero]
  | succ j ih =>
    have h2 : (M + (j + 1) + 2).choose (j + 1 + 1) =
        (M + j + 2).choose (j + 1) + (M + j + 2).choose (j + 2) := by
      rw [show M + (j + 1) + 2 = (M + j + 2) + 1 by ring]
      exact Nat.choose_succ_succ' _ _
    rw [h2, cA_succ]
    omega

lemma cB_add (M j : ℕ) : cB M j + (M + 2).choose 2 + M + 2 = (M + j + 3).choose (j + 2) := by
  induction j with
  | zero =>
    have h : (M + 0 + 3).choose (0 + 2) = (M + 2).choose 1 + (M + 2).choose 2 := by
      rw [show M + 0 + 3 = (M + 2) + 1 by ring]
      exact Nat.choose_succ_succ' _ _
    rw [h, Nat.choose_one_right, cB_zero]
    omega
  | succ j ih =>
    have h2 : (M + (j + 1) + 3).choose (j + 1 + 2) =
        (M + j + 3).choose (j + 2) + (M + j + 3).choose (j + 3) := by
      rw [show M + (j + 1) + 3 = (M + j + 3) + 1 by ring]
      exact Nat.choose_succ_succ' _ _
    rw [h2, cB_succ]
    omega

lemma gcas_cA (M j : ℕ) : ∀ r, r ≤ M + 1 →
    gcas (j + 1) (cA M j + r) = cB M j + (r + 1).choose 2 := by
  induction j with
  | zero =>
    intro r _
    have ht : top 1 r = r := top_eq le_rfl (by simp) (by simp)
    have h1 : gcas 1 r = (r + 1).choose 2 := by
      rw [gcas_succ, ht]
      rfl
    simp only [cA_zero, cB_zero, zero_add]
    exact h1
  | succ j ih =>
    intro r hr
    have hA := cA_add M j
    have e : (M + j + 2 + 1).choose (j + 1 + 1) =
        (M + j + 2).choose (j + 1) + (M + j + 2).choose (j + 2) := Nat.choose_succ_succ' _ _
    have htop : top (j + 1 + 1) (cA M (j + 1) + r) = M + j + 2 := by
      apply top_eq (by omega)
      · rw [cA_succ]
        show (M + j + 2).choose (j + 2) ≤ cA M j + (M + j + 2).choose (j + 2) + r
        omega
      · rw [cA_succ]
        show cA M j + (M + j + 2).choose (j + 2) + r < (M + j + 2 + 1).choose (j + 1 + 1)
        omega
    have hsub : cA M (j + 1) + r - (M + j + 2).choose (j + 1 + 1) = cA M j + r := by
      rw [cA_succ]
      show cA M j + (M + j + 2).choose (j + 2) + r - (M + j + 2).choose (j + 2) = cA M j + r
      omega
    rw [gcas_succ (j + 1), htop, hsub, ih r hr, cB_succ]
    show (M + j + 2 + 1).choose (j + 1 + 2) + (cB M j + (r + 1).choose 2) =
      cB M j + (M + j + 3).choose (j + 3) + (r + 1).choose 2
    ring

lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  have h := Nat.choose_succ_succ' n 1
  rw [Nat.choose_one_right] at h
  rw [show (2 : ℕ) = 1 + 1 from rfl, h]
  ring

lemma choose_two_add (r u : ℕ) : (r + u).choose 2 = r.choose 2 + r * u + u.choose 2 := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [show r + (u + 1) = (r + u) + 1 by ring, choose_two_succ (r + u), ih, choose_two_succ u]
    ring

lemma two_mul_choose_two (u : ℕ) : 2 * u.choose 2 + u = u * u := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [choose_two_succ]
    nlinarith [ih]

/-- **Lemma `lem:ell`, identity part.** For `k ≥ 2`, `N ≥ k + 1` and `1 ≤ u ≤ N - k + 1`,
`u N + g_k(C(N-1,k-1) - u) = C(N,k) + C(u,2) + (k-1) u`. -/
theorem ell_eq_nat {k N u : ℕ} (hk : 2 ≤ k) (hN : k + 1 ≤ N) (hu1 : 1 ≤ u) (hu : u + k ≤ N + 1) :
    u * N + g k ((N - 1).choose (k - 1) - u) = N.choose k + u.choose 2 + (k - 1) * u := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + j + 3 := ⟨N - j - 3, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, M + 2 = r + u := ⟨M + 2 - u, by omega⟩
  have hA := cA_add M j
  have hB := cB_add M j
  have hT : (M + j + 3 - 1).choose (j + 2 - 1) = cA M j + M + 2 := by
    rw [show M + j + 3 - 1 = M + j + 2 by omega, show j + 2 - 1 = j + 1 by omega, ← hA]
  have hTu : (M + j + 3 - 1).choose (j + 2 - 1) - u = cA M j + r := by rw [hT]; omega
  have hg : g (j + 2) (cA M j + r) = cB M j + (r + 1).choose 2 :=
    gcas_cA M j r (by omega)
  rw [hTu, hg, ← hB, show j + 2 - 1 = j + 1 by omega]
  have h1 := choose_two_add r u
  have h2 := choose_two_succ r
  have h3 := two_mul_choose_two u
  rw [hr, h1, h2]
  have e : u * (M + j + 3) = u * r + u * u + u * j + u := by
    rw [show M + j + 3 = r + u + j + 1 by omega]; ring
  rw [e]
  zify at h3 hr ⊢
  linear_combination (-1 : ℤ) * h3 - hr

/-! ### Complements of shifted families -/

section Compl

variable {N : ℕ}

/-- Reflection `i ↦ N - 1 - i` applied to a set. -/
def rho (S : Finset (Fin N)) : Finset (Fin N) := S.image Fin.rev

lemma mem_rho {S : Finset (Fin N)} {v : Fin N} : v ∈ rho S ↔ Fin.rev v ∈ S := by
  unfold rho
  rw [mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rwa [Fin.rev_rev]
  · intro h
    exact ⟨_, h, Fin.rev_rev v⟩

lemma rho_rho (S : Finset (Fin N)) : rho (rho S) = S := by
  ext v
  rw [mem_rho, mem_rho, Fin.rev_rev]

lemma rho_injective : Function.Injective (rho (N := N)) :=
  Function.LeftInverse.injective rho_rho

lemma card_rho (S : Finset (Fin N)) : #(rho S) = #S :=
  card_image_of_injective _ Fin.rev_injective

lemma rho_insert_erase (S : Finset (Fin N)) (x y : Fin N) :
    rho (insert y (S.erase x)) = insert (Fin.rev y) ((rho S).erase (Fin.rev x)) := by
  unfold rho
  rw [image_insert, image_erase Fin.rev_injective]

lemma mem_image_rho {X : Finset (Finset (Fin N))} {T : Finset (Fin N)} :
    T ∈ X.image rho ↔ rho T ∈ X := by
  rw [mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rwa [rho_rho]
  · intro h
    exact ⟨_, h, rho_rho T⟩

/-- The reflected complement of a shifted family of `k`-sets is shifted. -/
lemma isShifted_compl {Y : Finset (Finset (Fin N))} (hY : IsShifted Y) (k : ℕ) :
    IsShifted ((powersetCard k univ \ Y).image rho) := by
  intro S hS x hx y hyx hyS
  rw [mem_image_rho] at hS ⊢
  rw [rho_insert_erase]
  obtain ⟨hΩ, hnY⟩ := mem_sdiff.1 hS
  have hx' : Fin.rev x ∈ rho S := mem_rho.2 (by rwa [Fin.rev_rev])
  have hy' : Fin.rev y ∉ rho S := fun h => hyS (by rwa [mem_rho, Fin.rev_rev] at h)
  refine mem_sdiff.2 ⟨?_, fun hin => hnY ?_⟩
  · rw [mem_powersetCard] at hΩ ⊢
    exact ⟨subset_univ _, by rw [card_insert_erase_eq hx' hy', hΩ.2]⟩
  · have hlt : Fin.rev x < Fin.rev y := Fin.rev_lt_rev.2 hyx
    have hxn : Fin.rev x ∉ insert (Fin.rev y) ((rho S).erase (Fin.rev x)) := by
      rw [mem_insert, mem_erase]
      rintro (h | ⟨h, _⟩)
      · exact (ne_of_lt hlt) h
      · exact h rfl
    have := hY _ hin (Fin.rev y) (mem_insert_self _ _) (Fin.rev x) hlt hxn
    rwa [erase_insert (fun h => hy' (mem_of_mem_erase h)), insert_erase hx'] at this

lemma vdeg_image_rho (X : Finset (Finset (Fin N))) (v : Fin N) :
    vdeg (X.image rho) v = vdeg X (Fin.rev v) := by
  unfold vdeg
  have e : (X.image rho).filter (v ∈ ·) = (X.filter (Fin.rev v ∈ ·)).image rho := by
    ext T
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨S, hS, rfl⟩, hv⟩
      exact ⟨S, ⟨hS, mem_rho.1 hv⟩, rfl⟩
    · rintro ⟨S, ⟨hS, hv⟩, rfl⟩
      exact ⟨⟨S, hS, rfl⟩, mem_rho.2 hv⟩
  rw [e, card_image_of_injective _ rho_injective]

lemma vdeg_sdiff {Ω Y : Finset (Finset (Fin N))} (h : Y ⊆ Ω) (v : Fin N) :
    vdeg (Ω \ Y) v + vdeg Y v = vdeg Ω v := by
  unfold vdeg
  simp only [card_filter]
  exact sum_sdiff h

lemma vdeg_powersetCard {k : ℕ} (hk : 1 ≤ k) (v : Fin N) :
    vdeg (powersetCard k (univ : Finset (Fin N))) v = (N - 1).choose (k - 1) := by
  unfold vdeg
  have e : (powersetCard k (univ : Finset (Fin N))).filter (v ∈ ·) =
      (powersetCard (k - 1) (univ.erase v)).image (insert v) := by
    ext T
    simp only [mem_filter, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨⟨-, hT⟩, hv⟩
      refine ⟨T.erase v, ⟨fun x hx => mem_erase.2 ⟨(mem_erase.1 hx).1, mem_univ _⟩, ?_⟩,
        insert_erase hv⟩
      rw [card_erase_of_mem hv, hT]
    · rintro ⟨G, ⟨hG, hGc⟩, rfl⟩
      have hvG : v ∉ G := fun h => (mem_erase.1 (hG h)).1 rfl
      exact ⟨⟨subset_univ _, by rw [card_insert_of_notMem hvG, hGc]; omega⟩, mem_insert_self _ _⟩
  rw [e, card_image_of_injOn, card_powersetCard, card_erase_of_mem (mem_univ v), card_univ,
    Fintype.card_fin]
  intro G1 hG1 G2 hG2 h
  simp only [mem_coe, mem_powersetCard] at hG1 hG2
  have h1 : v ∉ G1 := fun h' => (mem_erase.1 (hG1.1 h')).1 rfl
  have h2 : v ∉ G2 := fun h' => (mem_erase.1 (hG2.1 h')).1 rfl
  have := congrArg (fun X => X.erase v) h
  simpa only [erase_insert h1, erase_insert h2] using this

/-- **Combinatorial Lew bound for shifted families on `Fin N`.** -/
theorem lew_comb {k : ℕ} (hk : 2 ≤ k) (Y : Finset (Finset (Fin N))) (hY : IsShifted Y)
    (hYk : ∀ S ∈ Y, #S = k) (u : ℕ) (hu1 : 1 ≤ u) (hu : u + k ≤ N + 1) (hN : k + 1 ≤ N) :
    ∑ v, min (vdeg Y v) u ≤ #Y + u.choose 2 + (k - 1) * u := by
  set Ω : Finset (Finset (Fin N)) := powersetCard k univ with hΩ
  set T := (N - 1).choose (k - 1) with hTdef
  have hYΩ : Y ⊆ Ω := fun S hS => mem_powersetCard.2 ⟨subset_univ _, hYk S hS⟩
  set X := (Ω \ Y).image rho with hX
  have hXs : IsShifted X := isShifted_compl hY k
  have hXk : ∀ S ∈ X, #S = k := by
    intro S hS
    rw [mem_image_rho] at hS
    rw [← card_rho, (mem_powersetCard.1 (mem_sdiff.1 hS).1).2]
  have hcX : #X + #Y = N.choose k := by
    rw [hX, card_image_of_injective _ rho_injective, card_sdiff_add_card_eq_card hYΩ, hΩ,
      card_powersetCard, card_univ, Fintype.card_fin]
  have hdeg : ∀ w, vdeg (Ω \ Y) w + vdeg Y w = T := fun w => by
    rw [vdeg_sdiff hYΩ, hΩ, vdeg_powersetCard (by omega), hTdef]
  -- `u ≤ T`
  have huT : u ≤ T := by
    have key : ∀ j M, (M + j + 3 - 1).choose (j + 2 - 1) = cA M j + M + 2 := fun j M => by
      rw [show M + j + 3 - 1 = M + j + 2 by omega, show j + 2 - 1 = j + 1 by omega, cA_add]
    obtain ⟨j, hj⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    obtain ⟨M, hM⟩ : ∃ M, N = M + j + 3 := ⟨N - j - 3, by omega⟩
    have h := key j M
    rw [← hj, ← hM] at h
    rw [hTdef, h]
    omega
  set t := T - u with ht
  -- Steps 2–4 and Kruskal–Katona for the complement
  obtain ⟨D, hDX, hsh, hle⟩ := shifted_capSum_le hXs (by omega) hXk t
  have hD := card_le_g_sub hk t D (fun s hs => hXk s (hDX hs)) hsh
  have hgt := self_le_g hk t
  have hboundX : ∑ v, min (vdeg X v) t ≤ (k - 1) * #X + g k t := by
    have := Nat.sub_add_cancel hgt
    linarith
  -- reindex by the reflection
  have hre : ∑ v, min (vdeg X v) t = ∑ w, min (vdeg (Ω \ Y) w) t := by
    simp only [hX, vdeg_image_rho]
    exact Equiv.sum_comp Fin.revPerm (fun w => min (vdeg (Ω \ Y) w) t)
  -- pointwise identity
  have hpt : ∀ w, min (vdeg (Ω \ Y) w) t + vdeg Y w + u = T + min (vdeg Y w) u := by
    intro w
    have := hdeg w
    omega
  have hsum := sum_congr rfl fun w (_ : w ∈ (univ : Finset (Fin N))) => hpt w
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  rw [sum_vdeg hYk] at hsum
  -- `N T = k C(N, k)` and Lemma `ell`
  have hNT : N * T = N.choose k * k := by
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hTdef, Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact Nat.add_one_mul_choose_eq N' k'
  have hell := ell_eq_nat hk hN hu1 hu
  rw [← hTdef, ← ht] at hell
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hboundX hell ⊢
  have hcX' : c * #X + c * #Y = c * N.choose (c + 1) := by rw [← Nat.mul_add, hcX]
  have hk1 : (c + 1) * #Y = c * #Y + #Y := by ring
  have hk2 : N.choose (c + 1) * (c + 1) = c * N.choose (c + 1) + N.choose (c + 1) := by ring
  have hNu : N * u = u * N := Nat.mul_comm _ _
  rw [hre] at hboundX
  linarith

end Compl

/-! ### Corollary `cor:lewshift` -/

section Embed

variable {n N : ℕ}

/-- Shifted families stay shifted, with the same degrees, inside `Fin N ⊇ Fin n`. -/
lemma lew_comb_le (hnN : n ≤ N) {k : ℕ} (hk : 2 ≤ k) (Y : Finset (Finset (Fin n)))
    (hY : IsShifted Y) (hYk : ∀ S ∈ Y, #S = k) (u : ℕ) (hu1 : 1 ≤ u) (hu : u + k ≤ N + 1)
    (hN : k + 1 ≤ N) : ∑ v, min (vdeg Y v) u ≤ #Y + u.choose 2 + (k - 1) * u := by
  set φ : Fin n ↪ Fin N := ⟨Fin.castLE hnN, Fin.castLE_injective hnN⟩ with hφ
  set Y' := Y.image (fun S => S.map φ) with hY'
  have hinj : Function.Injective (fun S : Finset (Fin n) => S.map φ) := map_injective φ
  have hlow : ∀ (w : Fin N) (x : Fin n), w < φ x → ∃ y : Fin n, φ y = w := by
    intro w x hw
    have h1 : (w : ℕ) < (φ x : ℕ) := hw
    have h2 : (φ x : ℕ) = x := rfl
    have h3 := x.isLt
    exact ⟨⟨w, by omega⟩, Fin.ext rfl⟩
  have hφlt : ∀ a b : Fin n, φ a < φ b ↔ a < b := fun a b => by
    simp only [hφ, Function.Embedding.coeFn_mk, Fin.lt_def, Fin.val_castLE]
  have hY's : IsShifted Y' := by
    intro T hT x' hx' y' hyx hyT
    rw [hY', mem_image] at hT
    obtain ⟨S, hS, rfl⟩ := hT
    rw [mem_map] at hx'
    obtain ⟨x, hx, rfl⟩ := hx'
    obtain ⟨y, rfl⟩ := hlow y' x hyx
    have hyS : y ∉ S := fun h => hyT (mem_map_of_mem φ h)
    have := hY S hS x hx y ((hφlt y x).1 hyx) hyS
    rw [hY', mem_image]
    exact ⟨_, this, by simp only [map_insert, map_erase]⟩
  have hY'k : ∀ S ∈ Y', #S = k := by
    intro S hS
    rw [hY', mem_image] at hS
    obtain ⟨S0, hS0, rfl⟩ := hS
    rw [card_map, hYk S0 hS0]
  have hmain := lew_comb hk Y' hY's hY'k u hu1 hu hN
  have hcard : #Y' = #Y := card_image_of_injective _ hinj
  have hdeg : ∀ v, vdeg Y' (φ v) = vdeg Y v := by
    intro v
    unfold vdeg
    have e : Y'.filter (φ v ∈ ·) = (Y.filter (v ∈ ·)).image (fun S => S.map φ) := by
      ext T
      simp only [hY', mem_filter, mem_image]
      constructor
      · rintro ⟨⟨S, hS, rfl⟩, hv⟩
        exact ⟨S, ⟨hS, (mem_map' φ).1 hv⟩, rfl⟩
      · rintro ⟨S, ⟨hS, hv⟩, rfl⟩
        exact ⟨⟨S, hS, rfl⟩, mem_map_of_mem φ hv⟩
    rw [e, card_image_of_injective _ hinj]
  have hzero : ∀ w ∉ univ.map φ, vdeg Y' w = 0 := by
    intro w hw
    unfold vdeg
    rw [card_eq_zero, filter_eq_empty_iff]
    intro T hT hwT
    rw [hY', mem_image] at hT
    obtain ⟨S, -, rfl⟩ := hT
    rw [mem_map] at hwT
    obtain ⟨a, -, rfl⟩ := hwT
    exact hw (mem_map_of_mem φ (mem_univ a))
  have hsum : ∑ w, min (vdeg Y' w) u = ∑ v, min (vdeg Y v) u := by
    have hs := sum_subset (subset_univ (univ.map φ)) (f := fun w => min (vdeg Y' w) u)
      (fun w _ hw => by simp only [hzero w hw, zero_le, min_eq_left])
    rw [← hs, sum_map]
    exact sum_congr rfl fun v _ => by rw [hdeg v]
  rw [← hsum, ← hcard]
  exact hmain

end Embed

/-- **Corollary `cor:lewshift` (Lew's conjecture for shifted complexes).** For a shifted family
`Y` of `k`-subsets of `Fin n` (`k ≥ 2`) and every `u ≤ #(Finset (Fin n))`,
`λ₁ + ⋯ + λ_u ≤ f + C(u, 2) + (k-1) u`. -/
theorem lew_shifted {n k : ℕ} (hk : 2 ≤ k) (Y : Finset (Finset (Fin n))) (hY : IsShifted Y)
    (hYk : ∀ S ∈ Y, #S = k) (u : ℕ) (hu : u ≤ Fintype.card (Finset (Fin n))) :
    ∑ i : Fin u, (laplacian_isHermitian Y).eigenvalues₀ (Fin.castLE hu i) ≤
      #Y + (u.choose 2 : ℝ) + (k - 1) * u := by
  have h1 := duvalReiner_le Y hY u hu
  rcases Nat.eq_zero_or_pos u with rfl | hu1
  · simp
  have h2 := lew_comb_le (N := n + u + k) (by omega) hk Y hY hYk u hu1 (by omega) (by omega)
  have h3 : ∑ v, min (vdeg Y v : ℝ) u = ((∑ v, min (vdeg Y v) u : ℕ) : ℝ) := by
    push_cast; rfl
  have h4 : ((∑ v, min (vdeg Y v) u : ℕ) : ℝ) ≤ ((#Y + u.choose 2 + (k - 1) * u : ℕ) : ℝ) := by
    exact_mod_cast h2
  have hk' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  push_cast at h4
  rw [hk'] at h4
  linarith

end Simplicial
