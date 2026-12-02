import Minkowski

/-!
# Sublattices of `ℤ²` of prime index, and Lemma M for all of them

* `index_prime_classify`: a subgroup `L ≤ ℤ²` of prime index `p` is either
  `{e : p ∣ e₀ - c e₁}` for some `c ∈ ℤ` (basis `(p, 0), (c, 1)`) or `{e : p ∣ e₁}`
  (basis `(1, 0), (0, p)`).
* `minkowski_index_prime` (**Lemma M core, Minkowski**): every sublattice of `ℤ²` of prime index
  `p` contains `e ≠ 0` with `h(e) ≤ 2√(p/V)`.
* `lemmaM_index_prime`: if `N ≠ 0` divides `u_e - v_e` for every `e` in such a lattice, then
  `log |N| < c_M √p`.
-/

namespace NonWieferich

/-- If `t • g ∈ L`, `p • g ∈ L` and `p ∤ t` (`p` prime), then `g ∈ L`. -/
lemma mem_of_smul_mem {p : ℕ} (hp : p.Prime) (L : AddSubgroup (Fin 2 → ℤ)) {g : Fin 2 → ℤ}
    {t : ℤ} (ht : t • g ∈ L) (hpg : (p : ℤ) • g ∈ L) (hpt : ¬ (p : ℤ) ∣ t) : g ∈ L := by
  have hcop : IsCoprime (p : ℤ) t :=
    (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hpt
  obtain ⟨u, v, huv⟩ := hcop
  have : g = u • ((p : ℤ) • g) + v • (t • g) := by
    rw [smul_smul, smul_smul, ← add_smul, huv, one_smul]
  rw [this]
  exact L.add_mem (L.zsmul_mem hpg u) (L.zsmul_mem ht v)

lemma decomp (e : Fin 2 → ℤ) : e = e 0 • ![1, 0] + e 1 • ![0, 1] := by
  ext i; fin_cases i <;> simp

/-- **Sublattices of prime index.** -/
theorem index_prime_classify {p : ℕ} (hp : p.Prime) (L : AddSubgroup (Fin 2 → ℤ))
    (hL : L.index = p) :
    (∃ c : ℤ, ∀ e : Fin 2 → ℤ, e ∈ L ↔ (p : ℤ) ∣ e 0 - c * e 1) ∨
      (∀ e : Fin 2 → ℤ, e ∈ L ↔ (p : ℤ) ∣ e 1) := by
  have hpmem : ∀ g : Fin 2 → ℤ, (p : ℤ) • g ∈ L := by
    intro g
    have := L.nsmul_index_mem g
    rw [hL] at this
    rwa [natCast_zsmul]
  set e₀ : Fin 2 → ℤ := ![1, 0]
  set e₁ : Fin 2 → ℤ := ![0, 1]
  by_cases h0 : e₀ ∈ L
  · right
    intro e
    constructor
    · intro he
      by_contra hpe
      have h1 : (e 1) • e₁ ∈ L := by
        have : (e 1) • e₁ = e - (e 0) • e₀ := by rw [decomp e]; ext i; fin_cases i <;> simp [e₀, e₁]
        rw [this]; exact L.sub_mem he (L.zsmul_mem h0 _)
      have he1 : e₁ ∈ L := mem_of_smul_mem hp L h1 (hpmem e₁) hpe
      have htop : L = ⊤ := by
        rw [eq_top_iff]; intro g _
        rw [decomp g]; exact L.add_mem (L.zsmul_mem h0 _) (L.zsmul_mem he1 _)
      rw [AddSubgroup.index_eq_one.mpr htop] at hL
      exact hp.one_lt.ne hL
    · rintro ⟨k, hk⟩
      rw [decomp e, hk, mul_comm, mul_smul]
      exact L.add_mem (L.zsmul_mem h0 _) (L.zsmul_mem (hpmem e₁) _)
  · left
    -- the image of `e₀` generates the quotient, which has prime order
    have hcard : Nat.card ((Fin 2 → ℤ) ⧸ L) = p := hL
    have : Fact (Nat.card ((Fin 2 → ℤ) ⧸ L)).Prime := ⟨hcard ▸ hp⟩
    have hne : (QuotientAddGroup.mk e₀ : (Fin 2 → ℤ) ⧸ L) ≠ 0 := by
      rwa [Ne, QuotientAddGroup.eq_zero_iff]
    have htop : AddSubgroup.zmultiples (QuotientAddGroup.mk e₀ : (Fin 2 → ℤ) ⧸ L) = ⊤ := by
      rcases (AddSubgroup.zmultiples (QuotientAddGroup.mk e₀ :
        (Fin 2 → ℤ) ⧸ L)).eq_bot_or_eq_top_of_prime_card with h | h
      · exfalso; apply hne
        have := AddSubgroup.mem_zmultiples (QuotientAddGroup.mk e₀ : (Fin 2 → ℤ) ⧸ L)
        rw [h, AddSubgroup.mem_bot] at this; exact this
      · exact h
    have hmem : (QuotientAddGroup.mk e₁ : (Fin 2 → ℤ) ⧸ L) ∈
        AddSubgroup.zmultiples (QuotientAddGroup.mk e₀ : (Fin 2 → ℤ) ⧸ L) := by
      rw [htop]; exact AddSubgroup.mem_top _
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    have hv : e₁ - k • e₀ ∈ L := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul, hk,
        sub_self]
    refine ⟨-k, fun e => ?_⟩
    have hv' : e₁ - k • e₀ = ![-k, 1] := by ext i; fin_cases i <;> simp [e₀, e₁]
    rw [hv'] at hv
    have split : e = (e 0 - -k * e 1) • e₀ + (e 1) • ![-k, 1] := by
      ext i; fin_cases i <;> simp [e₀]; ring
    constructor
    · intro he
      by_contra hpe
      have h1 : (e 0 - -k * e 1) • e₀ ∈ L := by
        have : (e 0 - -k * e 1) • e₀ = e - (e 1) • ![-k, 1] := by
          rw [eq_sub_iff_add_eq]; exact split.symm
        rw [this]; exact L.sub_mem he (L.zsmul_mem hv _)
      exact h0 (mem_of_smul_mem hp L h1 (hpmem e₀) hpe)
    · rintro ⟨j, hj⟩
      rw [split, hj, mul_comm, mul_smul]
      exact L.add_mem (L.zsmul_mem (hpmem e₀) _) (L.zsmul_mem hv _)

/-- **Lemma M, Minkowski form, all lattices of prime index.** Every subgroup `L ≤ ℤ²` of prime
index `p` contains `e ≠ 0` with `h(e) ≤ 2√(p/V)`. -/
theorem minkowski_index_prime {p : ℕ} (hp : p.Prime) (L : AddSubgroup (Fin 2 → ℤ))
    (hL : L.index = p) :
    ∃ e ∈ L, e ≠ 0 ∧ height (e 0) (e 1) ≤ 2 * Real.sqrt ((p : ℝ) / V) := by
  rcases index_prime_classify hp L hL with ⟨c, hc⟩ | hc
  · obtain ⟨m, n, hne, hh⟩ := exists_short_vector p 1 hp.pos one_pos c
    refine ⟨![m * p + n * c, n * ((1 : ℕ) : ℤ)], ?_, ?_, ?_⟩
    · rw [hc]; exact ⟨m, by simp; ring⟩
    · intro h0
      have a := congrFun h0 0
      have b := congrFun h0 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at a b
      rcases hne with h | h <;> simp_all
    · simpa using hh
  · obtain ⟨m, n, hne, hh⟩ := exists_short_vector 1 p one_pos hp.pos 0
    refine ⟨![m * ((1 : ℕ) : ℤ) + n * 0, n * p], ?_, ?_, ?_⟩
    · rw [hc]; exact ⟨n, by simp [mul_comm]⟩
    · intro h0
      have a := congrFun h0 0
      have b := congrFun h0 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at a b
      rcases hne with h | h <;> simp_all
    · simpa using hh

/-- **Lemma M, all lattices of prime index.** If `N ≠ 0` divides `u_e - v_e` for every `e` in a
subgroup `L ≤ ℤ²` of prime index `p`, then `log |N| < c_M √p`. -/
theorem lemmaM_index_prime {p : ℕ} (hp : p.Prime) (L : AddSubgroup (Fin 2 → ℤ))
    (hL : L.index = p) (N : ℤ) (hN : N ≠ 0) (hdiv : ∀ e ∈ L, N ∣ uE (e 0) (e 1) - vE (e 0) (e 1)) :
    Real.log |N| < cM * Real.sqrt p := by
  obtain ⟨e, he, hne, hh⟩ := minkowski_index_prime hp L hL
  have hne' : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
    by_contra h; push Not at h; apply hne; ext i; fin_cases i <;> simp [h.1, h.2]
  have huv := uE_ne_vE hne'
  have hu1 : 1 ≤ uE (e 0) (e 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2))
      (one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 3))
  have hv1 : 1 ≤ vE (e 0) (e 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2))
      (one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 3))
  have hle : |N| ≤ |uE (e 0) (e 1) - vE (e 0) (e 1)| :=
    Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr huv)) ((abs_dvd_abs _ _).mpr (hdiv e he))
  have hlt : |uE (e 0) (e 1) - vE (e 0) (e 1)| < max (uE (e 0) (e 1)) (vE (e 0) (e 1)) := by
    rw [abs_lt]; constructor
    · have := le_max_right (uE (e 0) (e 1)) (vE (e 0) (e 1)); linarith
    · have := le_max_left (uE (e 0) (e 1)) (vE (e 0) (e 1)); linarith
  have hNlt : (|N| : ℝ) < max (uE (e 0) (e 1) : ℝ) (vE (e 0) (e 1) : ℝ) := by
    have : ((|N| : ℤ) : ℝ) < ((max (uE (e 0) (e 1)) (vE (e 0) (e 1)) : ℤ) : ℝ) := by
      exact_mod_cast lt_of_le_of_lt hle hlt
    push_cast at this; exact this
  have hN0 : (0 : ℝ) < |(N : ℝ)| := abs_pos.mpr (by exact_mod_cast hN)
  have := Real.log_lt_log hN0 hNlt
  rw [log_max_uE_vE] at this
  rw [← two_sqrt_div]
  exact lt_of_lt_of_le this hh

end NonWieferich
