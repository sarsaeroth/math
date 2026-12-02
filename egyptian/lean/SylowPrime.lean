import SylowUnion

/-!
# Theorem `prime`: Sylow subgroups of prime order

Paper statements (preprint, Part I, Sylow normality):

Let `G` be finite, `p` prime, `P ∈ Syl_p(G)` with `|P| = p` (i.e. `|G|_p = p`), and
`N_p = #{x ∈ G : p ∤ |x^G|}`.

* **Theorem `prime`**: the following are equivalent:
  (a) `P ⊴ G`; (b) `|G| ∣ (p-1)·N_p`; (c) `N_p ∣ |G|`.
  If `P ⊴ G` then `(p-1)·N_p/|G| = (p-1)/|G:C_G(P)|`.
  Lean: `Egyptian.SylowPrime.normal_iff_card_dvd`, `Egyptian.SylowPrime.normal_iff_Np_dvd`,
  `Egyptian.SylowPrime.tfae`, `Egyptian.SylowPrime.ratio_of_normal`.
* The ingredients of **Lemma L1** specialised to `|P| = p`, in the Burnside-free form
  (only Sylow's theorems are used; `K_S` is the *set* of
  `p'`-elements of `C_G(S)`):
  - `t = |N_G(P) : C_G(P)|` divides `p - 1` (`Egyptian.SylowPrime.relIndex_dvd`);
  - `|G| = n_p · t · |C_G(P)|` (`Egyptian.SylowPrime.card_eq`);
  - an element of `C_G(S) ∩ C_G(S')` with `S ≠ S'` is a `p'`-element
    (`Egyptian.SylowPrime.eq_of_mem_centralizer_of_dvd_orderOf`);
  - `p · |K_S| ≤ |C_G(S)|` (`Egyptian.SylowPrime.p_mul_card_regular_le`);
  - the squeeze `n_p (p-1) |C_G(P)| < p · N_p` always, and `N_p < n_p |C_G(P)|` if `P` is
    not normal (`Egyptian.SylowPrime.lower_bound`, `Egyptian.SylowPrime.upper_bound`),
    i.e. `t < |G|/N_p < p t/(p-1) ≤ t + 1`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Egyptian.SylowPrime

open Subgroup Egyptian.ClassEq Egyptian.SylowUnion

variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]

/-! ### Elements of a group of prime order -/

lemma commute_of_card_prime {Q : Subgroup G} (hQ : Nat.card Q = p) {a b : G} (ha : a ∈ Q)
    (hb : b ∈ Q) : Commute a b := by
  have : IsCyclic Q := isCyclic_of_prime_card hQ
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q)
  obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (hg ⟨a, ha⟩)
  obtain ⟨j, hj⟩ := mem_zpowers_iff.mp (hg ⟨b, hb⟩)
  have h : Commute (⟨a, ha⟩ : Q) ⟨b, hb⟩ := by
    rw [← hi, ← hj]; exact Commute.zpow_zpow_self g i j
  exact congrArg Subtype.val h

lemma le_centralizer_self {Q : Subgroup G} (hQ : Nat.card Q = p) :
    Q ≤ centralizer (Q : Set G) := fun a ha =>
  mem_centralizer_iff.mpr fun b hb => (commute_of_card_prime hQ hb ha)

variable [Finite G]

/-- In a group with Sylow subgroups of order `p`: if `x` centralises the Sylow subgroup `Q`
and `p ∣ ord(x)`, then `Q = ⟨x^(ord x / p)⟩`. -/
lemma eq_zpowers_of_mem_centralizer (Q : Sylow p G) (hQ : Nat.card Q = p) {x : G}
    (hx : x ∈ centralizer (Q : Set G)) (hdvd : p ∣ orderOf x) :
    (Q : Subgroup G) = zpowers (x ^ (orderOf x / p)) := by
  set z := x ^ (orderOf x / p)
  have hz : orderOf z = p := orderOf_pow_orderOf_div (orderOf_pos x).ne' hdvd
  have hzp : IsPGroup p (zpowers z) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hz, pow_one])
  have hzN : z ∈ normalizer (Q : Set G) :=
    centralizer_le_normalizer _ (pow_mem hx _)
  have hzQ : z ∈ (Q : Subgroup G) := by
    have : z ∈ zpowers z ⊓ normalizer (Q : Set G) := ⟨mem_zpowers z, hzN⟩
    rw [hzp.inf_normalizer_sylow Q] at this
    exact this.2
  symm
  apply eq_of_le_of_card_ge
  · exact (zpowers_le).mpr hzQ
  · rw [hQ, Nat.card_zpowers, hz]

/-- If `x ∈ C_G(S) ∩ C_G(S')` for Sylow subgroups `S, S'` of order `p` and `p ∣ ord(x)`, then
`S = S'`. Equivalently, the sets `C_G(S) ∩ {p-singular}` are pairwise disjoint. -/
theorem eq_of_mem_centralizer_of_dvd_orderOf (hP : ∀ Q : Sylow p G, Nat.card Q = p)
    (Q₁ Q₂ : Sylow p G) {x : G} (h₁ : x ∈ centralizer (Q₁ : Set G))
    (h₂ : x ∈ centralizer (Q₂ : Set G)) (hdvd : p ∣ orderOf x) : Q₁ = Q₂ :=
  Sylow.ext ((eq_zpowers_of_mem_centralizer Q₁ (hP Q₁) h₁ hdvd).trans
    (eq_zpowers_of_mem_centralizer Q₂ (hP Q₂) h₂ hdvd).symm)

/-- `p · #{p'-elements of C_G(Q)} ≤ |C_G(Q)|` for a Sylow subgroup `Q` of order `p`. -/
theorem p_mul_card_regular_le [Fintype G] [DecidableEq G] (Q : Sylow p G) (hQ : Nat.card Q = p)
    [DecidablePred (· ∈ centralizer (Q : Set G))] [DecidablePred (· ∈ (Q : Subgroup G))] :
    p * (Finset.univ.filter
        (fun x => x ∈ centralizer (Q : Set G) ∧ ¬ p ∣ orderOf x)).card
      ≤ (Finset.univ.filter (· ∈ centralizer (Q : Set G))).card := by
  set R := Finset.univ.filter (fun x => x ∈ centralizer (Q : Set G) ∧ ¬ p ∣ orderOf x)
  set QF := Finset.univ.filter (· ∈ (Q : Subgroup G))
  have hQF : QF.card = p := by rw [card_filter_mem, hQ]
  calc p * R.card = (QF ×ˢ R).card := by rw [Finset.card_product, hQF]
    _ ≤ _ := ?_
  refine Finset.card_le_card_of_injOn (fun yk => yk.1 * yk.2) ?_ ?_
  · rintro ⟨y, k⟩ hyk
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, QF, R] at hyk ⊢
    exact mul_mem (le_centralizer_self hQ hyk.1) hyk.2.1
  · rintro ⟨y, k⟩ hyk ⟨y', k'⟩ hyk' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, QF, R] at hyk hyk' heq
    obtain ⟨hy, hk, hko⟩ := hyk
    obtain ⟨hy', hk', hko'⟩ := hyk'
    set m := orderOf k * orderOf k'
    have hcop : Nat.Coprime m p := by
      apply Nat.Coprime.mul_left
      · exact (Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hko)
      · exact (Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hko')
    have hkm : k ^ m = 1 := by rw [pow_mul, pow_orderOf_eq_one, one_pow]
    have hkm' : k' ^ m = 1 := by
      change k' ^ (orderOf k * orderOf k') = 1
      rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    have c1 : Commute y k := (mem_centralizer_iff.mp hk) y hy
    have c2 : Commute y' k' := (mem_centralizer_iff.mp hk') y' hy'
    have hym : y ^ m = y' ^ m := by
      have := congrArg (· ^ m) heq
      simp only [c1.mul_pow, c2.mul_pow, hkm, hkm', mul_one] at this
      exact this
    have hyy : y = y' := by
      set z := y'⁻¹ * y
      have hzQ : z ∈ (Q : Subgroup G) := mul_mem (inv_mem hy') hy
      have hzm : z ^ m = 1 := by
        rw [((commute_of_card_prime hQ hy' hy).inv_left).mul_pow, inv_pow, hym, inv_mul_cancel]
      have h1 : orderOf z ∣ m := orderOf_dvd_of_pow_eq_one hzm
      have h2 : orderOf z ∣ p := by
        rw [← hQ]
        exact Subgroup.orderOf_dvd_natCard _ hzQ
      have := Nat.eq_one_of_dvd_coprimes hcop h1 h2
      rw [orderOf_eq_one_iff] at this
      exact (inv_mul_eq_one.mp this).symm
    subst hyy
    simp only [Prod.mk.injEq, true_and]
    exact mul_left_cancel heq

/-! ### The numbers `t`, `n_p`, `|C_G(P)|` -/

/-- `t = |N_G(P) : C_G(P)|` divides `p - 1` when `|P| = p` (`N_G(P)/C_G(P) ↪ Aut(C_p)`). -/
theorem relIndex_dvd (P : Sylow p G) (hP : Nat.card P = p) :
    (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) ∣ p - 1 := by
  have key := card_dvd_of_injective _
    (QuotientGroup.kerLift_injective (P : Subgroup G).normalizerMonoidHom)
  rw [normalizerMonoidHom_ker, ← index, ← relIndex] at key
  have : IsCyclic (P : Subgroup G) := isCyclic_of_prime_card hP
  rwa [IsCyclic.card_mulAut, hP, Nat.totient_prime hp.out] at key

lemma mem_centralizer_smul (g x : G) (P : Sylow p G) :
    x ∈ centralizer (P : Set G) ↔ g * x * g⁻¹ ∈ centralizer ((g • P : Sylow p G) : Set G) := by
  rw [Sylow.coe_smul, mem_centralizer_iff, mem_centralizer_iff]
  constructor
  · rintro h _ ⟨y, hy, rfl⟩
    simp only [MulAut.smul_def, MulAut.conj_apply]
    have := h y hy
    calc g * y * g⁻¹ * (g * x * g⁻¹) = g * (y * x) * g⁻¹ := by group
      _ = g * (x * y) * g⁻¹ := by rw [this]
      _ = _ := by group
  · intro h y hy
    have := h (g * y * g⁻¹) ⟨y, hy, by simp [MulAut.smul_def, MulAut.conj_apply]⟩
    have h2 : g * (y * x) * g⁻¹ = g * (x * y) * g⁻¹ := by
      calc g * (y * x) * g⁻¹ = g * y * g⁻¹ * (g * x * g⁻¹) := by group
        _ = g * x * g⁻¹ * (g * y * g⁻¹) := this
        _ = _ := by group
    simpa using h2

/-- All Sylow centralisers have the same order. -/
theorem card_centralizer_sylow_eq (P Q : Sylow p G) :
    Nat.card (centralizer (Q : Set G)) = Nat.card (centralizer (P : Set G)) := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (MulAut.conj g).toEquiv fun x => ?_)
  simpa [MulAut.conj_apply] using mem_centralizer_smul g x P

/-- `|G| = n_p · t · |C_G(P)|`. -/
theorem card_eq (P : Sylow p G) :
    Nat.card G = Nat.card (Sylow p G) *
      (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) *
      Nat.card (centralizer (P : Set G)) := by
  rw [Sylow.card_eq_index_normalizer P, mul_comm (normalizer _).index,
    relIndex_mul_index (centralizer_le_normalizer _), mul_comm, card_mul_index]

/-! ### A strict union bound -/

lemma card_biUnion_lt {ι α : Type*} [DecidableEq ι] [DecidableEq α] (s : Finset ι)
    (f : ι → Finset α) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) {a : α}
    (hai : a ∈ f i) (haj : a ∈ f j) :
    (s.biUnion f).card < ∑ k ∈ s, (f k).card := by
  have hs : s = insert i (s.erase i) := (Finset.insert_erase hi).symm
  have hX : a ∈ (s.erase i).biUnion f :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, hj⟩, haj⟩
  have hinter : 0 < (f i ∩ (s.erase i).biUnion f).card :=
    Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨hai, hX⟩⟩
  have h1 := Finset.card_union_add_card_inter (f i) ((s.erase i).biUnion f)
  have h2 := Finset.card_biUnion_le (s := s.erase i) (t := f)
  rw [← Finset.add_sum_erase s _ hi]
  conv_lhs => rw [hs, Finset.biUnion_insert]
  omega

/-! ### The squeeze -/

/-- **Lower bound**: `n_p (p-1) |C_G(P)| < p · N_p`. -/
theorem lower_bound [Fintype G] (P : Sylow p G) (hP : ∀ Q : Sylow p G, Nat.card Q = p) :
    Nat.card (Sylow p G) * (p - 1) * Nat.card (centralizer (P : Set G)) < p * Np G p := by
  classical
  have : Fintype (Sylow p G) := Fintype.ofFinite _
  set c := Nat.card (centralizer (P : Set G))
  -- the p-singular part of `C_G(Q)`
  let A : Sylow p G → Finset G := fun Q =>
    Finset.univ.filter (fun x => x ∈ centralizer (Q : Set G) ∧ p ∣ orderOf x)
  let R : Sylow p G → Finset G := fun Q =>
    Finset.univ.filter (fun x => x ∈ centralizer (Q : Set G) ∧ ¬ p ∣ orderOf x)
  have hAR : ∀ Q, (A Q).card + (R Q).card = c := by
    intro Q
    rw [show c = Nat.card (centralizer (Q : Set G)) from (card_centralizer_sylow_eq P Q).symm,
      ← card_filter_mem, ← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [A, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]; tauto
    · rw [Finset.disjoint_left]; intro x hx hx'
      simp only [A, R, Finset.mem_filter] at hx hx'; exact hx'.2.2 hx.2.2
  have hR : ∀ Q, p * (R Q).card ≤ c := by
    intro Q
    have := p_mul_card_regular_le Q (hP Q)
    rwa [card_filter_mem, card_centralizer_sylow_eq P Q] at this
  have hA : ∀ Q, (p - 1) * c ≤ p * (A Q).card := by
    intro Q
    have h1 := hAR Q
    have h2 := hR Q
    have hp1 : 1 ≤ p := hp.out.one_lt.le
    zify [hp1] at *
    nlinarith
  have hdisj : (↑(Finset.univ : Finset (Sylow p G)) : Set (Sylow p G)).PairwiseDisjoint A := by
    intro Q₁ _ Q₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    exact hne (eq_of_mem_centralizer_of_dvd_orderOf hP Q₁ Q₂ hx.1 hx'.1 hx.2)
  set D := Finset.univ.biUnion A
  have hD : D.card = ∑ Q, (A Q).card := Finset.card_biUnion hdisj
  have h1D : (1 : G) ∉ D := by
    simp only [D, A, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      orderOf_one, Nat.dvd_one, not_exists, not_and]
    intro _ _ h; exact hp.out.ne_one h
  have hsub : insert 1 D ⊆ Finset.univ.filter (fun x : G => ¬ p ∣ classSize x) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SylowUnion.not_dvd_classSize_iff]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · obtain ⟨Q⟩ : Nonempty (Sylow p G) := inferInstance
      exact ⟨Q, one_mem _⟩
    · simp only [D, A, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨Q, hQ, -⟩ := hx
      exact ⟨Q, hQ⟩
  have hNp : D.card + 1 ≤ Np G p := by
    unfold Np
    rw [← Finset.card_insert_of_notMem h1D]
    convert Finset.card_le_card hsub
  have hsum : Nat.card (Sylow p G) * ((p - 1) * c) ≤ p * D.card := by
    rw [hD, Finset.mul_sum, Nat.card_eq_fintype_card, ← Finset.card_univ, ← smul_eq_mul,
      ← Finset.sum_const]
    exact Finset.sum_le_sum fun Q _ => hA Q
  have hp0 := hp.out.pos
  calc _ = Nat.card (Sylow p G) * ((p - 1) * c) := by ring
    _ ≤ p * D.card := hsum
    _ < p * (D.card + 1) := by nlinarith
    _ ≤ p * Np G p := Nat.mul_le_mul_left _ hNp

/-- **Upper bound**: if `P` is not normal, `N_p < n_p · |C_G(P)|`. -/
theorem upper_bound [Fintype G] (P : Sylow p G) (hn : ¬ (P : Subgroup G).Normal) :
    Np G p < Nat.card (Sylow p G) * Nat.card (centralizer (P : Set G)) := by
  classical
  have : Fintype (Sylow p G) := Fintype.ofFinite _
  -- there is a second Sylow subgroup
  obtain ⟨Q, hQ⟩ : ∃ Q : Sylow p G, Q ≠ P := by
    by_contra h
    push Not at h
    apply hn
    rw [← normalizer_eq_top_iff, eq_top_iff]
    intro g _
    exact Sylow.smul_eq_iff_mem_normalizer.mp (h _)
  rw [Np_eq_card_biUnion]
  calc _ < ∑ Q : Sylow p G, (Finset.univ.filter (· ∈ centralizer (Q : Set G))).card :=
        card_biUnion_lt _ _ (Finset.mem_univ Q) (Finset.mem_univ P) hQ
          (a := 1) (by simp [one_mem]) (by simp [one_mem])
    _ = _ := by
      simp_rw [card_filter_mem, card_centralizer_sylow_eq P]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card (α := Sylow p G)]

/-! ### Arithmetic of the squeeze -/

lemma arith_not_dvd {n t c p N : ℕ} (hn : 0 < n) (hc : 0 < c) (ht0 : 0 < t) (ht : t ≤ p - 1)
    (hp : 1 ≤ p)
    (hL : n * (p - 1) * c < p * N) (hU : N < n * c) : ¬ N ∣ n * t * c := by
  rintro ⟨k, hk⟩
  have hnc : 0 < n * c := Nat.mul_pos hn hc
  have h1 : t < k := by
    have : n * c * t < n * c * k := by
      calc n * c * t = N * k := by rw [← hk]; ring
        _ < n * c * k := by
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · simp at hk; rcases hk with (h | h) | h <;> omega
          · exact Nat.mul_lt_mul_of_pos_right hU hk0
    exact Nat.lt_of_mul_lt_mul_left this
  have h2 : (p - 1) * k < p * t := by
    have : n * c * ((p - 1) * k) < n * c * (p * t) := by
      calc n * c * ((p - 1) * k) = (n * (p - 1) * c) * k := by ring
        _ < (p * N) * k := Nat.mul_lt_mul_of_pos_right hL (by omega)
        _ = n * c * (p * t) := by rw [mul_assoc, ← hk]; ring
    exact Nat.lt_of_mul_lt_mul_left this
  have h3 : p * t ≤ (p - 1) * k := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at *
    nlinarith
  omega

lemma arith_not_dvd' {n t c p N m : ℕ} (hn : 0 < n) (hc : 0 < c) (htm : t * m = p - 1)
    (hp : 2 ≤ p) (hL : n * (p - 1) * c < p * N) (hU : N < n * c) :
    ¬ n * t * c ∣ (p - 1) * N := by
  rintro ⟨k, hk⟩
  have hnc : 0 < n * c := Nat.mul_pos hn hc
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · simp at htm; omega
    · exact h
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at htm; omega
    · exact h
  have hmN : m * N = n * c * k := by
    apply Nat.eq_of_mul_eq_mul_left ht0
    calc t * (m * N) = (p - 1) * N := by rw [← htm]; ring
      _ = _ := by rw [hk]; ring
  have h1 : k < m := by
    have : n * c * k < n * c * m := by
      rw [← hmN]
      calc m * N < m * (n * c) := Nat.mul_lt_mul_of_pos_left hU hm0
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_left this
  have h2 : (p - 1) * m < p * k := by
    have : n * c * ((p - 1) * m) < n * c * (p * k) := by
      calc n * c * ((p - 1) * m) = (n * (p - 1) * c) * m := by ring
        _ < (p * N) * m := Nat.mul_lt_mul_of_pos_right hL hm0
        _ = p * (m * N) := by ring
        _ = n * c * (p * k) := by rw [hmN]; ring
    exact Nat.lt_of_mul_lt_mul_left this
  have hmp : m ≤ p - 1 := by
    calc m = 1 * m := (one_mul m).symm
      _ ≤ t * m := Nat.mul_le_mul_right _ ht0
      _ = p - 1 := htm
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  nlinarith

/-! ### Theorem `prime` -/

lemma card_sylow_eq_p (P : Sylow p G) (hP : Nat.card P = p) (Q : Sylow p G) :
    Nat.card Q = p := by
  rw [Sylow.card_eq_multiplicity, ← Sylow.card_eq_multiplicity P, hP]

lemma card_sylow_eq_one_of_normal (P : Sylow p G) (hn : (P : Subgroup G).Normal) :
    Nat.card (Sylow p G) = 1 := by
  let _ := Sylow.unique_of_normal P hn
  exact Nat.card_unique

lemma relIndex_pos (P : Sylow p G) :
    0 < (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) := by
  have h := card_eq P
  rcases Nat.eq_zero_or_pos ((centralizer (P : Set G)).relIndex (normalizer (P : Set G)))
    with h0 | h0
  · rw [h0, mul_zero, zero_mul] at h; exact absurd h Nat.card_pos.ne'
  · exact h0

/-- The squeeze, packaged: if `P` (of order `p`) is not normal, then
`n_p (p-1) c < p N_p` and `N_p < n_p c`, where `c = |C_G(P)|`. -/
theorem squeeze [Fintype G] (P : Sylow p G) (hP : Nat.card P = p)
    (hn : ¬ (P : Subgroup G).Normal) :
    Nat.card (Sylow p G) * (p - 1) * Nat.card (centralizer (P : Set G)) < p * Np G p ∧
      Np G p < Nat.card (Sylow p G) * Nat.card (centralizer (P : Set G)) :=
  ⟨lower_bound P (card_sylow_eq_p P hP), upper_bound P hn⟩

/-- **Theorem `prime`, (a) ⇔ (c)**: if `|P| = p`, then `P ⊴ G ↔ N_p ∣ |G|`. -/
theorem normal_iff_Np_dvd [Fintype G] (P : Sylow p G) (hP : Nat.card P = p) :
    (P : Subgroup G).Normal ↔ Np G p ∣ Nat.card G := by
  refine ⟨Np_dvd_card_of_normal P, fun hdvd => ?_⟩
  by_contra hn
  obtain ⟨hL, hU⟩ := squeeze P hP hn
  have ht := Nat.le_of_dvd (by have := hp.out.two_le; omega) (relIndex_dvd P hP)
  rw [card_eq P] at hdvd
  exact arith_not_dvd Nat.card_pos Nat.card_pos (relIndex_pos P) ht hp.out.one_lt.le hL hU hdvd

/-- **Theorem `prime`, (a) ⇔ (b)**: if `|P| = p`, then `P ⊴ G ↔ |G| ∣ (p-1) N_p`. -/
theorem normal_iff_card_dvd [Fintype G] (P : Sylow p G) (hP : Nat.card P = p) :
    (P : Subgroup G).Normal ↔ Nat.card G ∣ (p - 1) * Np G p := by
  constructor
  · intro hn
    rw [card_eq P, card_sylow_eq_one_of_normal P hn, one_mul,
      Np_eq_card_centralizer_of_normal P hn]
    exact Nat.mul_dvd_mul_right (relIndex_dvd P hP) _
  · intro hdvd
    by_contra hn
    obtain ⟨hL, hU⟩ := squeeze P hP hn
    obtain ⟨m, hm⟩ := relIndex_dvd P hP
    rw [card_eq P] at hdvd
    exact arith_not_dvd' Nat.card_pos Nat.card_pos hm.symm hp.out.two_le hL hU hdvd

/-- **Theorem `prime`** as a list of equivalent conditions. -/
theorem tfae [Fintype G] (P : Sylow p G) (hP : Nat.card P = p) :
    [(P : Subgroup G).Normal, Nat.card G ∣ (p - 1) * Np G p, Np G p ∣ Nat.card G].TFAE := by
  tfae_have 1 ↔ 2 := normal_iff_card_dvd P hP
  tfae_have 1 ↔ 3 := normal_iff_Np_dvd P hP
  tfae_finish

/-- Last sentence of Theorem `prime`: if `P ⊴ G` then `(p-1) N_p / |G| = (p-1)/|G : C_G(P)|`. -/
theorem ratio_of_normal [Fintype G] (P : Sylow p G) (hn : (P : Subgroup G).Normal) :
    ((p - 1 : ℕ) * Np G p : ℚ) / Nat.card G =
      (p - 1 : ℕ) / (centralizer (P : Set G)).index := by
  rw [Np_eq_card_centralizer_of_normal P hn, ← card_mul_index (centralizer (P : Set G))]
  have h1 : (Nat.card (centralizer (P : Set G)) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h2 : ((centralizer (P : Set G)).index : ℚ) ≠ 0 := by
    exact_mod_cast index_ne_zero_of_finite
  push_cast
  field_simp

/-- Squeeze in rational form (Theorem `prime`, non-normal case):
`t < |G|/N_p < p t/(p-1) ≤ t + 1`. -/
theorem ratio_bounds [Fintype G] (P : Sylow p G) (hP : Nat.card P = p)
    (hn : ¬ (P : Subgroup G).Normal) :
    let t : ℚ := (centralizer (P : Set G)).relIndex (normalizer (P : Set G))
    t < Nat.card G / Np G p ∧ (Nat.card G : ℚ) / Np G p < p * t / (p - 1) ∧
      p * t / (p - 1) ≤ t + 1 := by
  intro t
  obtain ⟨hL, hU⟩ := squeeze P hP hn
  have ht := Nat.le_of_dvd (by have := hp.out.two_le; omega) (relIndex_dvd P hP)
  have hG := card_eq P
  set n := Nat.card (Sylow p G)
  set c := Nat.card (centralizer (P : Set G))
  set T := (centralizer (P : Set G)).relIndex (normalizer (P : Set G))
  have hp2 := hp.out.two_le
  have hn0 : (0 : ℚ) < n := by exact_mod_cast Nat.card_pos
  have hc0 : (0 : ℚ) < c := by exact_mod_cast Nat.card_pos
  have hN0 : (0 : ℚ) < Np G p := by
    have : 0 < Np G p := by
      rcases Nat.eq_zero_or_pos (Np G p) with h | h
      · rw [h] at hL; omega
      · exact h
    exact_mod_cast this
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  have hLq : (n : ℚ) * (p - 1) * c < p * Np G p := by
    have : ((n * (p - 1) * c : ℕ) : ℚ) < ((p * Np G p : ℕ) : ℚ) := by exact_mod_cast hL
    push_cast [Nat.cast_sub hp.out.one_lt.le] at this; linarith
  have hUq : (Np G p : ℚ) < n * c := by exact_mod_cast hU
  have htq : (T : ℚ) ≤ p - 1 := by
    have : ((T : ℕ) : ℚ) ≤ ((p - 1 : ℕ) : ℚ) := by exact_mod_cast ht
    push_cast [Nat.cast_sub hp.out.one_lt.le] at this; linarith
  have hGq : (Nat.card G : ℚ) = n * T * c := by rw [hG]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hN0, hGq]
    have : (0 : ℚ) < T := by exact_mod_cast relIndex_pos P
    nlinarith
  · rw [div_lt_div_iff₀ hN0 (by linarith), hGq]
    have : (0 : ℚ) < T := by exact_mod_cast relIndex_pos P
    have : (0 : ℚ) < n * c * T := by positivity
    nlinarith
  · rw [div_le_iff₀ (by linarith)]
    nlinarith

end Egyptian.SylowPrime
