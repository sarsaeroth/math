import ClassEq

/-!
# Elements of `p'` class size and Sylow subgroups

Paper statements (preprint, Part I, preliminaries and Sylow normality):

* **Lemma `union`**: `p ∤ |x^G|` if and only if `x ∈ C_G(S)` for some
  `S ∈ Syl_p(G)`; hence `N_p = |⋃_{S ∈ Syl_p(G)} C_G(S)|`.
  Lean: `Egyptian.SylowUnion.not_dvd_classSize_iff`, `Egyptian.SylowUnion.Np_eq_card_biUnion`.
* **Lemma F**: if `P ⊴ G` is a (normal) Sylow `p`-subgroup and `P ≠ G`,
  then `#{x ∈ G : |G:P| ∣ |x^G|} < |P|`. In fact every such `x` lies in `P ∖ {1}`.
  Lean: `Egyptian.SylowUnion.mem_of_index_dvd_classSize`, `Egyptian.SylowUnion.lemmaF`.
* **Lemma `normal`(a)**: if `P ⊴ G` then `N_p = |C_G(P)|`, in particular `N_p ∣ |G|`.
  Lean: `Egyptian.SylowUnion.Np_eq_card_centralizer_of_normal`, `Egyptian.SylowUnion.Np_dvd_card_of_normal`.

Here `N_p = #{x ∈ G : p ∤ |x^G|}` (`Egyptian.SylowUnion.Np`).
Only Sylow's theorems and orbit–stabiliser are used.
-/

namespace Egyptian.SylowUnion

open Subgroup Egyptian.ClassEq

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

omit [Finite G] in
lemma mem_centralizer_sylow_iff (x : G) (P : Subgroup G) :
    x ∈ centralizer (P : Set G) ↔ P ≤ centralizer {x} := by
  constructor
  · intro h y hy
    rw [mem_centralizer_singleton_iff]
    exact (mem_centralizer_iff.mp h) y hy
  · intro h
    rw [mem_centralizer_iff]
    intro y hy
    exact mem_centralizer_singleton_iff.mp (h hy)

/-- **Lemma `union`**: `p ∤ |x^G|` iff `x` centralises some Sylow `p`-subgroup. -/
theorem not_dvd_classSize_iff (x : G) :
    ¬ p ∣ classSize x ↔ ∃ P : Sylow p G, x ∈ centralizer (P : Set G) := by
  rw [classSize_eq_index]
  suffices h : ¬ p ∣ (centralizer {x}).index ↔ ∃ P : Sylow p G, (P : Subgroup G) ≤ centralizer {x} by
    rw [h]
    exact exists_congr fun P => (mem_centralizer_sylow_iff x P).symm
  constructor
  · intro hndvd
    -- a Sylow subgroup of `C = C_G(x)` is a Sylow subgroup of `G`
    set C := centralizer ({x} : Set G)
    obtain ⟨Q⟩ : Nonempty (Sylow p C) := inferInstance
    have hcard : Nat.card (Q.map C.subtype) = p ^ (Nat.card G).factorization p := by
      rw [Nat.card_congr (Q.toSubgroup.equivMapOfInjective C.subtype C.subtype_injective).toEquiv.symm,
        Q.card_eq_multiplicity, ← C.card_mul_index, Nat.factorization_mul Nat.card_pos.ne'
        index_ne_zero_of_finite, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
    refine ⟨Sylow.ofCard _ hcard, ?_⟩
    simp only [Sylow.coe_ofCard]
    exact map_subtype_le _
  · rintro ⟨P, hP⟩ hdvd
    exact P.not_dvd_index (hdvd.trans (index_dvd_of_le hP))

/-- The number `N_p = #{x ∈ G : p ∤ |x^G|}`. -/
noncomputable def Np (G : Type*) [Group G] [Fintype G] (p : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : G => ¬ p ∣ classSize x)).card

omit [Finite G] in
lemma card_filter_mem [Fintype G] (H : Subgroup G) [DecidablePred (· ∈ H)] :
    (Finset.univ.filter (· ∈ H)).card = Nat.card H := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

open Classical in
/-- `N_p = |⋃_{S ∈ Syl_p(G)} C_G(S)|`. -/
theorem Np_eq_card_biUnion [Fintype G] [Fintype (Sylow p G)] :
    Np G p = (Finset.univ.biUnion
      (fun P : Sylow p G => Finset.univ.filter (· ∈ centralizer (P : Set G)))).card := by
  unfold Np
  congr 1
  ext x
  simp [not_dvd_classSize_iff]

omit [Finite G] in
/-- If `P` is normal, it is the only Sylow `p`-subgroup. -/
lemma eq_of_normal [Finite (Sylow p G)] (P Q : Sylow p G) (hn : (P : Subgroup G).Normal) :
    Q = P := by
  let _ := Sylow.unique_of_normal P hn
  exact Subsingleton.elim _ _

/-- **Lemma `normal`(a)**: if `P ⊴ G`, then `N_p = |C_G(P)|`. -/
theorem Np_eq_card_centralizer_of_normal [Fintype G] (P : Sylow p G)
    (hn : (P : Subgroup G).Normal) : Np G p = Nat.card (centralizer (P : Set G)) := by
  classical
  unfold Np
  rw [← card_filter_mem]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_dvd_classSize_iff]
  constructor
  · rintro ⟨Q, hQ⟩; rwa [eq_of_normal P Q hn] at hQ
  · intro h; exact ⟨P, h⟩

theorem Np_dvd_card_of_normal [Fintype G] (P : Sylow p G) (hn : (P : Subgroup G).Normal) :
    Np G p ∣ Nat.card G := by
  rw [Np_eq_card_centralizer_of_normal P hn]
  exact card_subgroup_dvd_card _

/-- Key step of **Lemma F**: if `P` is a normal Sylow `p`-subgroup and `|G:P| ∣ |x^G|`,
then `x ∈ P` (indeed `C_G(x) ≤ P`). -/
theorem mem_of_index_dvd_classSize (P : Sylow p G) (hn : (P : Subgroup G).Normal) (x : G)
    (hx : (P : Subgroup G).index ∣ classSize x) : x ∈ P := by
  obtain ⟨k, hk⟩ := hx
  have h1 := classSize_mul_card_centralizer x
  have h2 := (P : Subgroup G).card_mul_index
  -- `|C_G(x)|` divides `|P|`
  have hdvd : Nat.card (centralizer {x}) ∣ Nat.card P := by
    refine ⟨k, ?_⟩
    have hi : (P : Subgroup G).index ≠ 0 := index_ne_zero_of_finite
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi)
    rw [h2, ← h1, hk]; ring
  have hpg : IsPGroup p (centralizer ({x} : Set G)) := by
    obtain ⟨n, hn'⟩ := P.isPGroup.exists_card_eq
    rw [hn'] at hdvd
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
    exact IsPGroup.of_card hm
  obtain ⟨Q, hQ⟩ := hpg.exists_le_sylow
  rw [eq_of_normal P Q hn] at hQ
  exact hQ (mem_centralizer_singleton_iff.mpr rfl)

/-- **Lemma F**: if `P ⊴ G` is a Sylow `p`-subgroup with `P ≠ G`, then fewer than `|P|`
elements `x` satisfy `|G:P| ∣ |x^G|`. -/
theorem lemmaF [Fintype G] [DecidableEq G] (P : Sylow p G) (hn : (P : Subgroup G).Normal)
    (hne : (P : Subgroup G) ≠ ⊤) :
    (Finset.univ.filter (fun x : G => (P : Subgroup G).index ∣ classSize x)).card
      < Nat.card P := by
  classical
  have hsub : Finset.univ.filter (fun x : G => (P : Subgroup G).index ∣ classSize x) ⊆
      ((P : Set G).toFinset.erase 1) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · rintro rfl
      have h1 : classSize (1 : G) = 1 := by
        rw [classSize_eq_index]
        have : centralizer ({1} : Set G) = ⊤ :=
          eq_top_iff.mpr fun y _ => by simp [mem_centralizer_singleton_iff]
        rw [this, index_top]
      rw [h1, Nat.dvd_one, index_eq_one] at hx
      exact hne hx
    · simpa using mem_of_index_dvd_classSize P hn x hx
  calc _ ≤ ((P : Set G).toFinset.erase 1).card := Finset.card_le_card hsub
    _ < (P : Set G).toFinset.card := Finset.card_erase_lt_of_mem (by simp [one_mem])
    _ = Nat.card P := by rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; rfl

end Egyptian.SylowUnion
