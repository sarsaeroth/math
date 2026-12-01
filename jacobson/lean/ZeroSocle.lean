/-
Copyright: see repository README.

# Zero socle: no maximal ideal is invisible to a power of `J` (paper §`sec:thmA`)

* `exists_mul_eq_one_of_le_jacobson_mul_sup` (the engine of `thm:thmA` and `prop:genA`): if `R`
  is left noetherian, `L` a two-sided ideal with `R ⧸ L` left artinian and zero right
  annihilator, and `L ⊆ J L + L m`, then `m` has a left inverse.
* `IsSemilocalRing.exists_mem_forall_mul_one_sub_mem_jacobson`: over a semilocal ring every left
  ideal `𝔪` contains `m` with `x (1 - m) ∈ J` for all `x ∈ 𝔪` (step (1) of the proof of
  `thm:thmA`; the paper writes `1 = i + m` with `i` in the other maximal ideals).
* `not_genA` (`prop:genA`): no two-sided ideal `L` has (i) `R ⧸ L` artinian, (ii) `r.ann(L) = 0`,
  (iii) `L = L 𝔪`, (iv) `L J ⊆ J L + L m`.
* `IsSemilocalRing.jacobson_pow_mul_ne` (**Theorem `thm:thmA`**, first statement):
  `R` semilocal, left noetherian, `r.ann(J) = 0` (zero left socle) ⇒ `Jᵏ 𝔪 ≠ Jᵏ` for every proper
  left ideal `𝔪` (in particular every maximal ideal) and every `k`.
* `IsSemilocalRing.mul_jacobson_pow_ne` (**Theorem `thm:thmA`**, mirror statement):
  `R` semilocal, right noetherian, `l.ann(J) = 0` ⇒ `𝔪 Jᵏ ≠ Jᵏ` for every proper two-sided `𝔪`.
  (The paper derives `l.ann(J) = 0` from `r.ann(J) = 0` by `prop:faithJ`(a), which needs
  Lenagan's theorem; here it is a hypothesis.)
* `isEssential_of_jacobson_le` (`prop:faithJ`(b), left half): if `r.ann(J) = 0`, every two-sided
  ideal containing `J` is an essential left ideal.
* `IsSemilocalRing.op`: `Rᵐᵒᵖ` is semilocal when `R` is.
-/
import Semilocal
import Essential
import Symmetry
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

namespace JacobsonConjecture

open Ideal

section Engine

variable {R : Type*} [Ring R]

/-- Right multiplication by `m`, a left-linear endomorphism of `R`. -/
abbrev rmul (m : R) : R →ₗ[R] R := LinearMap.toSpanSingleton R R m

@[simp] lemma rmul_apply (m r : R) : rmul m r = r * m := rfl

/-- If `z * m = 0 → z = 0`, the same holds for every power of `m`. -/
lemma pow_left_regular {m : R} (hreg : ∀ z : R, z * m = 0 → z = 0) (n : ℕ) :
    ∀ z : R, z * m ^ n = 0 → z = 0 := by
  induction n with
  | zero => intro z hz; simpa using hz
  | succ n ih =>
    intro z hz
    apply ih
    apply hreg
    rw [mul_assoc, ← pow_succ]
    exact hz

/-- **Engine of Theorem `thm:thmA` and Proposition `prop:genA`.** Let `R` be left noetherian and
`L` a two-sided ideal with `R ⧸ L` left artinian and zero right annihilator. If
`L ⊆ J L + L m`, then `m` has a left inverse. -/
theorem exists_mul_eq_one_of_le_jacobson_mul_sup [IsNoetherianRing R] (L : Ideal R)
    [L.IsTwoSided] [IsArtinian R (R ⧸ L)] (hL : ∀ x : R, (∀ l ∈ L, l * x = 0) → x = 0) (m : R)
    (h : L ≤ Ring.jacobson R * L ⊔ Submodule.map (rmul m) L) : ∃ b : R, b * m = 1 := by
  set N : Submodule R R := Submodule.map (rmul m) L with hNdef
  have hNL : N ≤ L := by
    rintro _ ⟨l, hl, rfl⟩
    exact L.mul_mem_right m hl
  -- (3) Nakayama: `L = L m`
  have hLN : L ≤ N := by
    let L' : Submodule R (R ⧸ N) := Submodule.map N.mkQ L
    have hJL : (Ring.jacobson R * L : Ideal R) = Ring.jacobson R • L := rfl
    have hle : L' ≤ Ring.jacobson R • L' := by
      calc L' ≤ Submodule.map N.mkQ (Ring.jacobson R * L ⊔ N) := Submodule.map_mono h
        _ = Ring.jacobson R • L' := by
          rw [Submodule.map_sup, hJL, Submodule.map_smul'', Submodule.mkQ_map_self, sup_bot_eq]
    have hfg : L'.FG := (IsNoetherian.noetherian L).map _
    have hbot := Submodule.FG.eq_bot_of_le_jacobson_smul hfg hle
    intro x hx
    have : N.mkQ x ∈ L' := Submodule.mem_map_of_mem hx
    rw [hbot, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    exact this
  -- (4) right multiplication by `m` is injective on `L`, hence `m` is left regular
  let f : L →ₗ[R] L := (rmul m).restrict (fun l hl => L.mul_mem_right m hl)
  have hfsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨l, hl, hlm⟩ := hLN hy
    exact ⟨⟨l, hl⟩, Subtype.ext hlm⟩
  have hfinj := IsNoetherian.injective_of_surjective_endomorphism f hfsurj
  have hreg : ∀ z : R, z * m = 0 → z = 0 := by
    intro z hz
    apply hL
    intro l hl
    have h1 : f ⟨l * z, L.mul_mem_right z hl⟩ = f 0 := by
      apply Subtype.ext
      rw [map_zero]
      show l * z * m = 0
      rw [mul_assoc, hz, mul_zero]
    have := congrArg Subtype.val (hfinj h1)
    simpa using this
  -- (5) `L ⊆ R mⁿ` for all `n`; the chain `R mⁿ / L` stabilises
  have hpow : ∀ n : ℕ, L ≤ Submodule.span R {m ^ n} := by
    intro n
    induction n with
    | zero =>
      intro x _
      rw [pow_zero, Submodule.mem_span_singleton]
      exact ⟨x, by simp⟩
    | succ n ih =>
      intro x hx
      obtain ⟨l, hl, rfl⟩ := hLN hx
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 (ih hl)
      rw [Submodule.mem_span_singleton]
      exact ⟨b, by simp [smul_eq_mul, pow_succ, mul_assoc]⟩
  let A : ℕ → Submodule R R := fun n => Submodule.span R {m ^ n}
  have hAanti : ∀ a b, a ≤ b → A b ≤ A a := by
    intro a b hab
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    exact ⟨m ^ c, by rw [smul_eq_mul, ← pow_add, add_comm]⟩
  let g : ℕ →o (Submodule R (R ⧸ L))ᵒᵈ :=
    ⟨fun n => OrderDual.toDual (Submodule.map L.mkQ (A n)), fun a b hab =>
      OrderDual.toDual_le_toDual.mpr (Submodule.map_mono (hAanti a b hab))⟩
  obtain ⟨n0, hn0⟩ := monotone_stabilizes_iff_artinian.mpr inferInstance g
  have hA : A n0 = A (n0 + 1) := by
    have h1 : Submodule.map L.mkQ (A n0) = Submodule.map L.mkQ (A (n0 + 1)) :=
      congrArg OrderDual.ofDual (hn0 (n0 + 1) (Nat.le_succ n0))
    have h2 := congrArg (Submodule.comap L.mkQ) h1
    rwa [Submodule.comap_map_mkQ, Submodule.comap_map_mkQ, sup_eq_right.2 (hpow n0),
      sup_eq_right.2 (hpow (n0 + 1))] at h2
  have hmem : m ^ n0 ∈ A (n0 + 1) := by
    rw [← hA]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hmem
  refine ⟨b, ?_⟩
  have : (b * m - 1) * m ^ n0 = 0 := by
    rw [smul_eq_mul, pow_succ'] at hb
    rw [sub_mul, one_mul, mul_assoc, hb, sub_self]
  exact sub_eq_zero.1 (pow_left_regular hreg n0 _ this)

/-- **Proposition `prop:genA`.** Let `R` be left noetherian, `𝔪` a proper left ideal and
`m ∈ 𝔪` with `x (1 - m) ∈ J` for all `x ∈ 𝔪` (this is what `1 = i + m`, with `i` in the
intersection of the other maximal ideals, provides). There is no two-sided ideal `L` with
(i) `R ⧸ L` left artinian, (ii) `r.ann(L) = 0`, (iii) `L = L 𝔪`, (iv) `L J ⊆ J L + L m`. -/
theorem not_genA [IsNoetherianRing R] (𝔪 : Ideal R) (h𝔪 : 𝔪 ≠ ⊤) {m : R} (hm : m ∈ 𝔪)
    (hsplit : ∀ x ∈ 𝔪, x * (1 - m) ∈ Ring.jacobson R) (L : Ideal R) [L.IsTwoSided]
    [IsArtinian R (R ⧸ L)] (hL : ∀ x : R, (∀ l ∈ L, l * x = 0) → x = 0) (h3 : L * 𝔪 = L)
    (h4 : L * Ring.jacobson R ≤ Ring.jacobson R * L ⊔ Submodule.map (rmul m) L) : False := by
  have hLm : L ≤ L * Ring.jacobson R ⊔ Submodule.map (rmul m) L := by
    refine h3.symm.trans_le (Ideal.mul_le.2 fun l hl x hx => ?_)
    have hsum : l * x = l * (x * (1 - m)) + (l * x) * m := by noncomm_ring
    rw [hsum]
    refine Submodule.add_mem_sup (Ideal.mul_mem_mul hl (hsplit x hx)) ?_
    exact ⟨l * x, L.mul_mem_right x hl, rfl⟩
  have hle : L ≤ Ring.jacobson R * L ⊔ Submodule.map (rmul m) L :=
    hLm.trans (sup_le h4 le_sup_right)
  obtain ⟨b, hb⟩ := exists_mul_eq_one_of_le_jacobson_mul_sup L hL m hle
  apply h𝔪
  rw [eq_top_iff_one, ← hb]
  exact 𝔪.mul_mem_left b hm

end Engine

section ThmA

variable {R : Type*} [Ring R]

/-- Over a semilocal ring every left ideal `𝔪` contains an element `m` with `x (1 - m) ∈ J` for
all `x ∈ 𝔪`: the image of `𝔪` in the semisimple ring `R ⧸ J` is a direct summand. -/
theorem IsSemilocalRing.exists_mem_forall_mul_one_sub_mem_jacobson [IsSemilocalRing R]
    (𝔪 : Ideal R) : ∃ m ∈ 𝔪, ∀ x ∈ 𝔪, x * (1 - m) ∈ Ring.jacobson R := by
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  let 𝔪' : Ideal (R ⧸ Ring.jacobson R) := Ideal.map π 𝔪
  obtain ⟨L', hc⟩ := exists_isCompl 𝔪'
  have h1 : (1 : R ⧸ Ring.jacobson R) ∈ 𝔪' ⊔ L' := by rw [hc.sup_eq_top]; trivial
  obtain ⟨e, he, e', he', hee⟩ := Submodule.mem_sup.1 h1
  obtain ⟨m, hm, rfl⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).1 he
  refine ⟨m, hm, fun x hx => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hx' : π x ∈ 𝔪' := Ideal.mem_map_of_mem π hx
  have hA : π (x * (1 - m)) ∈ 𝔪' := by
    rw [map_mul, map_sub, map_one, mul_sub, mul_one]
    exact sub_mem hx' (𝔪'.mul_mem_left (π x) he)
  have hB : π (x * (1 - m)) ∈ L' := by
    have : 1 - π m = e' := by rw [← hee]; abel
    rw [map_mul, map_sub, map_one, this]
    exact L'.mul_mem_left (π x) he'
  have h0 : π (x * (1 - m)) ∈ 𝔪' ⊓ L' := ⟨hA, hB⟩
  rw [hc.inf_eq_bot, Submodule.mem_bot] at h0
  exact h0

/-- `r.ann(J) = 0` implies `r.ann(Jᵏ) = 0`. -/
lemma rann_jacobson_pow_eq_zero (hrann : ∀ x : R, (∀ j ∈ Ring.jacobson R, j * x = 0) → x = 0)
    (k : ℕ) : ∀ x : R, (∀ j ∈ Ring.jacobson R ^ k, j * x = 0) → x = 0 := by
  induction k with
  | zero =>
    intro x hx
    simpa using hx 1 (by simp [Submodule.pow_zero, Ideal.one_eq_top])
  | succ k ih =>
    intro x hx
    apply ih
    intro j hj
    apply hrann
    intro j' hj'
    rw [← mul_assoc]
    exact hx _ (by rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul hj' hj)

/-- A two-sided ideal kills its quotient. -/
lemma le_annihilator_quotient (L : Ideal R) [L.IsTwoSided] :
    L ≤ Module.annihilator R (R ⧸ L) := by
  intro j hj
  rw [Module.mem_annihilator]
  intro q
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective L q
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
  exact L.mul_mem_right r hj

/-- **Theorem `thm:thmA`** (first statement). Let `R` be semilocal and left noetherian with
`r.ann(J) = {x | J x = 0} = 0` (zero left socle). Then `Jᵏ 𝔪 ≠ Jᵏ` for every proper left
ideal `𝔪` (in particular for every maximal ideal) and every `k`. -/
theorem IsSemilocalRing.jacobson_pow_mul_ne [IsSemilocalRing R] [IsNoetherianRing R]
    (hrann : ∀ x : R, (∀ j ∈ Ring.jacobson R, j * x = 0) → x = 0) (𝔪 : Ideal R) (h𝔪 : 𝔪 ≠ ⊤)
    (k : ℕ) : Ring.jacobson R ^ k * 𝔪 ≠ Ring.jacobson R ^ k := by
  intro heq
  obtain ⟨m, hm, hsplit⟩ := IsSemilocalRing.exists_mem_forall_mul_one_sub_mem_jacobson 𝔪
  have : IsArtinian R (R ⧸ Ring.jacobson R ^ k) :=
    IsSemilocalRing.isArtinian_of_jacobson_pow_le k _ (le_annihilator_quotient _)
  refine not_genA 𝔪 h𝔪 hm hsplit (Ring.jacobson R ^ k) (rann_jacobson_pow_eq_zero hrann k) heq ?_
  refine le_sup_of_le_left (le_of_eq ?_)
  rw [← Submodule.pow_succ, Ideal.IsTwoSided.pow_succ]

/-- The case `𝔪 = J` of `thm:thmA` (the local case, see the remark after it): over a nonzero
semilocal left noetherian ring with `r.ann(J) = 0`, `Jᵏ⁺¹ ≠ Jᵏ` for every `k`; in particular `J`
is not nilpotent. -/
theorem IsSemilocalRing.jacobson_pow_succ_ne [IsSemilocalRing R] [IsNoetherianRing R]
    [Nontrivial R] (hrann : ∀ x : R, (∀ j ∈ Ring.jacobson R, j * x = 0) → x = 0) (k : ℕ) :
    Ring.jacobson R ^ (k + 1) ≠ Ring.jacobson R ^ k := by
  rw [Submodule.pow_succ]
  refine IsSemilocalRing.jacobson_pow_mul_ne hrann _ ?_ k
  exact (Ring.jacobson_lt_top R).ne

/-- **`prop:faithJ`(b), left half.** If `r.ann(J) = 0`, every two-sided ideal `I ⊇ J` is
essential as a left ideal. -/
theorem isEssential_of_jacobson_le (hrann : ∀ x : R, (∀ j ∈ Ring.jacobson R, j * x = 0) → x = 0)
    (I : Ideal R) [I.IsTwoSided] (hI : Ring.jacobson R ≤ I) :
    IsEssential (I : Submodule R R) := by
  intro K hK
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  apply hrann
  intro j hj
  have h1 : j * x ∈ I := I.mul_mem_right x (hI hj)
  have h2 : j * x ∈ K := K.smul_mem j hx
  have := hK.le_bot ⟨h1, h2⟩
  simpa using this

end ThmA

section Mirror

variable {R : Type*} [Ring R]

/-- `Rᵐᵒᵖ` is semilocal when `R` is (`R ⧸ J` semisimple ⇒ `(R ⧸ J)ᵐᵒᵖ` semisimple, and it maps
onto `(Rᵐᵒᵖ ⧸ J(Rᵐᵒᵖ))ᵐᵒᵖ`). -/
theorem IsSemilocalRing.op [IsSemilocalRing R] : IsSemilocalRing Rᵐᵒᵖ := by
  let T := Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ
  let φ : R →+* Tᵐᵒᵖ :=
    { toFun := fun r => MulOpposite.op (Ideal.Quotient.mk _ (MulOpposite.op r))
      map_one' := by simp
      map_mul' := by intro a b; simp [MulOpposite.op_mul]
      map_zero' := by simp
      map_add' := by intro a b; simp }
  have hφ : Function.Surjective φ := by
    intro t
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective t.unop
    refine ⟨s.unop, ?_⟩
    apply MulOpposite.unop_injective
    simpa [φ] using hs
  have hker : ∀ r ∈ Ring.jacobson R, φ r = 0 := by
    intro r hr
    simp only [φ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, MulOpposite.op_eq_zero_iff]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (op_mem_jacobson hr)
  let ψ : R ⧸ Ring.jacobson R →+* Tᵐᵒᵖ := Ideal.Quotient.lift _ φ hker
  have hψ : Function.Surjective ψ := by
    intro t
    obtain ⟨r, hr⟩ := hφ t
    exact ⟨Ideal.Quotient.mk _ r, hr⟩
  have : IsSemisimpleRing Tᵐᵒᵖ := ψ.isSemisimpleRing_of_surjective hψ
  exact ⟨isSemisimpleRing_mulOpposite_iff.1 this⟩

/-- **Theorem `thm:thmA`** (mirror statement). Let `R` be semilocal and right noetherian with
`l.ann(J) = {x | x J = 0} = 0`. Then `𝔪 Jᵏ ≠ Jᵏ` for every proper two-sided ideal `𝔪` and every
`k`. -/
theorem IsSemilocalRing.mul_jacobson_pow_ne [IsSemilocalRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hlann : ∀ x : R, (∀ j ∈ Ring.jacobson R, x * j = 0) → x = 0) (𝔪 : Ideal R) [𝔪.IsTwoSided]
    (h𝔪 : 𝔪 ≠ ⊤) (k : ℕ) : 𝔪 * Ring.jacobson R ^ k ≠ Ring.jacobson R ^ k := by
  have := IsSemilocalRing.op (R := R)
  have hrann : ∀ x : Rᵐᵒᵖ, (∀ j ∈ Ring.jacobson Rᵐᵒᵖ, j * x = 0) → x = 0 := by
    intro x hx
    apply MulOpposite.unop_injective
    apply hlann
    intro j hj
    have := congrArg MulOpposite.unop (hx (MulOpposite.op j) (op_mem_jacobson hj))
    simpa using this
  have hne : opIdeal 𝔪 ≠ ⊤ := by
    intro h
    apply h𝔪
    rw [eq_top_iff_one]
    have : (1 : Rᵐᵒᵖ) ∈ opIdeal 𝔪 := h ▸ Submodule.mem_top
    simpa [mem_opIdeal] using this
  intro heq
  apply IsSemilocalRing.jacobson_pow_mul_ne hrann (opIdeal 𝔪) hne k
  refine le_antisymm (Ideal.mul_le.2 fun a ha b _ => Ideal.mul_mem_right b _ ha) fun x hx => ?_
  have hx' : x.unop ∈ 𝔪 * Ring.jacobson R ^ k := by
    rw [heq]
    exact (op_mem_jacobson_pow_iff k).1 hx
  have key : ∀ y ∈ 𝔪 * Ring.jacobson R ^ k,
      MulOpposite.op y ∈ Ring.jacobson Rᵐᵒᵖ ^ k * opIdeal 𝔪 := by
    intro y hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro a ha b hb
      rw [MulOpposite.op_mul]
      exact Ideal.mul_mem_mul ((op_mem_jacobson_pow_iff k).2 (by simpa using hb))
        (mem_opIdeal.2 (by simpa using ha))
    · intro a b ha hb
      rw [MulOpposite.op_add]
      exact add_mem ha hb
  simpa using key _ hx'

end Mirror

end JacobsonConjecture
