/-
Copyright: see repository README.

# The deviation of a poset (Gabriel–Rentschler)

Following McConnell–Robson §6.1 and Goodearl–Warfield ch. 15. For `a ≤ b` in a partial order
`L`, the deviation of the interval `[a, b]` is `−∞ = ⊥` if `a = b`, and otherwise the least
ordinal `α` such that for every descending chain `b ≥ f 0 ≥ f 1 ≥ ⋯ ≥ a` all but finitely many
factor intervals `[f (n+1), f n]` have deviation `< α`.

We avoid the circularity "least ordinal" in the recursion by defining, by well-founded
recursion on `α : WithBot Ordinal`, the predicate `DevLE α a b` ("`[a, b]` has deviation
`≤ α`"):
  `DevLE α a b ↔ a ≤ b ∧ (a = b ∨ ∀ chains f in [a,b], eventually ∃ β < α, DevLE β (f (n+1)) (f n))`
(`devLE_iff`). The deviation itself is `dev a b : WithTop (WithBot Ordinal)`, where `⊤` means
"has no deviation", `⊥` is `−∞`, and `dev a b ≤ α ↔ DevLE α a b` (`dev_le_coe_iff`).

Main results.
* `DevLE.mono`, `devLE_bot_iff` (deviation `−∞` iff trivial), `devLE_zero_iff`
  (deviation `≤ 0` iff descending chains stabilise), `devLE_zero_bot_top_iff`
  (`≤ 0` for `[⊥, ⊤]` iff `WellFoundedLT`).
* `DevLE.of_map`: a map which is monotone and injective on comparable pairs of `[x, y]`
  reflects deviation; corollaries `DevLE.of_strictMonoOn`, `DevLE.of_strictMono`,
  `devLE_orderIso_iff`, `DevLE.subinterval`.
* `DevLE.trans` (modular lattices): `[a,c]`, `[c,b]` of deviation `≤ α` ⇒ `[a,b]` too.
* `exists_devLE`: every interval of a poset with ACC (`WellFoundedGT`) has a deviation.
* `DevLE.exists_lt_of_iterate`: the "drop lemma" — if `φ` is strictly monotone, `φ b ≤ b`
  and the chain `φⁿ b` stays above `a`, then `[φ b, b]` has deviation strictly below that of
  `[a, b]`.
* The same statements for `dev`: `dev_mono_interval`, `dev_Icc` (interval as a poset), `dev_le_of_strictMono`,
  `dev_orderIso`, `dev_eq_max` (modular), `dev_ne_top` (ACC), `dev_lt_of_iterate`,
  `dev_lt_of_strictMono`, `dev_eq_bot_iff`, `dev_eq_zero_iff`.

Remark (duals). The deviation is *not* invariant under passing to the order dual: e.g. the
lattice of ideals of `ℤ` has deviation `1`, its dual is artinian and has deviation `0`. Only
order isomorphisms (`dev_orderIso`) preserve it; an order anti-isomorphism exchanges
descending with ascending chains.
-/
import Mathlib.Order.ModularLattice
import Mathlib.Order.OrderIsoNat
import Mathlib.SetTheory.Ordinal.Family

universe u w

namespace JacobsonConjecture

namespace Deviation

open Function

section PartialOrder

variable {L : Type u} [PartialOrder L]

/-- `DevLE α a b`: the interval `[a, b]` has deviation `≤ α` (with `α = ⊥` meaning `−∞`).
Defined by well-founded recursion on `α`. -/
def DevLE : WithBot Ordinal.{w} → L → L → Prop :=
  (wellFounded_lt (α := WithBot Ordinal.{w})).fix fun α IH a b =>
    a ≤ b ∧ (a = b ∨ ∀ f : ℕ → L, Antitone f → (∀ n, a ≤ f n) → (∀ n, f n ≤ b) →
      ∃ N, ∀ n, N ≤ n → ∃ β, ∃ h : β < α, IH β h (f (n + 1)) (f n))

/-- The chain condition defining "deviation `≤ α`" for a nontrivial interval: along every
descending chain in `[a, b]`, all but finitely many factors have deviation `< α`. -/
def ChainCond (α : WithBot Ordinal.{w}) (a b : L) : Prop :=
  ∀ f : ℕ → L, Antitone f → (∀ n, a ≤ f n) → (∀ n, f n ≤ b) →
    ∃ N, ∀ n, N ≤ n → ∃ β, β < α ∧ DevLE β (f (n + 1)) (f n)

/-- The unfolding equation for `DevLE`. -/
theorem devLE_iff {α : WithBot Ordinal.{w}} {a b : L} :
    DevLE α a b ↔ a ≤ b ∧ (a = b ∨ ChainCond α a b) := by
  rw [DevLE, WellFounded.fix_eq]
  simp only [exists_prop]
  rfl

variable {α α' : WithBot Ordinal.{w}} {a b c d : L}

theorem DevLE.le (h : DevLE α a b) : a ≤ b := (devLE_iff.1 h).1

theorem DevLE.refl (α : WithBot Ordinal.{w}) (a : L) : DevLE α a a :=
  devLE_iff.2 ⟨le_rfl, Or.inl rfl⟩

theorem DevLE.of_eq (α : WithBot Ordinal.{w}) (h : a = b) : DevLE α a b := h ▸ DevLE.refl α a

theorem DevLE.of_chainCond (hab : a ≤ b) (h : ChainCond α a b) : DevLE α a b :=
  devLE_iff.2 ⟨hab, Or.inr h⟩

/-- Deviation `−∞` means the interval is trivial. -/
theorem devLE_bot_iff : DevLE (⊥ : WithBot Ordinal.{w}) a b ↔ a = b := by
  refine ⟨fun h => ?_, DevLE.of_eq ⊥⟩
  rcases devLE_iff.1 h with ⟨hab, heq | hc⟩
  · exact heq
  · obtain ⟨N, hN⟩ := hc (fun _ => b) (fun _ _ _ => le_rfl) (fun _ => hab) (fun _ => le_rfl)
    obtain ⟨β, hβ, -⟩ := hN N le_rfl
    exact absurd hβ not_lt_bot

/-- For `α ≠ ⊥`, deviation `≤ α` gives the chain condition (also for trivial intervals). -/
theorem ChainCond.of_devLE (h : DevLE α a b) (hα : α ≠ ⊥) : ChainCond α a b := by
  rcases devLE_iff.1 h with ⟨-, heq | hc⟩
  · subst heq
    intro f _ haf hfa
    have hf : ∀ n, f n = a := fun n => le_antisymm (hfa n) (haf n)
    exact ⟨0, fun n _ => ⟨⊥, bot_lt_iff_ne_bot.2 hα, by rw [hf, hf]; exact DevLE.refl _ _⟩⟩
  · exact hc

theorem DevLE.mono (h : DevLE α a b) (hαα' : α ≤ α') : DevLE α' a b := by
  rcases devLE_iff.1 h with ⟨hab, heq | hc⟩
  · exact DevLE.of_eq _ heq
  · refine DevLE.of_chainCond hab fun f hf haf hfb => ?_
    obtain ⟨N, hN⟩ := hc f hf haf hfb
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨β, hβ, hd⟩ := hN n hn
    exact ⟨β, lt_of_lt_of_le hβ hαα', hd⟩

/-- A subinterval has deviation at most that of the interval. -/
theorem DevLE.subinterval (h : DevLE α a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    DevLE α c d := by
  rcases devLE_iff.1 h with ⟨-, heq | hc⟩
  · subst heq
    exact DevLE.of_eq _ (le_antisymm hcd (hdb.trans hac))
  · refine DevLE.of_chainCond hcd fun f hf hcf hfd => ?_
    exact hc f hf (fun n => hac.trans (hcf n)) (fun n => (hfd n).trans hdb)

/-- **Embeddings reflect deviation.** If `φ` is monotone and injective on comparable pairs of
`[x, y]`, then `dev [x, y] ≤ dev [φ x, φ y]`. -/
theorem DevLE.of_map {L' : Type*} [PartialOrder L'] (φ : L → L') {x y : L} (hxy : x ≤ y)
    (hmono : ∀ s t, x ≤ s → s ≤ t → t ≤ y → φ s ≤ φ t)
    (hinj : ∀ s t, x ≤ s → s ≤ t → t ≤ y → φ s = φ t → s = t)
    (h : DevLE α (φ x) (φ y)) : DevLE α x y := by
  induction α using WellFoundedLT.induction generalizing x y with
  | _ α ih =>
  rcases devLE_iff.1 h with ⟨-, heq | hc⟩
  · exact DevLE.of_eq _ (hinj x y le_rfl hxy le_rfl heq)
  · refine DevLE.of_chainCond hxy fun f hf hxf hfy => ?_
    obtain ⟨N, hN⟩ := hc (φ ∘ f)
      (fun m n hmn => hmono _ _ (hxf _) (hf hmn) (hfy _))
      (fun n => hmono _ _ le_rfl (hxf n) (hfy n))
      (fun n => hmono _ _ (hxf n) (hfy n) le_rfl)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨β, hβ, hd⟩ := hN n hn
    refine ⟨β, hβ, ih β hβ (hf n.le_succ) ?_ ?_ hd⟩
    · exact fun s t h1 h2 h3 => hmono s t ((hxf _).trans h1) h2 (h3.trans (hfy _))
    · exact fun s t h1 h2 h3 => hinj s t ((hxf _).trans h1) h2 (h3.trans (hfy _))

theorem DevLE.of_strictMonoOn {L' : Type*} [PartialOrder L'] {φ : L → L'} {x y : L}
    (hφ : StrictMonoOn φ (Set.Icc x y)) (hxy : x ≤ y) (h : DevLE α (φ x) (φ y)) :
    DevLE α x y := by
  refine DevLE.of_map φ hxy (fun s t h1 h2 h3 => ?_) (fun s t h1 h2 h3 he => ?_) h
  · rcases h2.lt_or_eq with hlt | heq
    · exact (hφ ⟨h1, hlt.le.trans h3⟩ ⟨h1.trans h2, h3⟩ hlt).le
    · rw [heq]
  · by_contra hne
    exact (hφ ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ (lt_of_le_of_ne h2 hne)).ne he

theorem DevLE.of_strictMono {L' : Type*} [PartialOrder L'] {φ : L → L'} {x y : L}
    (hφ : StrictMono φ) (hxy : x ≤ y) (h : DevLE α (φ x) (φ y)) : DevLE α x y :=
  DevLE.of_strictMonoOn (hφ.strictMonoOn _) hxy h

/-- Deviation is invariant under order isomorphisms. -/
theorem devLE_orderIso_iff {L' : Type*} [PartialOrder L'] (e : L ≃o L') :
    DevLE α (e a) (e b) ↔ DevLE α a b := by
  refine ⟨fun h => DevLE.of_strictMono e.strictMono (e.le_iff_le.1 h.le) h, fun h => ?_⟩
  refine DevLE.of_strictMono e.symm.strictMono (e.le_iff_le.2 h.le) ?_
  simpa using h

theorem lt_coe_zero_iff (β : WithBot Ordinal.{w}) :
    β < ((0 : Ordinal.{w}) : WithBot Ordinal.{w}) ↔ β = ⊥ := by
  induction β using WithBot.recBotCoe with
  | bot => simp
  | coe o => simp

/-- Deviation `≤ 0`: every descending chain in `[a, b]` stabilises. -/
theorem devLE_zero_iff :
    DevLE ((0 : Ordinal.{w}) : WithBot Ordinal.{w}) a b ↔ a ≤ b ∧
      ∀ f : ℕ → L, Antitone f → (∀ n, a ≤ f n) → (∀ n, f n ≤ b) →
        ∃ N, ∀ n, N ≤ n → f n = f N := by
  constructor
  · intro h
    refine ⟨h.le, fun f hf haf hfb => ?_⟩
    obtain ⟨N, hN⟩ := ChainCond.of_devLE h (WithBot.coe_ne_bot) f hf haf hfb
    refine ⟨N, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      obtain ⟨β, hβ, hd⟩ := hN n hn
      rw [lt_coe_zero_iff] at hβ
      subst hβ
      rw [devLE_bot_iff] at hd
      rw [hd, ih]
  · rintro ⟨hab, h⟩
    refine DevLE.of_chainCond hab fun f hf haf hfb => ?_
    obtain ⟨N, hN⟩ := h f hf haf hfb
    refine ⟨N, fun n hn => ⟨⊥, WithBot.bot_lt_coe _, ?_⟩⟩
    rw [devLE_bot_iff, hN n hn, hN (n + 1) (hn.trans n.le_succ)]

/-- In a bounded order, `[⊥, ⊤]` has deviation `≤ 0` iff the order is artinian (DCC). -/
theorem devLE_zero_bot_top_iff [BoundedOrder L] :
    DevLE ((0 : Ordinal.{w}) : WithBot Ordinal.{w}) (⊥ : L) ⊤ ↔ WellFoundedLT L := by
  rw [devLE_zero_iff, ← wellFoundedGT_dual_iff, wellFoundedGT_iff_monotone_chain_condition]
  constructor
  · rintro ⟨-, h⟩ a
    obtain ⟨N, hN⟩ := h (fun n => OrderDual.ofDual (a n)) (fun _ _ hmn => a.monotone hmn)
      (fun _ => bot_le) (fun _ => le_top)
    exact ⟨N, fun m hm => (hN m hm).symm⟩
  · intro h
    refine ⟨bot_le, fun f hf _ _ => ?_⟩
    obtain ⟨N, hN⟩ := h ⟨fun n => OrderDual.toDual (f n), fun _ _ hmn => hf hmn⟩
    exact ⟨N, fun n hn => (hN n hn).symm⟩

/-- **Existence for noetherian posets.** If `L` satisfies ACC, every interval `[a, b]` has a
deviation (McConnell–Robson 6.2.3 / Goodearl–Warfield 15.3 in lattice form; no modularity is
needed). -/
theorem exists_devLE [WellFoundedGT L] {a b : L} (hab : a ≤ b) :
    ∃ α : WithBot Ordinal.{u}, DevLE α a b := by
  revert hab
  refine WellFoundedGT.induction (motive := fun c => c ≤ b → ∃ α : WithBot Ordinal.{u}, DevLE α c b)
    a ?_
  intro c ih hcb
  let ι := {d : L // c < d ∧ d ≤ b}
  have hι : ∀ d : ι, ∃ α : WithBot Ordinal.{u}, DevLE α d.1 b := fun d => ih d.1 d.2.1 d.2.2
  choose o ho using hι
  let s : Ordinal.{u} := ⨆ d : ι, WithBot.unbotD 0 (o d)
  refine ⟨((Order.succ s : Ordinal.{u}) : WithBot Ordinal.{u}),
    DevLE.of_chainCond hcb fun f hf hcf hfb => ?_⟩
  by_cases hfix : ∃ n, f n = c
  · obtain ⟨m, hm⟩ := hfix
    refine ⟨m, fun n hn => ⟨⊥, WithBot.bot_lt_coe _, DevLE.of_eq _ ?_⟩⟩
    have e1 : f n = c := le_antisymm ((hf hn).trans hm.le) (hcf n)
    have e2 : f (n + 1) = c := le_antisymm ((hf (hn.trans n.le_succ)).trans hm.le) (hcf _)
    rw [e1, e2]
  · push Not at hfix
    refine ⟨0, fun n _ => ?_⟩
    let d : ι := ⟨f (n + 1), lt_of_le_of_ne (hcf _) (Ne.symm (hfix _)), hfb _⟩
    refine ⟨((WithBot.unbotD 0 (o d) : Ordinal.{u}) : WithBot Ordinal.{u}), ?_, ?_⟩
    · exact WithBot.coe_lt_coe.2
        (Order.lt_succ_iff.2 (Ordinal.le_iSup (fun d : ι => WithBot.unbotD 0 (o d)) d))
    · have hle : o d ≤ ((WithBot.unbotD 0 (o d) : Ordinal.{u}) : WithBot Ordinal.{u}) := by
        induction o d using WithBot.recBotCoe with
        | bot => exact bot_le
        | coe x => simp
      exact ((ho d).mono hle).subinterval le_rfl (hf n.le_succ) (hfb n)

/-- **Drop lemma** (McConnell–Robson 6.1.?/6.3.9 in lattice form). Let `φ` be strictly
monotone with `φ b ≤ b`, and suppose the chain `b ≥ φ b ≥ φ² b ≥ ⋯` stays above `a`. If
`[a, b]` has deviation `≤ α` with `α ≠ −∞`, then `[φ b, b]` has deviation `< α`. -/
theorem DevLE.exists_lt_of_iterate {φ : L → L} (hφ : StrictMono φ) (hb : φ b ≤ b)
    (ha : ∀ n, a ≤ φ^[n] b) (h : DevLE α a b) (hα : α ≠ ⊥) :
    ∃ β, β < α ∧ DevLE β (φ b) b := by
  have hanti : Antitone fun n => φ^[n] b := by
    refine antitone_nat_of_succ_le fun n => ?_
    rw [iterate_succ_apply]
    exact hφ.monotone.iterate n hb
  obtain ⟨N, hN⟩ := ChainCond.of_devLE h hα (fun n => φ^[n] b) hanti ha
    (fun n => hanti (Nat.zero_le n))
  obtain ⟨β, hβ, hd⟩ := hN N le_rfl
  refine ⟨β, hβ, DevLE.of_strictMono (hφ.iterate N) hb ?_⟩
  rwa [iterate_succ_apply] at hd

end PartialOrder

section Modular

variable {L : Type u} [Lattice L] [IsModularLattice L] {α : WithBot Ordinal.{w}}

/-- Modular-lattice isomorphism `[y, y ⊔ (x ⊓ c)] ≅ [y ⊓ c, x ⊓ c]` (for `y ≤ x`), used as an
embedding via `· ⊓ c`. -/
theorem devLE_lower {x y c : L} (hyx : y ≤ x) (h : DevLE α (y ⊓ c) (x ⊓ c)) :
    DevLE α y (y ⊔ x ⊓ c) := by
  have key : ∀ u, y ≤ u → u ≤ y ⊔ x ⊓ c → u = y ⊔ u ⊓ c := by
    intro u hu1 hu2
    have hux : u ≤ x := hu2.trans (sup_le hyx inf_le_left)
    calc u = (y ⊔ x ⊓ c) ⊓ u := (inf_eq_right.2 hu2).symm
      _ = y ⊔ x ⊓ c ⊓ u := sup_inf_assoc_of_le _ hu1
      _ = y ⊔ u ⊓ c := by rw [inf_right_comm, inf_eq_right.2 hux]
  refine DevLE.of_map (· ⊓ c) le_sup_left (fun s t _ hst _ => inf_le_inf_right c hst)
    (fun s t hs hst ht he => ?_) ?_
  · rw [key s hs (hst.trans ht), key t (hs.trans hst) ht]
    have he' : s ⊓ c = t ⊓ c := he
    rw [he']
  · have e : (y ⊔ x ⊓ c) ⊓ c = x ⊓ c := by
      rw [sup_comm, sup_inf_assoc_of_le y (inf_le_right : x ⊓ c ≤ c)]
      exact sup_eq_left.2 (inf_le_inf_right c hyx)
    simp only [e]
    exact h

/-- Modular-lattice isomorphism `[y ⊔ (x ⊓ c), x] ≅ [y ⊔ c, x ⊔ c]` (for `y ≤ x`), used as an
embedding via `· ⊔ c`. -/
theorem devLE_upper {x y c : L} (hyx : y ≤ x) (h : DevLE α (y ⊔ c) (x ⊔ c)) :
    DevLE α (y ⊔ x ⊓ c) x := by
  have key : ∀ u, y ⊔ x ⊓ c ≤ u → u ≤ x → u = (u ⊔ c) ⊓ x := by
    intro u hu1 hu2
    rw [sup_inf_assoc_of_le c hu2, inf_comm]
    exact (sup_eq_left.2 (le_sup_right.trans hu1)).symm
  refine DevLE.of_map (· ⊔ c) (sup_le hyx inf_le_left)
    (fun s t _ hst _ => sup_le_sup_right hst c) (fun s t hs hst ht he => ?_) ?_
  · rw [key s hs (hst.trans ht), key t (hs.trans hst) ht]
    have he' : s ⊔ c = t ⊔ c := he
    rw [he']
  · have e : y ⊔ x ⊓ c ⊔ c = y ⊔ c := by
      rw [sup_assoc, sup_eq_right.2 (inf_le_right : x ⊓ c ≤ c)]
    simp only [e]
    exact h

/-- **Deviation of an extension** (modular lattices): if `[a, c]` and `[c, b]` have deviation
`≤ α`, so does `[a, b]`. -/
theorem DevLE.trans {a c b : L} (h1 : DevLE α a c) (h2 : DevLE α c b) : DevLE α a b := by
  induction α using WellFoundedLT.induction generalizing a b c with
  | _ α ih =>
  have hac := h1.le
  have hcb := h2.le
  rcases eq_or_ne α ⊥ with rfl | hα
  · rw [devLE_bot_iff] at h1 h2 ⊢
    exact h1.trans h2
  have c1 := ChainCond.of_devLE h1 hα
  have c2 := ChainCond.of_devLE h2 hα
  refine DevLE.of_chainCond (hac.trans hcb) fun f hf haf hfb => ?_
  obtain ⟨N1, hN1⟩ := c1 (fun n => f n ⊓ c) (fun m n h => inf_le_inf_right c (hf h))
    (fun n => le_inf (haf n) hac) (fun n => inf_le_right)
  obtain ⟨N2, hN2⟩ := c2 (fun n => f n ⊔ c) (fun m n h => sup_le_sup_right (hf h) c)
    (fun n => le_sup_right) (fun n => sup_le (hfb n) hcb)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  obtain ⟨β1, hβ1, d1⟩ := hN1 n (le_of_max_le_left hn)
  obtain ⟨β2, hβ2, d2⟩ := hN2 n (le_of_max_le_right hn)
  refine ⟨max β1 β2, max_lt hβ1 hβ2, ?_⟩
  have hyx : f (n + 1) ≤ f n := hf n.le_succ
  exact ih _ (max_lt hβ1 hβ2) (devLE_lower hyx (d1.mono (le_max_left _ _)))
    (devLE_upper hyx (d2.mono (le_max_right _ _)))

end Modular

/-! ### The deviation as a value -/

section Dev

variable {L : Type u} [PartialOrder L]

/-- The deviation of the interval `[a, b]`: `⊤` if it has none, `⊥` (= `−∞`) if `a = b`. -/
noncomputable def dev (a b : L) : WithTop (WithBot Ordinal.{u}) := by
  classical
  exact if h : ∃ α : WithBot Ordinal.{u}, DevLE α a b then
    ((wellFounded_lt (α := WithBot Ordinal.{u})).min {α | DevLE α a b} h :
      WithTop (WithBot Ordinal.{u}))
  else ⊤

variable {a b c d : L}

theorem dev_le_coe_iff {α : WithBot Ordinal.{u}} :
    dev a b ≤ (α : WithTop (WithBot Ordinal.{u})) ↔ DevLE α a b := by
  unfold dev
  split_ifs with h
  · rw [WithTop.coe_le_coe]
    constructor
    · intro hle
      exact (wellFounded_lt.min_mem {α | DevLE α a b} h).mono hle
    · intro hα
      exact not_lt.1 (wellFounded_lt.not_lt_min {α | DevLE α a b} hα)
  · simp only [top_le_iff, WithTop.coe_ne_top, false_iff]
    exact fun hα => h ⟨α, hα⟩

theorem dev_ne_top_iff : dev a b ≠ ⊤ ↔ ∃ α : WithBot Ordinal.{u}, DevLE α a b := by
  constructor
  · intro h
    obtain ⟨α, hα⟩ := WithTop.ne_top_iff_exists.1 h
    exact ⟨α, dev_le_coe_iff.1 hα.ge⟩
  · rintro ⟨α, hα⟩
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (dev_le_coe_iff.2 hα)

/-- Comparison principle: if every deviation bound for `[a, b]` is one for `[c, d]`. -/
theorem dev_le_dev_of_imp {L' : Type u} [PartialOrder L'] {c d : L'}
    (h : ∀ α : WithBot Ordinal.{u}, DevLE α a b → DevLE α c d) : dev c d ≤ dev a b := by
  rcases eq_or_ne (dev a b) ⊤ with htop | hne
  · rw [htop]
    exact le_top
  · obtain ⟨α, hα⟩ := WithTop.ne_top_iff_exists.1 hne
    rw [← hα, dev_le_coe_iff]
    exact h α (dev_le_coe_iff.1 hα.ge)

/-- The deviation of a subinterval is at most that of the interval. -/
theorem dev_mono_interval (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) : dev c d ≤ dev a b :=
  dev_le_dev_of_imp fun _ h => h.subinterval hac hcd hdb

theorem dev_le_of_map {L' : Type u} [PartialOrder L'] (φ : L → L') {x y : L} (hxy : x ≤ y)
    (hmono : ∀ s t, x ≤ s → s ≤ t → t ≤ y → φ s ≤ φ t)
    (hinj : ∀ s t, x ≤ s → s ≤ t → t ≤ y → φ s = φ t → s = t) :
    dev x y ≤ dev (φ x) (φ y) :=
  dev_le_dev_of_imp (a := φ x) (b := φ y) fun _ h => DevLE.of_map φ hxy hmono hinj h

theorem dev_le_of_strictMono {L' : Type u} [PartialOrder L'] {φ : L → L'} (hφ : StrictMono φ)
    {x y : L} (hxy : x ≤ y) : dev x y ≤ dev (φ x) (φ y) :=
  dev_le_dev_of_imp (a := φ x) (b := φ y) fun _ h => DevLE.of_strictMono hφ hxy h

/-- Deviation is invariant under order isomorphisms. -/
theorem dev_orderIso {L' : Type u} [PartialOrder L'] (e : L ≃o L') (a b : L) :
    dev (e a) (e b) = dev a b :=
  le_antisymm (dev_le_dev_of_imp (a := a) (b := b) fun _ h => (devLE_orderIso_iff e).2 h)
    (dev_le_dev_of_imp (a := e a) (b := e b) fun _ h => (devLE_orderIso_iff e).1 h)

/-- The deviation of `[a, b]` equals the deviation of the interval `Set.Icc a b` viewed as a
bounded poset in its own right. -/
theorem dev_Icc (hab : a ≤ b) :
    dev (⟨a, le_rfl, hab⟩ : Set.Icc a b) ⟨b, hab, le_rfl⟩ = dev a b := by
  classical
  apply le_antisymm
  · exact dev_le_dev_of_imp fun _ h =>
      DevLE.of_strictMono (φ := Subtype.val) (Subtype.strictMono_coe _) hab h
  · refine dev_le_dev_of_imp fun _ h => ?_
    let φ : L → Set.Icc a b := fun t =>
      if ht : a ≤ t ∧ t ≤ b then ⟨t, ht⟩ else ⟨a, le_rfl, hab⟩
    have hφ : ∀ t (ht : a ≤ t ∧ t ≤ b), φ t = ⟨t, ht⟩ := fun t ht => by simp [φ, ht.1, ht.2]
    refine DevLE.of_map φ hab (fun s t h1 h2 h3 => ?_) (fun s t h1 h2 h3 he => ?_) ?_
    · rw [hφ s ⟨h1, h2.trans h3⟩, hφ t ⟨h1.trans h2, h3⟩]
      exact h2
    · rw [hφ s ⟨h1, h2.trans h3⟩, hφ t ⟨h1.trans h2, h3⟩] at he
      exact congrArg Subtype.val he
    · rw [hφ a ⟨le_rfl, hab⟩, hφ b ⟨hab, le_rfl⟩]
      exact h

theorem dev_eq_bot_iff : dev a b = ⊥ ↔ a = b := by
  rw [← le_bot_iff, ← WithTop.coe_bot, dev_le_coe_iff, devLE_bot_iff]

theorem lt_coe_coe_zero_iff (x : WithTop (WithBot Ordinal.{u})) :
    x < (((0 : Ordinal.{u}) : WithBot Ordinal.{u}) : WithTop (WithBot Ordinal.{u})) ↔
      x ≤ ((⊥ : WithBot Ordinal.{u}) : WithTop (WithBot Ordinal.{u})) := by
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe y =>
    rw [WithTop.coe_lt_coe, WithTop.coe_le_coe, lt_coe_zero_iff, le_bot_iff]

/-- Deviation `0`: nontrivial with all descending chains stabilising. -/
theorem dev_eq_zero_iff :
    dev a b = (((0 : Ordinal.{u}) : WithBot Ordinal.{u}) : WithTop (WithBot Ordinal.{u})) ↔
      a ≠ b ∧ DevLE ((0 : Ordinal.{u}) : WithBot Ordinal.{u}) a b := by
  rw [le_antisymm_iff, dev_le_coe_iff, ← not_lt, lt_coe_coe_zero_iff, dev_le_coe_iff,
    devLE_bot_iff, and_comm]

/-- **Existence**: in a poset with ACC every interval has a deviation. -/
theorem dev_ne_top [WellFoundedGT L] (hab : a ≤ b) : dev a b ≠ ⊤ :=
  dev_ne_top_iff.2 (exists_devLE hab)

/-- **Drop lemma**, value form. -/
theorem dev_lt_of_iterate {φ : L → L} (hφ : StrictMono φ) (hb : φ b ≤ b)
    (ha : ∀ n, a ≤ φ^[n] b) (hab : a ≠ b) (ht : dev a b ≠ ⊤) : dev (φ b) b < dev a b := by
  obtain ⟨α, hα⟩ := WithTop.ne_top_iff_exists.1 ht
  have h := dev_le_coe_iff.1 hα.ge
  have hα0 : α ≠ ⊥ := by
    rintro rfl
    exact hab (devLE_bot_iff.1 h)
  obtain ⟨β, hβ, hd⟩ := h.exists_lt_of_iterate hφ hb ha hα0
  rw [← hα]
  exact lt_of_le_of_lt (dev_le_coe_iff.2 hd) (WithTop.coe_lt_coe.2 hβ)

/-- **Drop lemma** with a bottom element: `dev [φ b, b] < dev [⊥, b]` when `φ` is strictly
monotone, `φ b ≤ b`, `b ≠ ⊥` and `[⊥, b]` has a deviation. -/
theorem dev_lt_of_strictMono [OrderBot L] {φ : L → L} (hφ : StrictMono φ) (hb : φ b ≤ b)
    (hne : (⊥ : L) ≠ b) (ht : dev (⊥ : L) b ≠ ⊤) : dev (φ b) b < dev ⊥ b :=
  dev_lt_of_iterate hφ hb (fun _ => bot_le) hne ht

end Dev

section DevModular

variable {L : Type u} [Lattice L] [IsModularLattice L] {a b c : L}

/-- **Deviation of an extension** (modular lattices): `dev [a, b] = max (dev [a, c]) (dev [c, b])`
for `a ≤ c ≤ b`. -/
theorem dev_eq_max (hac : a ≤ c) (hcb : c ≤ b) : dev a b = max (dev a c) (dev c b) := by
  refine le_antisymm ?_ (max_le (dev_mono_interval le_rfl hac hcb)
    (dev_mono_interval hac hcb le_rfl))
  rcases eq_or_ne (dev a c) ⊤ with h1 | h1
  · rw [h1]; exact le_top.trans (le_max_left _ _)
  rcases eq_or_ne (dev c b) ⊤ with h2 | h2
  · rw [h2]; exact le_top.trans (le_max_right _ _)
  obtain ⟨α1, e1⟩ := WithTop.ne_top_iff_exists.1 h1
  obtain ⟨α2, e2⟩ := WithTop.ne_top_iff_exists.1 h2
  rw [← e1, ← e2, ← WithTop.coe_max, dev_le_coe_iff]
  exact DevLE.trans ((dev_le_coe_iff.1 e1.ge).mono (le_max_left _ _))
    ((dev_le_coe_iff.1 e2.ge).mono (le_max_right _ _))

end DevModular

end Deviation

end JacobsonConjecture
