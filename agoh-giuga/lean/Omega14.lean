import GiugaEq
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Zify
import Mathlib.Tactic.IntervalCases

/-!
# Every odd Giuga number has at least 14 prime factors

Main theorem `card_ge_fourteen`: if `s` is a finite set of odd primes with `#s ≥ 2` and
`p ∣ (∏ q ∈ s.erase p, q) - 1` for every `p ∈ s` (i.e. `n = ∏ s` is a Giuga number),
then `14 ≤ #s`.

Proof outline:
* `odd_giuga_card_mod_four`: `∑_{p} n/p = m n + 1` and `#s ≡ m + 1 (mod 4)`.
* `m ≥ 1` since there are at least two cofactors; `3 m < #s` since every `p ≥ 3`.
* For `#s ≤ 13` only `(#s, m) ∈ {(2,1),(6,1),(10,1),(7,2),(11,2),(12,3),(13,4)}` survive.
* Each is excluded by a kernel-evaluated exhaustive search (`search`) whose soundness is
  proved below (`search_sound`). The search enumerates increasing odd, pairwise coprime
  candidates; at the last level the remaining element is forced.
-/

namespace MathFormal.AgohGiuga

open Finset

/-! ### The search -/

/-- `allFrom f q n` checks `f q && f (q+1) && … && f (q+n-1)`. -/
def allFrom (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | q, n + 1 => f q && allFrom f (q + 1) n

lemma allFrom_eq_false {f : ℕ → Bool} {n q a : ℕ} (h1 : q ≤ a) (h2 : a < q + n)
    (ha : f a = false) : allFrom f q n = false := by
  induction n generalizing q with
  | zero => omega
  | succ n ih =>
    simp only [allFrom, Bool.and_eq_false_iff]
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · left; subst h; exact ha
    · right; exact ih (by omega) (by omega)

/-- `search k P M A last` returns `false` if it finds a possible completion.
State: chosen elements have product `P`, `∑ 1/p = A/P`, target sum `M/P` (`M = m P`),
next element `> last`. Returns `true` when no `k` further elements can complete it. -/
def search : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | 1, P, M, A, last =>
    if A < M then
      !((P - 1) % (M - A) == 0 && decide (last < (P - 1) / (M - A)) &&
          (P - 1) / (M - A) % 2 == 1)
    else true
  | left + 2, P, M, A, last =>
    if A < M then
      allFrom (fun q => !(q % 2 == 1 && Nat.gcd q P == 1) ||
          search (left + 1) (P * q) (M * q) (A * q + P) q)
        (max (last + 1) (P / (M - A) + 1))
        (((left + 2) * P - 1) / (M - A) + 1 - max (last + 1) (P / (M - A) + 1))
    else true

/-! ### Cofactor sums of lists -/

/-- `cof l = ∑_{b ∈ l} (∏ l) / b`. -/
def cof : List ℕ → ℕ
  | [] => 0
  | a :: l => l.prod + a * cof l

lemma prod_pos_of_pos {l : List ℕ} (h : ∀ b ∈ l, 0 < b) : 0 < l.prod :=
  List.prod_pos h

lemma cof_pos {l : List ℕ} (hne : l ≠ []) (h : ∀ b ∈ l, 0 < b) : 1 ≤ cof l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a l =>
    simp only [cof]
    have := prod_pos_of_pos (l := l) fun b hb => h b (List.mem_cons_of_mem a hb)
    omega

lemma cof_le {a : ℕ} {l : List ℕ} (h : ∀ b ∈ l, a ≤ b) : a * cof l ≤ l.length * l.prod := by
  induction l with
  | nil => simp [cof]
  | cons b l ih =>
    have hab : a ≤ b := h b (List.mem_cons_self ..)
    have ih := ih fun c hc => h c (List.mem_cons_of_mem b hc)
    simp only [cof, List.length_cons, List.prod_cons]
    calc a * (l.prod + b * cof l) = a * l.prod + b * (a * cof l) := by ring
      _ ≤ b * l.prod + b * (l.length * l.prod) := by
          gcongr
      _ = (l.length + 1) * (b * l.prod) := by ring

/-! ### Soundness -/

theorem search_sound (left : ℕ) : ∀ (P M A last : ℕ) (l : List ℕ),
    0 < P → 1 ≤ last → A < M → l.length = left + 1 →
    l.Pairwise (fun a b => a < b ∧ Nat.Coprime a b) →
    (∀ a ∈ l, last < a ∧ Odd a ∧ Nat.Coprime a P) →
    A * l.prod + P * cof l = M * l.prod + 1 →
    search (left + 1) P M A last = false := by
  induction left with
  | zero =>
    intro P M A last l hP _ hAM hlen _ hel h
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
    obtain ⟨hla, hodd, -⟩ := hel a (List.mem_singleton_self a)
    simp only [List.prod_cons, List.prod_nil, mul_one, cof] at h
    -- h : A * a + P * (1 + a * 0) = M * a + 1
    have hc : 0 < M - A := by omega
    have key : P - 1 = a * (M - A) := by
      rw [Nat.mul_sub]
      have h' : A * a + P = M * a + 1 := by simpa using h
      rw [mul_comm a M, mul_comm a A]
      omega
    have hodd' : a % 2 = 1 := Nat.odd_iff.mp hodd
    simp only [search, ite_eq_left_iff.mpr (fun h => absurd hAM h), key, Nat.mul_mod_left, Nat.mul_div_cancel _ hc, hodd',
      hla, decide_true, beq_self_eq_true, Bool.and_self, Bool.not_true]
  | succ left ih =>
    intro P M A last l hP hlast hAM hlen hpw hel h
    cases l with
    | nil => simp at hlen
    | cons a l =>
      simp only [List.length_cons, add_left_inj] at hlen
      obtain ⟨hpa, hpw'⟩ := List.pairwise_cons.mp hpw
      obtain ⟨hla, hodd, hcopP⟩ := hel a (List.mem_cons_self ..)
      have hpos : ∀ b ∈ l, 0 < b := fun b hb => by
        have := (hel b (List.mem_cons_of_mem a hb)).1; omega
      have hQ : 0 < l.prod := prod_pos_of_pos hpos
      have hne : l ≠ [] := by intro h0; simp [h0] at hlen
      have hT : 1 ≤ cof l := cof_pos hne hpos
      have hle : a * cof l ≤ (left + 1) * l.prod := by
        have := cof_le (a := a) (l := l) fun b hb => (hpa b hb).1.le
        rwa [hlen] at this
      simp only [List.prod_cons, cof] at h
      -- h : A * (a * Q) + P * (Q + a * T) = M * (a * Q) + 1
      set Q := l.prod
      set T := cof l
      have h2 : (A * a + P) * Q + P * a * T = M * a * Q + 1 := by
        calc (A * a + P) * Q + P * a * T = A * (a * Q) + P * (Q + a * T) := by ring
          _ = M * (a * Q) + 1 := h
          _ = M * a * Q + 1 := by ring
      have ha2 : 2 ≤ a := by omega
      -- lower bound: A a + P < M a
      have hlow : A * a + P < M * a := by
        by_contra hcon
        push Not at hcon
        have h3 : M * a * Q ≤ (A * a + P) * Q := Nat.mul_le_mul_right Q hcon
        have h4 : 1 * 2 * 1 ≤ P * a * T := Nat.mul_le_mul (Nat.mul_le_mul hP ha2) hT
        omega
      -- upper bound: a (M - A) < (left + 2) P
      have hup : a * (M - A) < (left + 2) * P := by
        have hz : ((a * (M - A) : ℕ) : ℤ) * Q < ((left + 2) * P : ℕ) * Q := by
          have hle' : ((a * T : ℕ) : ℤ) ≤ ((left + 1) * Q : ℕ) := by exact_mod_cast hle
          have h2' : (((A * a + P) * Q + P * a * T : ℕ) : ℤ) = ((M * a * Q + 1 : ℕ) : ℤ) := by
            rw [h2]
          push_cast [Nat.cast_sub hAM.le] at hle' h2' ⊢
          nlinarith [hle', h2', (by exact_mod_cast hP : (0 : ℤ) < P)]
        have hz' : a * (M - A) * Q < (left + 2) * P * Q := by exact_mod_cast hz
        exact Nat.lt_of_mul_lt_mul_right hz'
      have hc : 0 < M - A := by omega
      have hlowc : P < a * (M - A) := by
        rw [Nat.mul_sub, mul_comm a M, mul_comm a A]; omega
      -- the recursive call at q = a fails
      have hrec : search (left + 1) (P * a) (M * a) (A * a + P) a = false := by
        refine ih (P * a) (M * a) (A * a + P) a l (Nat.mul_pos hP (by omega)) (by omega) hlow
          hlen hpw' ?_ ?_
        · intro b hb
          obtain ⟨hab, hcop⟩ := hpa b hb
          obtain ⟨-, hoddb, hcopb⟩ := hel b (List.mem_cons_of_mem a hb)
          exact ⟨hab, hoddb, Nat.Coprime.mul_right hcopb hcop.symm⟩
        · exact h2
      have hfa : (!(a % 2 == 1 && Nat.gcd a P == 1) ||
          search (left + 1) (P * a) (M * a) (A * a + P) a) = false := by
        have hodd' : a % 2 = 1 := Nat.odd_iff.mp hodd
        have hg : Nat.gcd a P = 1 := hcopP
        simp [hodd', hg, hrec]
      have hlo1 : max (last + 1) (P / (M - A) + 1) ≤ a := by
        have : P / (M - A) < a := (Nat.div_lt_iff_lt_mul hc).mpr hlowc
        omega
      have hhi : a ≤ ((left + 2) * P - 1) / (M - A) := by
        exact (Nat.le_div_iff_mul_le hc).mpr (by omega)
      show search (left + 2) P M A last = false
      rw [search, ite_eq_left_iff.mpr (fun h => absurd hAM h)]
      exact allFrom_eq_false hlo1 (by omega) hfa

/-! ### From a set of primes to the search -/

lemma cof_eq_sum {l : List ℕ} (hl : l.Nodup) :
    cof l = ∑ x ∈ l.toFinset, ∏ y ∈ l.toFinset.erase x, y ∧ l.prod = ∏ x ∈ l.toFinset, x := by
  induction l with
  | nil => simp [cof]
  | cons a l ih =>
    obtain ⟨hal, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨ih1, ih2⟩ := ih hl'
    have hat : a ∉ l.toFinset := by simpa using hal
    refine ⟨?_, ?_⟩
    · rw [List.toFinset_cons, sum_insert hat, erase_insert hat, cof, ih1, ih2, mul_sum]
      congr 1
      refine sum_congr rfl fun x hx => ?_
      have hax : a ≠ x := fun h => hat (h ▸ hx)
      rw [erase_insert_of_ne hax, prod_insert (fun h => hat (mem_of_mem_erase h))]
    · rw [List.toFinset_cons, prod_insert hat, List.prod_cons, ih2]

theorem search_excludes (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) (hodd : ∀ p ∈ s, Odd p)
    (m : ℕ) (hm : 0 < m) (hs : s.Nonempty)
    (h : ∑ p ∈ s, ∏ q ∈ s.erase p, q = m * ∏ p ∈ s, p + 1) :
    search #s 1 m 0 1 = false := by
  set l := s.sort with hl
  have hnd : l.Nodup := sort_nodup _ _
  have hts : l.toFinset = s := sort_toFinset _ _
  obtain ⟨h1, h2⟩ := cof_eq_sum hnd
  rw [hts] at h1 h2
  have hlen : l.length = #s := length_sort _
  obtain ⟨k, hk⟩ : ∃ k, #s = k + 1 := ⟨#s - 1, by have := hs.card_pos; omega⟩
  rw [hk]
  refine search_sound k 1 m 0 1 l one_pos le_rfl hm (by rw [hlen, hk]) ?_ ?_ ?_
  · have hsorted : l.Pairwise (· < ·) := (sortedLT_sort s).pairwise
    refine List.Pairwise.imp_of_mem ?_ hsorted
    intro a b ha hb hab
    have ha' : a ∈ s := by rw [← hts]; exact List.mem_toFinset.mpr ha
    have hb' : b ∈ s := by rw [← hts]; exact List.mem_toFinset.mpr hb
    exact ⟨hab, (Nat.coprime_primes (hp a ha') (hp b hb')).mpr hab.ne⟩
  · intro a ha
    have ha' : a ∈ s := by rw [← hts]; exact List.mem_toFinset.mpr ha
    exact ⟨(hp a ha').one_lt, hodd a ha', Nat.coprime_one_right a⟩
  · rw [h1, h2, h]; ring

/-! ### The main theorem -/

/-! The seven surviving cases, each checked by evaluating the search in the kernel. -/
theorem search_2_1 : search 2 1 1 0 1 = true := by decide +kernel
theorem search_6_1 : search 6 1 1 0 1 = true := by decide +kernel
theorem search_10_1 : search 10 1 1 0 1 = true := by decide +kernel
theorem search_7_2 : search 7 1 2 0 1 = true := by decide +kernel
theorem search_11_2 : search 11 1 2 0 1 = true := by decide +kernel
theorem search_12_3 : search 12 1 3 0 1 = true := by decide +kernel
theorem search_13_4 : search 13 1 4 0 1 = true := by decide +kernel

theorem card_ge_fourteen (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) (hodd : ∀ p ∈ s, Odd p)
    (hcard : 2 ≤ #s) (hG : ∀ p ∈ s, p ∣ (∏ q ∈ s.erase p, q) - 1) : 14 ≤ #s := by
  have hs : s.Nonempty := card_pos.mp (by omega)
  obtain ⟨m, hm, hmod⟩ := odd_giuga_card_mod_four s hs hp hodd hG
  have hcofpos : ∀ p ∈ s, 1 ≤ ∏ q ∈ s.erase p, q := fun p _ =>
    Nat.one_le_iff_ne_zero.mpr
      (prod_ne_zero_iff.mpr fun q hq => (hp q (mem_of_mem_erase hq)).ne_zero)
  -- m ≥ 1
  have hm1 : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    have : #s • 1 ≤ ∑ p ∈ s, ∏ q ∈ s.erase p, q := card_nsmul_le_sum _ _ _ hcofpos
    rw [hm] at this
    simp at this
    omega
  -- 3 m < #s
  have h3 : ∀ p ∈ s, 3 ≤ p := fun p hps => by
    have h2 := (hp p hps).two_le
    have ho := Nat.odd_iff.mp (hodd p hps)
    omega
  have hbound : 3 * ∑ p ∈ s, ∏ q ∈ s.erase p, q ≤ #s * ∏ p ∈ s, p := by
    rw [mul_sum, ← smul_eq_mul (a := #s), ← sum_const]
    refine sum_le_sum fun p hps => ?_
    rw [← mul_prod_erase s (fun q => q) hps]
    exact Nat.mul_le_mul_right _ (h3 p hps)
  have hN : 0 < ∏ p ∈ s, p := prod_pos fun p hps => (hp p hps).pos
  have h3m : 3 * m < #s := by
    rw [hm] at hbound
    by_contra hc
    push Not at hc
    have : #s * ∏ p ∈ s, p ≤ 3 * m * ∏ p ∈ s, p := Nat.mul_le_mul_right _ hc
    nlinarith
  by_contra hlt
  push Not at hlt
  have hfalse := search_excludes s hp hodd m (by omega) hs hm
  have hcases : (#s = 2 ∧ m = 1) ∨ (#s = 6 ∧ m = 1) ∨ (#s = 10 ∧ m = 1) ∨ (#s = 7 ∧ m = 2) ∨
      (#s = 11 ∧ m = 2) ∨ (#s = 12 ∧ m = 3) ∨ (#s = 13 ∧ m = 4) := by omega
  rcases hcases with ⟨hk, hm'⟩ | ⟨hk, hm'⟩ | ⟨hk, hm'⟩ | ⟨hk, hm'⟩ | ⟨hk, hm'⟩ | ⟨hk, hm'⟩ |
      ⟨hk, hm'⟩ <;> rw [hk, hm'] at hfalse
  · rw [search_2_1] at hfalse; exact Bool.noConfusion hfalse
  · rw [search_6_1] at hfalse; exact Bool.noConfusion hfalse
  · rw [search_10_1] at hfalse; exact Bool.noConfusion hfalse
  · rw [search_7_2] at hfalse; exact Bool.noConfusion hfalse
  · rw [search_11_2] at hfalse; exact Bool.noConfusion hfalse
  · rw [search_12_3] at hfalse; exact Bool.noConfusion hfalse
  · rw [search_13_4] at hfalse; exact Bool.noConfusion hfalse

/-- **Every odd Giuga number has at least 14 distinct prime factors.**
A Giuga number is a squarefree composite `n` with `p ∣ n / p - 1` for every prime `p ∣ n`. -/
theorem odd_giuga_omega_ge_fourteen (n : ℕ) (hodd : Odd n) (hsq : Squarefree n) (h1 : 1 < n)
    (hnp : ¬ n.Prime) (hG : ∀ p ∈ n.primeFactors, p ∣ n / p - 1) :
    14 ≤ n.primeFactors.card := by
  set s := n.primeFactors with hs
  have hprod : ∏ p ∈ s, p = n := Nat.prod_primeFactors_of_squarefree hsq
  have hp : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hcof : ∀ p ∈ s, ∏ q ∈ s.erase p, q = n / p := by
    intro p hps
    have hmul : p * ∏ q ∈ s.erase p, q = n := by
      rw [mul_prod_erase s (fun q => q) hps, hprod]
    rw [← hmul, Nat.mul_div_cancel_left _ (hp p hps).pos]
  have hodd' : ∀ p ∈ s, Odd p := fun p hps =>
    Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hps)
  have hcard : 2 ≤ #s := by
    by_contra hlt
    push Not at hlt
    interval_cases hc : #s
    · have : s = ∅ := card_eq_zero.mp hc
      rw [this, prod_empty] at hprod
      omega
    · obtain ⟨a, ha⟩ := card_eq_one.mp hc
      rw [ha, prod_singleton] at hprod
      exact hnp (hprod ▸ hp a (by rw [ha]; exact mem_singleton_self a))
  refine card_ge_fourteen s hp hodd' hcard fun p hps => ?_
  rw [hcof p hps]
  exact hG p hps

end MathFormal.AgohGiuga
