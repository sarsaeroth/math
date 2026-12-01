/-
# Audit of Lai–Sprang, "On the P(t)-adic Littlewood conjecture in odd characteristics"
(arXiv:2606.00633v1), Proposition 2.3 and Theorem 1.2 for P(t) = t.

We work with coefficient sequences instead of Laurent series.  For a Laurent series
Γ = ∑_{n ≥ 1} a(n) t^{-n} (here a(0) is unused and set to 0), a polynomial
Q = ∑ Q_j t^j and m ≥ 0, the coefficient of t^{-k} (k ≥ 1) in Q · t^m · Γ is

    T a Q (m + k) = ∑_j Q_j · a(m + k + j).

Hence `|⟨Q t^m Γ⟩| < 2^{-M}·…` style conditions become vanishing of `T a Q (m+k)` for
`1 ≤ k ≤ M`.  In particular (with |Γ| = 2^{deg Γ}):
* `|⟨Q t^m Γ⟩| < 1/|Q|`  ⟺  `T a Q (m+k) = 0` for `1 ≤ k ≤ natDegree Q`;
* `|Q| · |⟨Q t^m Γ⟩| < 2^{-B}`  ⟺  `T a Q (m+k) = 0` for `1 ≤ k ≤ natDegree Q + B`.

The series of the paper is Λ(t) = ∑_k ∑_{ζ ∈ μ*} t^{2^k}/(t^{2^{k+1}} - ζ), whose coefficients
satisfy a(2n) = a(n), a(2n+1) = ∑_{ζ ∈ μ*} ζ^n (expand t/(t² - ζ) = ∑_j ζ^j t^{-2j-1}).
-/
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.LaurentSeries

open Polynomial Finset

namespace LaiSprang

variable {F : Type*} [Field F]

/-- `T a Q s = ∑_j Q_j a(s+j)`. -/
noncomputable def T (a : ℕ → F) (Q : F[X]) (s : ℕ) : F := Q.sum fun j c => c * a (s + j)

section T

variable (a : ℕ → F)

@[simp] lemma T_zero (s : ℕ) : T a 0 s = 0 := by simp [T]

lemma T_add (P Q : F[X]) (s : ℕ) : T a (P + Q) s = T a P s + T a Q s := by
  unfold T
  exact sum_add_index P Q _ (fun _ => by simp) (fun _ _ _ => by ring)

lemma T_monomial (j : ℕ) (c : F) (s : ℕ) : T a (monomial j c) s = c * a (s + j) := by
  unfold T
  exact sum_monomial_index _ _ (by simp)

lemma T_C_mul (c : F) (Q : F[X]) (s : ℕ) : T a (C c * Q) s = c * T a Q s := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [mul_add, T_add, T_add, hP, hQ, mul_add]
  | monomial j b => rw [C_mul_monomial, T_monomial, T_monomial, mul_assoc]

lemma T_X_mul (Q : F[X]) (s : ℕ) : T a (X * Q) s = T a Q (s + 1) := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [mul_add, T_add, T_add, hP, hQ]
  | monomial j b =>
    rw [X_mul_monomial, T_monomial, T_monomial]
    congr 2; omega

lemma T_X_pow_mul (l : ℕ) (Q : F[X]) (s : ℕ) : T a (X ^ l * Q) s = T a Q (s + l) := by
  induction l generalizing s with
  | zero => simp
  | succ l ih => rw [pow_succ, mul_comm (X ^ l) X, mul_assoc, T_X_mul, ih]; congr 1; omega

lemma T_mul (R Q : F[X]) (s : ℕ) :
    T a (R * Q) s = R.sum fun l c => c * T a Q (s + l) := by
  induction R using Polynomial.induction_on' with
  | add P R hP hR =>
    rw [add_mul, T_add, hP, hR]
    exact (sum_add_index P R _ (fun _ => by simp) (fun _ _ _ => by ring)).symm
  | monomial l c =>
    rw [sum_monomial_index _ _ (by simp), ← C_mul_X_pow_eq_monomial, mul_assoc, T_C_mul,
      T_X_pow_mul]

end T

/-! ### The coefficient sequence of Λ -/

/-- Coefficients of Λ: `lam S 0 = 0`, `lam S (2u) = lam S u`, `lam S (2u+1) = ∑_{ζ ∈ S} ζ^u`. -/
noncomputable def lam (S : Finset F) : ℕ → F
  | 0 => 0
  | (n + 1) => if (n + 1) % 2 = 0 then lam S ((n + 1) / 2) else ∑ ζ ∈ S, ζ ^ (n / 2)
decreasing_by omega

lemma lam_even (S : Finset F) (u : ℕ) : lam S (2 * u) = lam S u := by
  cases u with
  | zero => simp [lam]
  | succ u =>
    rw [show 2 * (u + 1) = (2 * u + 1) + 1 by ring, lam, ite_cond_eq_true _ _ (by simp <;> omega)]
    congr 1; omega

lemma lam_odd (S : Finset F) (u : ℕ) : lam S (2 * u + 1) = ∑ ζ ∈ S, ζ ^ u := by
  rw [lam, ite_cond_eq_false _ _ (by simp <;> omega)]
  congr 1; ext ζ; congr 1; omega

/-! ### Even/odd decomposition `Q = Q₀(X²) + X·Q₁(X²)` -/

section Parity

/-- even part `Q₀` -/
noncomputable def ev (Q : F[X]) : F[X] := contract 2 Q
/-- odd part `Q₁` -/
noncomputable def od (Q : F[X]) : F[X] := contract 2 Q.divX

lemma coeff_ev (Q : F[X]) (i : ℕ) : (ev Q).coeff i = Q.coeff (2 * i) := by
  rw [ev, coeff_contract two_ne_zero, mul_comm]

lemma coeff_od (Q : F[X]) (i : ℕ) : (od Q).coeff i = Q.coeff (2 * i + 1) := by
  rw [od, coeff_contract two_ne_zero, coeff_divX, mul_comm]

lemma coeff_expand_two_even (A : F[X]) (i : ℕ) : (expand F 2 A).coeff (2 * i) = A.coeff i := by
  rw [coeff_expand two_pos, if_pos (dvd_mul_right 2 i), Nat.mul_div_cancel_left i two_pos]

lemma coeff_expand_two_odd (A : F[X]) (i : ℕ) : (expand F 2 A).coeff (2 * i + 1) = 0 := by
  rw [coeff_expand two_pos, if_neg (by omega)]

lemma coeff_X_mul_expand_even (B : F[X]) (i : ℕ) : (X * expand F 2 B).coeff (2 * i) = 0 := by
  cases i with
  | zero => simp
  | succ i => rw [show 2 * (i + 1) = (2 * i + 1) + 1 by ring, coeff_X_mul, coeff_expand_two_odd]

lemma decomp (Q : F[X]) : Q = expand F 2 (ev Q) + X * expand F 2 (od Q) := by
  ext n
  rw [coeff_add]
  rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩
  · rw [coeff_expand_two_even, coeff_ev, coeff_X_mul_expand_even, add_zero]
  · rw [coeff_X_mul, coeff_expand_two_even, coeff_od, coeff_expand_two_odd, zero_add]

lemma ev_decomp (A B : F[X]) : ev (expand F 2 A + X * expand F 2 B) = A := by
  ext i; rw [coeff_ev, coeff_add, coeff_expand_two_even, coeff_X_mul_expand_even, add_zero]

lemma od_decomp (A B : F[X]) : od (expand F 2 A + X * expand F 2 B) = B := by
  ext i
  rw [coeff_od, coeff_add, coeff_X_mul, coeff_expand_two_odd, coeff_expand_two_even, zero_add]

/-- If `P(X²) ∣ Q` then `P ∣ Q₀` and `P ∣ Q₁`. -/
lemma dvd_parts {P Q : F[X]} (h : expand F 2 P ∣ Q) : P ∣ ev Q ∧ P ∣ od Q := by
  obtain ⟨R, rfl⟩ := h
  have e : expand F 2 P * R = expand F 2 (P * ev R) + X * expand F 2 (P * od R) := by
    conv_lhs => rw [decomp R]
    simp only [map_mul]; ring
  rw [e, ev_decomp, od_decomp]
  exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩

end Parity

/-! ### The functional `T` on the pieces -/

section Split

variable (S : Finset F)

lemma T_expand_even (A : F[X]) (u : ℕ) : T (lam S) (expand F 2 A) (2 * u) = T (lam S) A u := by
  induction A using Polynomial.induction_on' with
  | add P R hP hR => rw [map_add, T_add, T_add, hP, hR]
  | monomial j c =>
    rw [expand_monomial, T_monomial, T_monomial, show 2 * u + j * 2 = 2 * (u + j) by ring, lam_even]

lemma T_expand_odd (A : F[X]) (u : ℕ) :
    T (lam S) (expand F 2 A) (2 * u + 1) = ∑ ζ ∈ S, ζ ^ u * A.eval ζ := by
  induction A using Polynomial.induction_on' with
  | add P R hP hR =>
    rw [map_add, T_add, hP, hR, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ζ _ => by rw [eval_add, mul_add]
  | monomial j c =>
    rw [expand_monomial, T_monomial, show 2 * u + 1 + j * 2 = 2 * (u + j) + 1 by ring, lam_odd,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun ζ _ => by rw [eval_monomial, pow_add]; ring

lemma T_split_even (Q : F[X]) (u : ℕ) :
    T (lam S) Q (2 * u) = T (lam S) (ev Q) u + ∑ ζ ∈ S, ζ ^ u * (od Q).eval ζ := by
  conv_lhs => rw [decomp Q]
  rw [T_add, T_X_mul, T_expand_even, T_expand_odd]

lemma T_split_odd (Q : F[X]) (u : ℕ) :
    T (lam S) Q (2 * u + 1) = T (lam S) (od Q) (u + 1) + ∑ ζ ∈ S, ζ ^ u * (ev Q).eval ζ := by
  conv_lhs => rw [decomp Q]
  rw [T_add, T_X_mul, T_expand_odd, show 2 * u + 1 + 1 = 2 * (u + 1) by ring, T_expand_even,
    add_comm]

end Split

/-! ### Multiplying a "tail identity" by a polynomial -/

/-- If `T a Q (s+1+i) + ∑_ζ ζ^i v(ζ) = 0` for `i < M`, then for any `R` and `k + deg R < M`,
`T a (R*Q) (s+1+k) + ∑_ζ ζ^k R(ζ) v(ζ) = 0`. -/
lemma mul_tail (a : ℕ → F) (S : Finset F) (Q R : F[X]) (v : F → F) (s M : ℕ)
    (h : ∀ i, i < M → T a Q (s + 1 + i) + ∑ ζ ∈ S, ζ ^ i * v ζ = 0)
    (k : ℕ) (hk : R ≠ 0 → k + R.natDegree < M) :
    T a (R * Q) (s + 1 + k) + ∑ ζ ∈ S, ζ ^ k * (R.eval ζ * v ζ) = 0 := by
  by_cases hR : R = 0
  · subst hR; simp
  specialize hk hR
  have e : T a (R * Q) (s + 1 + k) + ∑ ζ ∈ S, ζ ^ k * (R.eval ζ * v ζ) =
      ∑ l ∈ R.support, R.coeff l * (T a Q (s + 1 + (k + l)) + ∑ ζ ∈ S, ζ ^ (k + l) * v ζ) := by
    rw [T_mul, Polynomial.sum_def]
    simp only [mul_add, Finset.sum_add_distrib, eval_eq_sum, Polynomial.sum_def, Finset.mul_sum,
      Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by rw [add_assoc]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun ζ _ => by rw [pow_add]; ring
  rw [e]
  refine Finset.sum_eq_zero fun l hl => ?_
  have := le_natDegree_of_mem_supp l hl
  rw [h (k + l) (by omega), mul_zero]

/-! ### Vanishing from power sums (Vandermonde) -/

lemma vanish_of_power_sums (S : Finset F) (w : F → F) (h : ℕ) (hcard : S.card ≤ h)
    (hw : ∀ k, k < h → ∑ ζ ∈ S, ζ ^ k * w ζ = 0) : ∀ ζ₀ ∈ S, w ζ₀ = 0 := by
  classical
  intro ζ₀ hζ₀
  set L : F[X] := ∏ ζ ∈ S.erase ζ₀, (X - C ζ)
  have hdeg : L.natDegree < h := by
    have h1 : L.natDegree ≤ (S.erase ζ₀).card := by
      refine (natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_sum fun ζ _ => (natDegree_X_sub_C ζ).le).trans ?_
      simp
    have h2 := Finset.card_erase_lt_of_mem hζ₀
    omega
  have key : ∑ ζ ∈ S, L.eval ζ * w ζ = 0 := by
    simp only [eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l hl => ?_
    have := le_natDegree_of_mem_supp l hl
    rw [show (∑ x ∈ S, L.coeff l * x ^ l * w x) = L.coeff l * ∑ ζ ∈ S, ζ ^ l * w ζ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ζ _ => by ring, hw l (by omega), mul_zero]
  rw [Finset.sum_eq_single ζ₀] at key
  · have hne : L.eval ζ₀ ≠ 0 := by
      rw [eval_prod, Finset.prod_ne_zero_iff]
      intro ζ hζ
      rw [eval_sub, eval_X, eval_C, sub_ne_zero]
      exact (Finset.ne_of_mem_erase hζ).symm
    exact (mul_eq_zero.mp key).resolve_left hne
  · intro ζ hζ hne
    rw [eval_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hζ⟩) (by simp), zero_mul]
  · intro h; exact absurd hζ₀ h

/-- If `A` vanishes on `S` then `∏_{ζ∈S} (X - ζ) ∣ A`. -/
lemma prod_dvd_of_vanish (S : Finset F) (A : F[X]) (hA : ∀ ζ ∈ S, A.eval ζ = 0) :
    (∏ ζ ∈ S, (X - C ζ)) ∣ A := by
  classical
  refine Finset.prod_dvd_of_coprime ?_ fun ζ hζ => dvd_iff_isRoot.mpr (hA ζ hζ)
  exact (pairwise_coprime_X_sub_C (s := fun ζ : F => ζ) Function.injective_id).set_pairwise _

/-! ### The abstract setting and the descent (Proposition 2.3) -/

/-- Hypotheses on `S = μ*_{2^r}` (with `h = 2^{r-1}`) used by the proof. -/
structure Setup (F : Type*) [Field F] where
  h : ℕ
  hpos : 0 < h
  S : Finset F
  hroot : ∀ ζ ∈ S, ζ ^ h = -1
  hprod : (X ^ h + C 1 : F[X]) = ∏ ζ ∈ S, (X - C ζ)
  hnsq : ∀ ζ ∈ S, ∀ x : F, x ^ 2 ≠ ζ
  htwo : (2 : F) ≠ 0

namespace Setup

variable (U : Setup F)

lemma card_le : U.S.card ≤ U.h := by
  have h1 : (X ^ U.h + C 1 : F[X]).natDegree = U.h := natDegree_X_pow_add_C
  have h2 : (∏ ζ ∈ U.S, (X - C ζ)).natDegree = U.S.card := by
    rw [natDegree_prod_of_monic _ _ fun ζ _ => monic_X_sub_C ζ]
    simp
  rw [U.hprod] at h1
  omega

lemma ne_zero_of_mem {ζ : F} (hζ : ζ ∈ U.S) : ζ ≠ 0 := by
  intro h0
  have := U.hroot ζ hζ
  rw [h0, zero_pow U.hpos.ne'] at this
  exact one_ne_zero (neg_eq_zero.mp this.symm)

/-- `x² = ζ y²` with `ζ` a non-square forces `x = y = 0`. -/
lemma nsq_zero {ζ : F} (hζ : ζ ∈ U.S) {x y : F} (hxy : x ^ 2 = ζ * y ^ 2) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy; simp at hxy; exact ⟨hxy, rfl⟩
  · exfalso
    apply U.hnsq ζ hζ (x / y)
    rw [div_pow, hxy]; field_simp

/-- `P = X^h - 1` evaluated at `ζ ∈ S` is `-2`. -/
lemma eval_P {ζ : F} (hζ : ζ ∈ U.S) : (X ^ U.h - C 1 : F[X]).eval ζ = -2 := by
  rw [eval_sub, eval_pow, eval_X, eval_C, U.hroot ζ hζ]; ring

lemma P_mul_Q : (X ^ U.h - C 1 : F[X]) * (X ^ U.h + C 1) = X ^ (2 * U.h) - C 1 := by
  rw [mul_comm 2, pow_mul]; simp only [map_one]; ring

lemma expand_P : expand F 2 (X ^ U.h - C 1 : F[X]) = X ^ (2 * U.h) - C 1 := by
  rw [map_sub, map_pow, expand_X, expand_C, ← pow_mul]

lemma natDegree_P : (X ^ U.h - C 1 : F[X]).natDegree = U.h := by rw [natDegree_X_pow_sub_C]

/-- The core elimination step (the paper's (3.6)–(3.10)). -/
lemma core (A B At Bt : F[X]) (hA : A = (X ^ U.h - C 1) * At) (hB : B = (X ^ U.h - C 1) * Bt)
    (n δ qE qO : ℕ) (hδ : δ ≤ 1)
    (hE : ∀ i, i < qE → T (lam U.S) A (n + δ + 1 + i) + ∑ ζ ∈ U.S, ζ ^ i * (ζ ^ (n + 1) * B.eval ζ) = 0)
    (hO : ∀ i, i < qO → T (lam U.S) B (n + 1 + i) + ∑ ζ ∈ U.S, ζ ^ i * (ζ ^ (n + δ) * A.eval ζ) = 0)
    (hqE : Bt ≠ 0 → U.h + Bt.natDegree ≤ qE) (hqO : At ≠ 0 → U.h + δ + At.natDegree ≤ qO) :
    ∀ ζ ∈ U.S, ζ ^ (n + 1) * Bt.eval ζ ^ 2 = ζ ^ (n + 2 * δ) * At.eval ζ ^ 2 := by
  -- multiply (E) by Bt and (O) by X^δ * At
  have E' := fun k (hk : k < U.h) =>
    mul_tail (lam U.S) U.S A Bt (fun ζ => ζ ^ (n + 1) * B.eval ζ) (n + δ) qE hE k
      (fun h0 => by have := hqE h0; omega)
  have O' := fun k (hk : k < U.h) =>
    mul_tail (lam U.S) U.S B (X ^ δ * At) (fun ζ => ζ ^ (n + δ) * A.eval ζ) n qO hO k (fun h0 => by
      have hAt : At ≠ 0 := fun h => h0 (by rw [h, mul_zero])
      have := hqO hAt
      have := natDegree_mul_le (p := (X ^ δ : F[X])) (q := At)
      have := natDegree_X_pow_le (R := F) δ
      omega)
  have G : Bt * A = At * B := by rw [hA, hB]; ring
  have hw : ∀ k, k < U.h → ∑ ζ ∈ U.S, ζ ^ k *
      (Bt.eval ζ * (ζ ^ (n + 1) * B.eval ζ) - (X ^ δ * At).eval ζ * (ζ ^ (n + δ) * A.eval ζ)) = 0 := by
    intro k hk
    have e1 := E' k hk
    have e2 := O' k hk
    rw [mul_assoc, T_X_pow_mul, show n + 1 + k + δ = n + δ + 1 + k by ring, ← G] at e2
    simp only [mul_sub, Finset.sum_sub_distrib]
    linear_combination e1 - e2
  intro ζ hζ
  have := vanish_of_power_sums U.S _ U.h U.card_le hw ζ hζ
  simp only [hA, hB, eval_mul, eval_pow, eval_X, U.eval_P hζ] at this
  have h2 := U.htwo
  have : (-2 : F) * (ζ ^ (n + 1) * Bt.eval ζ ^ 2 - ζ ^ (n + 2 * δ) * At.eval ζ ^ 2) = 0 := by
    linear_combination this
  have h2' : (-2 : F) ≠ 0 := neg_ne_zero.mpr h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2')

lemma P_ne_zero : (X ^ U.h - C 1 : F[X]) ≠ 0 := X_pow_sub_C_ne_zero U.hpos 1

/-- degree bookkeeping: `A = P * At`, `At ≠ 0` ⇒ `h + deg At = deg A`. -/
lemma natDeg_tilde {A At : F[X]} (hA : A = (X ^ U.h - C 1) * At) (hAt : At ≠ 0) :
    U.h + At.natDegree = A.natDegree := by
  rw [hA, natDegree_mul U.P_ne_zero hAt, U.natDegree_P]

lemma eval_zero_of_tilde {A At : F[X]} (hA : A = (X ^ U.h - C 1) * At) {ζ : F}
    (h0 : At.eval ζ = 0) : A.eval ζ = 0 := by
  rw [hA, eval_mul, h0, mul_zero]

/-- **Proposition 2.3** (sequence form): there is no nonzero `Q` with `(X^{2h} - 1) ∣ Q` and
`T (lam S) Q (m+k) = 0` for `1 ≤ k ≤ deg Q`, i.e. `|⟨Q t^m Λ⟩| < 1/|Q|`. -/
theorem prop23 : ∀ (N : ℕ) (Q : F[X]), Q.natDegree = N → Q ≠ 0 →
    (X ^ (2 * U.h) - C 1) ∣ Q → ∀ m : ℕ, ¬ ∀ k, 1 ≤ k → k ≤ N → T (lam U.S) Q (m + k) = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro Q hN hQ hdiv m hgood
  have hh := U.hpos
  have hexp : expand F 2 (X ^ U.h - C 1 : F[X]) ∣ Q := by rw [U.expand_P]; exact hdiv
  obtain ⟨⟨Q0t, hQ0⟩, ⟨Q1t, hQ1⟩⟩ := dvd_parts hexp
  have hN2h : 2 * U.h ≤ N := by
    have := natDegree_le_of_dvd hdiv hQ
    rw [natDegree_X_pow_sub_C] at this; omega
  obtain ⟨q, ε, hε, hNq⟩ : ∃ q ε, ε ≤ 1 ∧ N = 2 * q + ε := ⟨N / 2, N % 2, by omega, by omega⟩
  obtain ⟨n, δ, hδ, hmn⟩ : ∃ n δ, δ ≤ 1 ∧ m = 2 * n + δ := ⟨m / 2, m % 2, by omega, by omega⟩
  have hq : U.h ≤ q := by omega
  have deg0 : (ev Q).natDegree ≤ q := by
    rw [natDegree_le_iff_coeff_eq_zero]; intro i hi
    rw [coeff_ev]; apply coeff_eq_zero_of_natDegree_lt; omega
  have deg1 : (od Q).natDegree + 1 ≤ q + ε := by
    have : (od Q).natDegree ≤ q + ε - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]; intro i hi
      rw [coeff_od]; apply coeff_eq_zero_of_natDegree_lt; omega
    omega
  have lead : Q.coeff N ≠ 0 := by rw [← hN]; exact leadingCoeff_ne_zero.mpr hQ
  have E0 : ∀ i, i < q → T (lam U.S) Q (m + 2 * (i + 1)) = 0 :=
    fun i hi => hgood _ (by omega) (by omega)
  have O0 : ∀ i, i < q + ε → T (lam U.S) Q (m + (2 * i + 1)) = 0 :=
    fun i hi => hgood _ (by omega) (by omega)
  -- the final step, common to all cases: a smaller counterexample `Qe`
  have finish : ∀ (Qe Qet : F[X]), Qe = (X ^ U.h - C 1) * Qet → (∀ ζ ∈ U.S, Qet.eval ζ = 0) →
      Qe.natDegree ≤ q → Qe.coeff q ≠ 0 → ∀ m', (∀ k, 1 ≤ k → k ≤ q → T (lam U.S) Qe (m' + k) = 0) →
      False := by
    intro Qe Qet hQe hvan hdeg hco m' hg
    have hdq : Qe.natDegree = q := natDegree_eq_of_le_of_coeff_ne_zero hdeg hco
    have hne : Qe ≠ 0 := fun h => hco (by rw [h, coeff_zero])
    have hdv : (X ^ (2 * U.h) - C 1 : F[X]) ∣ Qe := by
      rw [← U.P_mul_Q, hQe]
      exact mul_dvd_mul_left _ (U.hprod ▸ prod_dvd_of_vanish U.S Qet hvan)
    exact IH q (by omega) Qe hdq hne hdv m' hg
  rcases (show δ = 0 ∨ δ = 1 by omega) with hd | hd
  · -- δ = 0 : A = Q₀, B = Q₁
    subst hd
    have hE : ∀ i, i < q → T (lam U.S) (ev Q) (n + 0 + 1 + i) +
        ∑ ζ ∈ U.S, ζ ^ i * (ζ ^ (n + 1) * (od Q).eval ζ) = 0 := by
      intro i hi
      have := E0 i hi
      rw [show m + 2 * (i + 1) = 2 * (n + 1 + i) by omega, T_split_even] at this
      rw [show n + 0 + 1 + i = n + 1 + i by ring, ← this]
      congr 1; exact Finset.sum_congr rfl fun ζ _ => by ring
    have hO : ∀ i, i < q + ε → T (lam U.S) (od Q) (n + 1 + i) +
        ∑ ζ ∈ U.S, ζ ^ i * (ζ ^ (n + 0) * (ev Q).eval ζ) = 0 := by
      intro i hi
      have := O0 i hi
      rw [show m + (2 * i + 1) = 2 * (n + i) + 1 by omega, T_split_odd] at this
      rw [show n + 1 + i = n + i + 1 by ring, ← this]
      congr 1; exact Finset.sum_congr rfl fun ζ _ => by ring
    have rel := U.core (ev Q) (od Q) Q0t Q1t hQ0 hQ1 n 0 q (q + ε) zero_le_one hE hO
      (fun h0 => by have := U.natDeg_tilde hQ1 h0; omega)
      (fun h0 => by have := U.natDeg_tilde hQ0 h0; omega)
    have van : ∀ ζ ∈ U.S, Q0t.eval ζ = 0 ∧ Q1t.eval ζ = 0 := by
      intro ζ hζ
      have r := rel ζ hζ
      have hz := pow_ne_zero n (U.ne_zero_of_mem hζ)
      have : Q0t.eval ζ ^ 2 = ζ * Q1t.eval ζ ^ 2 := by
        apply mul_left_cancel₀ hz; linear_combination -r
      exact U.nsq_zero hζ this
    have gE : ∀ k, 1 ≤ k → k ≤ q → T (lam U.S) (ev Q) (n + k) = 0 := by
      intro k hk1 hk2
      have := hE (k - 1) (by omega)
      rw [Finset.sum_eq_zero fun ζ hζ => by
        rw [U.eval_zero_of_tilde hQ1 (van ζ hζ).2, mul_zero, mul_zero], add_zero,
        show n + 0 + 1 + (k - 1) = n + k by omega] at this
      exact this
    have gO : ∀ k, 1 ≤ k → k ≤ q → T (lam U.S) (od Q) (n + k) = 0 := by
      intro k hk1 hk2
      have := hO (k - 1) (by omega)
      rw [Finset.sum_eq_zero fun ζ hζ => by
        rw [U.eval_zero_of_tilde hQ0 (van ζ hζ).1, mul_zero, mul_zero], add_zero,
        show n + 1 + (k - 1) = n + k by omega] at this
      exact this
    rcases (show ε = 0 ∨ ε = 1 by omega) with he | he
    · exact finish (ev Q) Q0t hQ0 (fun ζ hζ => (van ζ hζ).1) deg0
        (by rw [coeff_ev]; rw [show 2 * q = N by omega]; exact lead) n gE
    · exact finish (od Q) Q1t hQ1 (fun ζ hζ => (van ζ hζ).2) (by omega)
        (by rw [coeff_od]; rw [show 2 * q + 1 = N by omega]; exact lead) n gO
  · -- δ = 1 : A = Q₁, B = Q₀
    subst hd
    have hE : ∀ i, i < q → T (lam U.S) (od Q) (n + 1 + 1 + i) +
        ∑ ζ ∈ U.S, ζ ^ i * (ζ ^ (n + 1) * (ev Q).eval ζ) = 0 := by
      intro i hi
      have := E0 i hi
      rw [show m + 2 * (i + 1) = 2 * (n + 1 + i) + 1 by omega, T_split_odd] at this
      rw [show n + 1 + 1 + i = n + 1 + i + 1 by ring, ← this]
      congr 1; exact Finset.sum_congr rfl fun ζ _ => by ring
    have hO : ∀ i, i < q + ε → T (lam U.S) (ev Q) (n + 1 + i) +
        ∑ ζ ∈ U.S, ζ ^ i * (ζ ^ (n + 1) * (od Q).eval ζ) = 0 := by
      intro i hi
      have := O0 i hi
      rw [show m + (2 * i + 1) = 2 * (n + 1 + i) by omega, T_split_even] at this
      rw [← this]
      congr 1; exact Finset.sum_congr rfl fun ζ _ => by ring
    have rel := U.core (od Q) (ev Q) Q1t Q0t hQ1 hQ0 n 1 q (q + ε) le_rfl hE hO
      (fun h0 => by have := U.natDeg_tilde hQ0 h0; omega)
      (fun h0 => by have := U.natDeg_tilde hQ1 h0; omega)
    have van : ∀ ζ ∈ U.S, Q0t.eval ζ = 0 ∧ Q1t.eval ζ = 0 := by
      intro ζ hζ
      have r := rel ζ hζ
      have hz := pow_ne_zero (n + 1) (U.ne_zero_of_mem hζ)
      have : Q0t.eval ζ ^ 2 = ζ * Q1t.eval ζ ^ 2 := by
        apply mul_left_cancel₀ hz; linear_combination r
      exact U.nsq_zero hζ this
    have gE : ∀ k, 1 ≤ k → k ≤ q → T (lam U.S) (od Q) (n + 1 + k) = 0 := by
      intro k hk1 hk2
      have := hE (k - 1) (by omega)
      rw [Finset.sum_eq_zero fun ζ hζ => by
        rw [U.eval_zero_of_tilde hQ0 (van ζ hζ).1, mul_zero, mul_zero], add_zero,
        show n + 1 + 1 + (k - 1) = n + 1 + k by omega] at this
      exact this
    have gO : ∀ k, 1 ≤ k → k ≤ q → T (lam U.S) (ev Q) (n + k) = 0 := by
      intro k hk1 hk2
      have := hO (k - 1) (by omega)
      rw [Finset.sum_eq_zero fun ζ hζ => by
        rw [U.eval_zero_of_tilde hQ1 (van ζ hζ).2, mul_zero, mul_zero], add_zero,
        show n + 1 + (k - 1) = n + k by omega] at this
      exact this
    rcases (show ε = 0 ∨ ε = 1 by omega) with he | he
    · exact finish (ev Q) Q0t hQ0 (fun ζ hζ => (van ζ hζ).1) deg0
        (by rw [coeff_ev]; rw [show 2 * q = N by omega]; exact lead) n gO
    · exact finish (od Q) Q1t hQ1 (fun ζ hζ => (van ζ hζ).2) (by omega)
        (by rw [coeff_od]; rw [show 2 * q + 1 = N by omega]; exact lead) (n + 1) gE

/-- **Theorem 1.2 for `P(t) = t`** (sequence form): for every nonzero `Q` and `m ≥ 0`,
`|Q| · |⟨Q t^m Λ⟩| ≥ 2^{-4h}`, i.e. some `T (lam S) Q (m+k)` with `1 ≤ k ≤ deg Q + 4h` is nonzero.
(With `h = 2^{r-1}`, `4h = 2^{r+1}`.) -/
theorem thm12 (Q : F[X]) (hQ : Q ≠ 0) (m : ℕ) :
    ¬ ∀ k, 1 ≤ k → k ≤ Q.natDegree + 4 * U.h → T (lam U.S) Q (m + k) = 0 := by
  intro hgood
  have hP2 : (X ^ (2 * U.h) - C 1 : F[X]) ≠ 0 := X_pow_sub_C_ne_zero (by have := U.hpos; omega) 1
  have hdeg : ((X ^ (2 * U.h) - C 1) * Q).natDegree = Q.natDegree + 2 * U.h := by
    rw [natDegree_mul hP2 hQ, natDegree_X_pow_sub_C]; ring
  apply U.prop23 _ _ hdeg (mul_ne_zero hP2 hQ) (dvd_mul_right _ _) m
  intro k hk1 hk2
  rw [T_mul, Polynomial.sum_def]
  refine Finset.sum_eq_zero fun l hl => ?_
  have := le_natDegree_of_mem_supp l hl
  rw [natDegree_X_pow_sub_C] at this
  rw [show m + k + l = m + (k + l) by ring, hgood (k + l) (by omega) (by omega), mul_zero]

/-- t-adic form: for `Q = t^v · Q'` (`Q' ≠ 0`), `|Q| · |Q|_t · |⟨Q Λ⟩| ≥ |Q'|·|⟨Q Λ⟩| ≥ 2^{-4h}`. -/
theorem thm12_tadic (Q' : F[X]) (hQ' : Q' ≠ 0) (v : ℕ) :
    ¬ ∀ k, 1 ≤ k → k ≤ Q'.natDegree + 4 * U.h → T (lam U.S) (X ^ v * Q') (0 + k) = 0 := by
  intro h
  apply U.thm12 Q' hQ' v
  intro k hk1 hk2
  have := h k hk1 hk2
  rwa [T_X_pow_mul, show 0 + k + v = v + k by ring] at this

end Setup

/-! ### Instantiation: `F = ZMod p`, `S = μ*_{2^r}`, `h = 2^{r-1}` -/

section Instance

variable (p : ℕ) [hp : Fact p.Prime] (r : ℕ)

/-- The set `μ*_{2^r} = {ζ ∈ 𝔽_p : ζ^{2^{r-1}} = -1}`. -/
noncomputable def muStar : Finset (ZMod p) := Finset.univ.filter fun ζ => ζ ^ (2 ^ (r - 1)) = -1

variable {p r}

lemma two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)

lemma neg_one_ne_one_zmod (hp2 : p ≠ 2) : (-1 : ZMod p) ≠ 1 := by
  intro h
  apply two_ne_zero_zmod hp2
  linear_combination -h

/-- `X^h + 1` splits over `𝔽_p` into distinct linear factors indexed by `μ*_{2^r}`. -/
lemma hprod_zmod (hr : 1 ≤ r) (hdvd : 2 ^ r ∣ p - 1) :
    (X ^ (2 ^ (r - 1)) + C 1 : (ZMod p)[X]) = ∏ ζ ∈ muStar p r, (X - C ζ) := by
  set h := 2 ^ (r - 1)
  set g : (ZMod p)[X] := X ^ h + C 1
  have hg : g.Monic := monic_X_pow_add_C 1 (by positivity)
  have hgdeg : g.natDegree = h := natDegree_X_pow_add_C
  have h2h : 2 * h = 2 ^ r := by
    rw [show 2 * h = 2 ^ (r - 1 + 1) by rw [pow_succ]; ring, Nat.sub_add_cancel hr]
  -- g ∣ X^p - X
  set f : (ZMod p)[X] := X ^ p - X
  have hgf : g ∣ f := by
    obtain ⟨b, hb⟩ := hdvd
    have h1 : g ∣ X ^ (2 * h) - C 1 := ⟨X ^ h - C 1, by simp only [g, map_one]; ring⟩
    have h2 : (X ^ (2 * h) - C 1 : (ZMod p)[X]) ∣ X ^ (p - 1) - 1 := by
      rw [h2h, hb, pow_mul, map_one]
      simpa [one_pow] using sub_dvd_pow_sub_pow (X ^ 2 ^ r : (ZMod p)[X]) 1 b
    have h3 : (X ^ (p - 1) - 1 : (ZMod p)[X]) ∣ f := ⟨X, by
      have hXp : (X : (ZMod p)[X]) ^ p = X ^ (p - 1) * X := by
        rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
      simp only [f]
      rw [hXp]
      ring⟩
    exact h1.trans (h2.trans h3)
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hf0 : f ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero hp.out.one_lt
  have hfroots : f.roots = Finset.univ.val := by
    have := FiniteField.roots_X_pow_card_sub_X (ZMod p)
    rwa [hcard] at this
  have hfdeg : f.natDegree = p :=
    (FiniteField.X_pow_card_sub_X_natDegree_eq hp.out.one_lt : (X ^ p - X : (ZMod p)[X]).natDegree = p)
  -- roots of g are nodup and of full cardinality
  obtain ⟨k, hk⟩ := hgf
  have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact hf0 hk
  have hroots_mul : f.roots = g.roots + k.roots := by rw [hk, roots_mul (hk ▸ hf0)]
  have hcardf : f.roots.card = p := by rw [hfroots, Finset.card_val, Finset.card_univ, hcard]
  have hdegmul : f.natDegree = g.natDegree + k.natDegree := by
    rw [hk, natDegree_mul hg.ne_zero hk0]
  have hgroots : g.roots.card = g.natDegree := by
    have a1 := card_roots' g
    have a2 := card_roots' k
    have : g.roots.card + k.roots.card = p := by rw [← Multiset.card_add, ← hroots_mul, hcardf]
    omega
  have hnodup : g.roots.Nodup := by
    have : g.roots ≤ f.roots := by rw [hroots_mul]; exact Multiset.le_add_right _ _
    exact Multiset.nodup_of_le this (by rw [hfroots]; exact Finset.univ.nodup)
  have hprodg : (g.roots.map fun a => X - C a).prod = g :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hg hgroots
  have hset : g.roots.toFinset = muStar p r := by
    ext ζ
    simp only [Multiset.mem_toFinset, mem_roots hg.ne_zero, IsRoot.def, muStar,
      Finset.mem_filter, Finset.mem_univ, true_and, g, eval_add, eval_pow, eval_X, eval_C]
    constructor
    · intro h; linear_combination h
    · intro h; rw [h]; ring
  rw [← hset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnodup.dedup]
  exact hprodg.symm

lemma hnsq_zmod (hr : 1 ≤ r) (hp2 : p ≠ 2) (hndvd : ¬ 2 ^ (r + 1) ∣ p - 1) :
    ∀ ζ ∈ muStar p r, ∀ x : ZMod p, x ^ 2 ≠ ζ := by
  intro ζ hζ x hx
  simp only [muStar, Finset.mem_filter, Finset.mem_univ, true_and] at hζ
  have hx2 : x ^ 2 ^ r = -1 := by
    rw [← hζ, ← hx, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hr]
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (by positivity)] at hx2
    exact two_ne_zero_zmod hp2 (by linear_combination 2 * hx2)
  have hord : orderOf x = 2 ^ (r + 1) := by
    apply orderOf_eq_prime_pow
    · rw [hx2]; exact neg_one_ne_one_zmod hp2
    · rw [pow_succ, pow_mul, hx2]; norm_num
  exact hndvd (hord ▸ ZMod.orderOf_dvd_card_sub_one hx0)

/-- The concrete setup for `𝔽_p`, `p` odd, `r = v₂(p-1)`. -/
noncomputable def setupZMod (hr : 1 ≤ r) (hp2 : p ≠ 2) (hdvd : 2 ^ r ∣ p - 1)
    (hndvd : ¬ 2 ^ (r + 1) ∣ p - 1) : Setup (ZMod p) where
  h := 2 ^ (r - 1)
  hpos := by positivity
  S := muStar p r
  hroot := fun ζ hζ => by simpa [muStar] using hζ
  hprod := hprod_zmod hr hdvd
  hnsq := hnsq_zmod hr hp2 hndvd
  htwo := two_ne_zero_zmod hp2

/-- **Lai–Sprang, Theorem 1.2 for `P(t) = t` over `𝔽_p`** (sequence form).
Let `p` be an odd prime, `r = v₂(p-1)`, and `a = lam (μ*_{2^r})` the coefficients of `Λ`.
Then for every nonzero `Q ∈ 𝔽_p[t]` and `m ≥ 0`, some coefficient of `t^{-k}`,
`1 ≤ k ≤ deg Q + 2^{r+1}`, of `Q · t^m · Λ` is nonzero; equivalently
`|Q| · |⟨Q t^m Λ⟩| ≥ 2^{-2^{r+1}}`, so `inf_Q |Q|·|Q|_t·|⟨QΛ⟩| ≥ 2^{-2^{r+1}} > 0`. -/
theorem lai_sprang_t (hr : 1 ≤ r) (hp2 : p ≠ 2) (hdvd : 2 ^ r ∣ p - 1)
    (hndvd : ¬ 2 ^ (r + 1) ∣ p - 1) (Q : (ZMod p)[X]) (hQ : Q ≠ 0) (m : ℕ) :
    ¬ ∀ k, 1 ≤ k → k ≤ Q.natDegree + 2 ^ (r + 1) → T (lam (muStar p r)) Q (m + k) = 0 := by
  have := (setupZMod hr hp2 hdvd hndvd).thm12 Q hQ m
  have e : 4 * (setupZMod hr hp2 hdvd hndvd).h = 2 ^ (r + 1) := by
    show 4 * 2 ^ (r - 1) = 2 ^ (r + 1)
    rw [show r + 1 = (r - 1) + 2 by omega, pow_add]; ring
  rw [e] at this
  exact this

/-- **Lemma 2.2** (coefficient form): if a nonzero `Q ∈ K[X]` annihilates the windows `s ∈ I` of a
sequence with values in a subfield `F₀`, then so does some nonzero `Q' ∈ F₀[X]` with
`deg Q' ≤ deg Q`.  Proof: apply an `F₀`-linear coordinate functional `K → F₀` to the coefficients. -/
theorem descend {F₀ K₀ : Type*} [Field F₀] [Field K₀] [Algebra F₀ K₀] (a : ℕ → F₀) (Q : K₀[X])
    (hQ : Q ≠ 0) (I : Set ℕ) (h : ∀ s ∈ I, T (fun n => algebraMap F₀ K₀ (a n)) Q s = 0) :
    ∃ Q' : F₀[X], Q' ≠ 0 ∧ Q'.natDegree ≤ Q.natDegree ∧ ∀ s ∈ I, T a Q' s = 0 := by
  classical
  have hi : Q.coeff Q.natDegree ≠ 0 := by
    rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hQ
  let b := Module.Basis.ofVectorSpace F₀ K₀
  obtain ⟨ι, hι⟩ : ∃ ι, b.repr (Q.coeff Q.natDegree) ι ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hi
    have h0 : b.repr (Q.coeff Q.natDegree) = 0 := by ext ι; simpa using hcon ι
    exact b.repr.map_eq_zero_iff.mp h0
  let ℓ : K₀ →ₗ[F₀] F₀ := b.coord ι
  let Q' : F₀[X] := ∑ j ∈ range (Q.natDegree + 1), monomial j (ℓ (Q.coeff j))
  have hcoeff : ∀ j, Q'.coeff j = ℓ (Q.coeff j) := by
    intro j
    simp only [Q', finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro hj
      simp only [mem_range, not_lt] at hj
      have hz : Q.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hz]
  refine ⟨Q', ?_, ?_, ?_⟩
  · intro h0
    apply hι
    have := hcoeff Q.natDegree
    rw [h0, coeff_zero] at this
    rw [← Module.Basis.coord_apply]
    exact this.symm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hcoeff, coeff_eq_zero_of_natDegree_lt hN, map_zero]
  · intro s hs
    have h1 := h s hs
    have eK : T (fun n => algebraMap F₀ K₀ (a n)) Q s =
        ∑ j ∈ range (Q.natDegree + 1), Q.coeff j * algebraMap F₀ K₀ (a (s + j)) := by
      unfold T
      exact Polynomial.sum_over_range Q (fun n => by simp)
    have hQ'deg : Q'.natDegree < Q.natDegree + 1 := by
      have : Q'.natDegree ≤ Q.natDegree := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [hcoeff, coeff_eq_zero_of_natDegree_lt hN, map_zero]
      omega
    have eF : T a Q' s = ∑ j ∈ range (Q.natDegree + 1), Q'.coeff j * a (s + j) := by
      unfold T
      exact Polynomial.sum_over_range' Q' (fun n => by simp) _ hQ'deg
    rw [eF]
    have h2 := congrArg ℓ h1
    rw [eK, map_sum, map_zero] at h2
    rw [← h2]
    apply sum_congr rfl
    intro j _
    rw [hcoeff, mul_comm (Q.coeff j), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- **Theorem 1.2 for `P(t) = t` over any field `K ⊇ 𝔽_p`** (coefficient form). -/
theorem lai_sprang_K {K₀ : Type*} [Field K₀] [Algebra (ZMod p) K₀] (hr : 1 ≤ r) (hp2 : p ≠ 2)
    (hdvd : 2 ^ r ∣ p - 1) (hndvd : ¬ 2 ^ (r + 1) ∣ p - 1) (Q : K₀[X]) (hQ : Q ≠ 0) (m : ℕ) :
    ¬ ∀ k, 1 ≤ k → k ≤ Q.natDegree + 2 ^ (r + 1) →
      T (fun n => algebraMap (ZMod p) K₀ (lam (muStar p r) n)) Q (m + k) = 0 := by
  intro h
  obtain ⟨Q', hQ', hdeg, hT⟩ := descend (lam (muStar p r)) Q hQ
    {s | ∃ k, 1 ≤ k ∧ k ≤ Q.natDegree + 2 ^ (r + 1) ∧ s = m + k}
    (by rintro s ⟨k, hk1, hk2, rfl⟩; exact h k hk1 hk2)
  exact lai_sprang_t hr hp2 hdvd hndvd Q' hQ' m
    (fun k hk1 hk2 => hT _ ⟨k, hk1, by omega, rfl⟩)

end Instance

/-! ## Laurent-series form

We model `K((t⁻¹))` as `LaurentSeries K` in the variable `X = t⁻¹`, so `t^j = single (-j) 1`,
`|Γ| = 2^{-order}`, and the fractional part `⟨Γ⟩` consists of the coefficients at `X^k`, `k ≥ 1`.
-/

section Laurent

variable {K₀ : Type*} [Field K₀]

/-- A polynomial in `t`, viewed in `K((t⁻¹)) = LaurentSeries K` (variable `X = t⁻¹`). -/
noncomputable def tpoly (Q : K₀[X]) : LaurentSeries K₀ :=
  Q.sum fun j c => HahnSeries.single (-(j : ℤ)) c

/-- The Laurent series `∑_{n ≥ 0} a(n) t^{-n}`. -/
noncomputable def ser (a : ℕ → K₀) : LaurentSeries K₀ :=
  ((PowerSeries.mk a : PowerSeries K₀) : LaurentSeries K₀)

lemma ser_coeff_nat (a : ℕ → K₀) (n : ℕ) : (ser a).coeff (n : ℤ) = a n := by
  simp [ser, LaurentSeries.coeff_coe_powerSeries]

lemma tpoly_mul_coeff (Q : K₀[X]) (y : LaurentSeries K₀) (i : ℤ) :
    (tpoly Q * y).coeff i = Q.sum fun j c => c * y.coeff (i + j) := by
  unfold tpoly
  rw [Polynomial.sum_def, Finset.sum_mul, HahnSeries.coeff_sum, Polynomial.sum_def]
  apply Finset.sum_congr rfl
  intro j _
  rw [HahnSeries.coeff_single_mul, sub_neg_eq_add]

/-- The coefficient of `t^{-k}` in `Q · t^m · Γ` is `T a Q (m+k)`. -/
lemma window_coeff (a : ℕ → K₀) (Q : K₀[X]) (m k : ℕ) :
    (tpoly Q * (HahnSeries.single (-(m : ℤ)) 1 * ser a)).coeff (k : ℤ) = T a Q (m + k) := by
  rw [tpoly_mul_coeff]
  unfold T
  rw [Polynomial.sum_def, Polynomial.sum_def]
  apply Finset.sum_congr rfl
  intro j _
  rw [HahnSeries.coeff_single_mul, one_mul,
    show (k : ℤ) + j - -(m : ℤ) = ((m + k + j : ℕ) : ℤ) by push_cast; ring, ser_coeff_nat]

end Laurent

section InstanceLaurent

variable {p r : ℕ} [hp : Fact p.Prime]

/-- **Theorem 1.2 for `P(t) = t`, Laurent-series form, over any field `K ⊇ 𝔽_p`.**
For every nonzero `Q ∈ K[t]`, the fractional part `⟨Q·Λ⟩` has a nonzero coefficient at some
`t^{-k}` with `k ≤ deg Q - ord_t Q + 2^{r+1}`.  Since `|Q| · |Q|_t = 2^{deg Q - ord_t Q}`, this says
exactly `|Q| · |Q|_t · |⟨Q Λ⟩| ≥ 2^{-2^{r+1}}`: `Λ` fails the `t`-adic Littlewood conjecture. -/
theorem lai_sprang_laurent {K₀ : Type*} [Field K₀] [Algebra (ZMod p) K₀] (hr : 1 ≤ r)
    (hp2 : p ≠ 2) (hdvd : 2 ^ r ∣ p - 1) (hndvd : ¬ 2 ^ (r + 1) ∣ p - 1) (Q : K₀[X])
    (hQ : Q ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Q.natDegree - Q.natTrailingDegree + 2 ^ (r + 1) ∧
      (tpoly Q * ser (fun n => algebraMap (ZMod p) K₀ (lam (muStar p r) n))).coeff (k : ℤ) ≠ 0 := by
  set v := Q.natTrailingDegree with hv
  obtain ⟨Qt, hQt⟩ : (X : K₀[X]) ^ v ∣ Q := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    exact coeff_eq_zero_of_lt_natTrailingDegree hd
  have hQt0 : Qt ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQt
    exact hQ hQt
  have hdeg : Qt.natDegree = Q.natDegree - v := by
    rw [hQt, natDegree_mul (pow_ne_zero _ X_ne_zero) hQt0, natDegree_X_pow]
    omega
  by_contra hcon
  push_neg at hcon
  apply lai_sprang_K hr hp2 hdvd hndvd Qt hQt0 v
  intro k hk1 hk2
  have h0 := hcon k hk1 (by omega)
  have h1 := window_coeff (fun n => algebraMap (ZMod p) K₀ (lam (muStar p r) n)) Q 0 k
  simp only [Nat.cast_zero, neg_zero, HahnSeries.single_zero_one, one_mul] at h1
  rw [h1, hQt, T_X_pow_mul] at h0
  rwa [show 0 + k + v = v + k by ring] at h0

end InstanceLaurent

/-! ## `lam` is the coefficient sequence of the paper's Λ

In `X = t⁻¹`, (1.2) reads `Λ(X) = Λ(X²) + ∑_ζ X/(1 - ζX²)`.  We show `∑ lam(n) Xⁿ` satisfies it
and that (1.2) with zero constant term determines `Λ` uniquely.  (`ev2 f` is `f(X²)`.) -/

section Series

variable {F₁ : Type*} [Field F₁]

/-- `ev2 f = f(X²)`. -/
noncomputable def ev2 (f : PowerSeries F₁) : PowerSeries F₁ :=
  PowerSeries.mk fun n => if Even n then PowerSeries.coeff (n / 2) f else 0

lemma inv_geom (ζ : F₁) :
    (1 - PowerSeries.C ζ * PowerSeries.X ^ 2 : PowerSeries F₁)⁻¹ =
      PowerSeries.mk fun n => if Even n then ζ ^ (n / 2) else 0 := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  ext n
  rw [mul_sub, mul_one, map_sub,
    show (PowerSeries.mk fun n => if Even n then ζ ^ (n / 2) else 0) *
        (PowerSeries.C ζ * PowerSeries.X ^ 2) =
      PowerSeries.C ζ * ((PowerSeries.mk fun n => if Even n then ζ ^ (n / 2) else 0) *
        PowerSeries.X ^ 2) by ring,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk,
    PowerSeries.coeff_one]
  rcases Nat.even_or_odd' n with ⟨u, rfl | rfl⟩
  · rcases u with _ | u
    · simp
    · have e1 : 2 * (u + 1) - 2 = 2 * u := by omega
      have e2 : 2 * (u + 1) / 2 = u + 1 := by omega
      have e3 : 2 * u / 2 = u := by omega
      simp [e1, e2, e3, pow_succ]
      ring
  · rcases u with _ | u
    · simp
    · have e1 : 2 * (u + 1) + 1 - 2 = 2 * u + 1 := by omega
      simp [e1, Nat.even_add_one]

lemma X_mul_inv_geom (ζ : F₁) :
    PowerSeries.X * (1 - PowerSeries.C ζ * PowerSeries.X ^ 2 : PowerSeries F₁)⁻¹ =
      PowerSeries.mk fun n => if Even n then 0 else ζ ^ (n / 2) := by
  rw [inv_geom]
  ext n
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    rcases Nat.even_or_odd' n with ⟨u, rfl | rfl⟩
    · have e : (2 * u + 1) / 2 = u := by omega
      have e' : 2 * u / 2 = u := by omega
      simp [e, e', Nat.even_add_one]
    · have e : (2 * u + 1 + 1) = 2 * (u + 1) := by ring
      simp [e, Nat.even_add_one]

/-- (1.2): `Λ(X) = Λ(X²) + ∑_{ζ∈S} X/(1 - ζX²)` for `Λ = ∑ lam(n) Xⁿ`. -/
theorem lam_functional (S : Finset F₁) :
    PowerSeries.mk (lam S) = ev2 (PowerSeries.mk (lam S)) +
      ∑ ζ ∈ S, PowerSeries.X * (1 - PowerSeries.C ζ * PowerSeries.X ^ 2)⁻¹ := by
  simp_rw [X_mul_inv_geom]
  ext n
  rw [map_add, map_sum]
  simp only [ev2, PowerSeries.coeff_mk]
  rcases Nat.even_or_odd' n with ⟨u, rfl | rfl⟩
  · have e : 2 * u / 2 = u := by omega
    simp [e, lam_even]
  · have e : (2 * u + 1) / 2 = u := by omega
    simp [e, lam_odd, Nat.even_add_one]

/-- Uniqueness: a power series with zero constant term satisfying (1.2) is `∑ lam(n) Xⁿ`. -/
theorem lam_unique (S : Finset F₁) (f : PowerSeries F₁) (h0 : PowerSeries.coeff 0 f = 0)
    (hf : f = ev2 f + ∑ ζ ∈ S, PowerSeries.X * (1 - PowerSeries.C ζ * PowerSeries.X ^ 2)⁻¹) :
    f = PowerSeries.mk (lam S) := by
  simp_rw [X_mul_inv_geom] at hf
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := congrArg (PowerSeries.coeff n) hf
    rw [map_add, map_sum] at h
    simp only [ev2, PowerSeries.coeff_mk] at h
    rw [PowerSeries.coeff_mk]
    rcases Nat.even_or_odd' n with ⟨u, rfl | rfl⟩
    · rcases u with _ | u
      · simp [h0, lam]
      · have e : 2 * (u + 1) / 2 = u + 1 := by omega
        simp only [e, even_two_mul, if_true, if_false, sum_const_zero, add_zero] at h
        rw [h, ih (u + 1) (by omega), PowerSeries.coeff_mk, lam_even]
    · have e : (2 * u + 1) / 2 = u := by omega
      simp [e, Nat.even_add_one] at h
      rw [h, lam_odd]

end Series

end LaiSprang

