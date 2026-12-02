import Euler

/-!
# The Sun–Wang Nahm sum for the Dynkin pair `(C₃, A₁)`

With `p = X = q^{1/2}` we prove, in `ℤ⟦X⟧` with the coefficientwise topology,
$$ \sum_{n \in ℕ^3} \frac{p^{n_1^2+n_2^2+2n_3^2-n_1n_2-2n_2n_3}}
     {(p^2;p^2)_{n_1}(p^2;p^2)_{n_2}(p^4;p^4)_{n_3}}
   = \frac{(-p;p)_\infty^2}{(-p^8;p^8)_\infty}
     + 4p\,(-p^2;p^2)_\infty^3(-p^4;p^4)_\infty(-p^8;p^8)_\infty $$
(`nahm_C3A1`), following `ramanujan/directions/B_nahm_sums.md`, §2, steps 1–5.

## Proof

1. (`nahm_reduction`) Summing over `n₁` and `n₃` with the shifted Euler sums of
   `Euler` and splitting `n₂ = 2k + σ` by parity gives
   `S = (-p;p²)_∞(-p²;p⁴)_∞ · ΣE + 4p (-p²;p²)_∞(-p⁴;p⁴)_∞ · ΣO` with
   `ΣE = ∑ p^{k²}(-p;p²)_k(-p²;p⁴)_k/(p²;p²)_{2k}` and
   `ΣO = ∑ p^{k²+k}(-p²;p²)_k(-p⁴;p⁴)_k/(p²;p²)_{2k+1}`.
2. (`eSum`) `ΣE = (-p⁴;p⁸)_∞/(p;p²)_∞`. Instead of Andrews' `q`-Bailey sum we use the deformation
   `S(c) = ∑ (-p²;p⁴)_n c^n p^{n²-n}/((c;p²)_n(p⁴;p⁴)_n)` at `c = p^j`. A telescoping
   certificate (found with sympy, verified here by `ring`) gives
   `(1-c)(1-cp²) S(c) = (1+c²p²) S(cp⁴)`; the product `(-c²p²;p⁸)_∞/(c;p²)_∞` satisfies the same
   recursion, and both sides are `≡ 1 (mod p^j)`, so they agree (`eq_zero_of_eq_mul_succ`).
3. (`oSum`) `ΣO = (-p⁸;p⁸)_∞/(p²;p⁴)_∞²`, similarly, instead of Andrews' `q`-Gauss sum: with
   `Q = p²`, `u = p^t`, `F(u) = ∑ Q^{n(n+1)/2}(-uQ²;Q²)_n/((Q;Q)_n(uQ³;Q²)_n)` satisfies
   `(1-uQ³)(1-uQ⁵) F(u) = (1+uQ⁴) F(uQ⁴)`, as does `(-uQ⁴;Q⁴)_∞/((Q;Q²)_∞(uQ³;Q²)_∞)`; at
   `u → 0` both tend to `(-Q;Q)_∞ = 1/(Q;Q²)_∞` (Euler).
4. (`nahm_C3A1`) Product bookkeeping.
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

lemma tsum_telescope {G : ℕ → ℤ⟦X⟧} (hG : Summable G) : ∑' n, (G (n + 1) - G n) = -G 0 := by
  rw [((summable_nat_add_iff 1).mpr hG).tsum_sub hG, hG.tsum_eq_zero_add]
  ring

lemma X_pow_dvd_of_eq {N e : ℕ} {f : ℤ⟦X⟧} (c : ℤ⟦X⟧) (h : f = X ^ e * c) (he : N ≤ e) :
    (X : ℤ⟦X⟧) ^ N ∣ f :=
  dvd_trans (pow_dvd_pow _ he) ⟨c, h⟩

lemma isUnit_one_add_X_pow (ε : ℤ⟦X⟧) {a : ℕ} (ha : 0 < a) : IsUnit (1 + ε * X ^ a : ℤ⟦X⟧) := by
  rw [isUnit_iff_constantCoeff]
  simp [zero_pow (show a ≠ 0 by omega)]

/-! ### The even single sum -/

/-- `a_n(j) = (-X²;X⁴)_n X^{jn + n(n-1)} / ((X^j;X²)_n (X⁴;X⁴)_n)`. -/
noncomputable def eTerm (j n : ℕ) : ℤ⟦X⟧ :=
  fp 1 2 4 n * X ^ (j * n + 2 * tri n) * Ring.inverse (fp (-1) j 2 n * fp (-1) 4 4 n)

/-- The telescoping certificate for `eTerm`. -/
noncomputable def eCert (j n : ℕ) : ℤ⟦X⟧ :=
  -(fp 1 2 4 n * X ^ (j * n + 2 * tri n) * (1 - X ^ j) * (1 - X ^ (j + 2)) * (1 - X ^ (4 * n))) *
    Ring.inverse (fp (-1) j 2 (n + 1) * fp (-1) 4 4 n)

lemma summable_eTerm (j : ℕ) : Summable (eTerm j) := by
  apply summable_of_dvd
  intro N
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  apply X_pow_dvd_of_eq (fp 1 2 4 n * X ^ (j * n) * Ring.inverse (fp (-1) j 2 n * fp (-1) 4 4 n))
    (e := 2 * tri n) (by unfold eTerm; ring)
  have := le_tri hn
  omega

lemma summable_eCert (j : ℕ) : Summable (eCert j) := by
  apply summable_of_dvd
  intro N
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  apply X_pow_dvd_of_eq (-(fp 1 2 4 n * X ^ (j * n) * (1 - X ^ j) * (1 - X ^ (j + 2)) *
      (1 - X ^ (4 * n))) * Ring.inverse (fp (-1) j 2 (n + 1) * fp (-1) 4 4 n))
    (e := 2 * tri n) (by unfold eCert; ring)
  have := le_tri hn
  omega

lemma eCert_zero (j : ℕ) : eCert j 0 = 0 := by simp [eCert]

lemma eTerm_zero (j : ℕ) : eTerm j 0 = 1 := by simp [eTerm, Ring.inverse_one]

lemma eTerm_tele (j n : ℕ) (hj : 0 < j) :
    (1 - X ^ j) * (1 - X ^ (j + 2)) * eTerm j n - (1 + X ^ (2 * j + 2)) * eTerm (j + 4) n =
      eCert j (n + 1) - eCert j n := by
  set D := fp (-1) j 2 (n + 1 + 1) * fp (-1) 4 4 (n + 1) with hD
  have hDu : IsUnit D := (isUnit_fp _ hj _ _).mul (isUnit_fp _ (by norm_num) _ _)
  have i1 : Ring.inverse (fp (-1) j 2 n * fp (-1) 4 4 n) =
      ((1 + -1 * X ^ (j + 2 * n)) * (1 + -1 * X ^ (j + 2 * (n + 1))) *
        (1 + -1 * X ^ (4 + 4 * n))) * Ring.inverse D := by
    apply inverse_eq_mul_inverse hDu
    rw [hD, fp_succ (-1) j 2 (n + 1), fp_succ (-1) j 2 n, fp_succ (-1) 4 4 n]
    ring
  have i2 : Ring.inverse (fp (-1) (j + 4) 2 n * fp (-1) 4 4 n) =
      ((1 + -1 * X ^ j) * (1 + -1 * X ^ (j + 2)) * (1 + -1 * X ^ (4 + 4 * n))) *
        Ring.inverse D := by
    apply inverse_eq_mul_inverse hDu
    rw [hD, fp_succ' (-1) j 2 (n + 1), fp_succ' (-1) (j + 2) 2 n,
      show j + 2 + 2 = j + 4 by ring, fp_succ (-1) 4 4 n]
    ring
  have i3 : Ring.inverse (fp (-1) j 2 (n + 1) * fp (-1) 4 4 n) =
      ((1 + -1 * X ^ (j + 2 * (n + 1))) * (1 + -1 * X ^ (4 + 4 * n))) * Ring.inverse D := by
    apply inverse_eq_mul_inverse hDu
    rw [hD, fp_succ (-1) j 2 (n + 1), fp_succ (-1) 4 4 n]
    ring
  unfold eTerm eCert
  rw [i1, i2, i3, ← hD, fp_succ 1 2 4 n, tri_succ]
  ring

lemma eSum_rec (j : ℕ) (hj : 0 < j) :
    (1 - X ^ j) * (1 - X ^ (j + 2)) * ∑' n, eTerm j n =
      (1 + X ^ (2 * j + 2)) * ∑' n, eTerm (j + 4) n := by
  have h := tsum_telescope (summable_eCert j)
  rw [eCert_zero, neg_zero] at h
  simp_rw [← eTerm_tele j _ hj] at h
  rw [Summable.tsum_sub ((summable_eTerm j).mul_left _) ((summable_eTerm (j + 4)).mul_left _),
    (summable_eTerm j).tsum_mul_left, (summable_eTerm (j + 4)).tsum_mul_left] at h
  linear_combination h

lemma eD_rec (j : ℕ) (hj : 0 < j) :
    ip (-1) j 2 * ∑' n, eTerm j n - ip 1 (2 * j + 2) 8 =
      (1 + X ^ (2 * j + 2)) * (ip (-1) (j + 4) 2 * ∑' n, eTerm (j + 4) n -
        ip 1 (2 * (j + 4) + 2) 8) := by
  have h1 : ip (-1) j 2 = (1 + -1 * X ^ j) * ((1 + -1 * X ^ (j + 2)) * ip (-1) (j + 4) 2) := by
    rw [ip_eq_mul (-1) j two_pos, ip_eq_mul (-1) (j + 2) two_pos, show j + 2 + 2 = j + 4 by ring]
  have h2 : ip 1 (2 * j + 2) 8 = (1 + 1 * X ^ (2 * j + 2)) * ip 1 (2 * (j + 4) + 2) 8 := by
    rw [ip_eq_mul 1 (2 * j + 2) (by norm_num), show 2 * j + 2 + 8 = 2 * (j + 4) + 2 by ring]
  have hr := eSum_rec j hj
  linear_combination (∑' n, eTerm j n) * h1 + ip (-1) (j + 4) 2 * hr - h2

lemma eD_dvd (j : ℕ) :
    (X : ℤ⟦X⟧) ^ j ∣ ip (-1) j 2 * ∑' n, eTerm j n - ip 1 (2 * j + 2) 8 := by
  have h1 := ip_sub_one_dvd (-1) j two_pos
  have h2 : (X : ℤ⟦X⟧) ^ j ∣ ∑' n, eTerm j n - 1 := by
    have := X_pow_dvd_tsum_sub_zero (summable_eTerm j) (N := j) (fun n ↦ by
      apply X_pow_dvd_of_eq (fp 1 2 4 (n + 1) * X ^ (j * n + 2 * tri (n + 1)) *
        Ring.inverse (fp (-1) j 2 (n + 1) * fp (-1) 4 4 (n + 1))) (e := j) (by unfold eTerm; ring)
        le_rfl)
    rwa [eTerm_zero] at this
  have h3 : (X : ℤ⟦X⟧) ^ j ∣ ip 1 (2 * j + 2) 8 - 1 :=
    dvd_trans (pow_dvd_pow _ (by omega)) (ip_sub_one_dvd 1 (2 * j + 2) (by norm_num))
  have : ip (-1) j 2 * ∑' n, eTerm j n - ip 1 (2 * j + 2) 8 =
      (ip (-1) j 2 - 1) * ∑' n, eTerm j n + (∑' n, eTerm j n - 1) - (ip 1 (2 * j + 2) 8 - 1) := by
    ring
  rw [this]
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_left h1 _) h2) h3

/-- The even single sum, multiplied out: `ΣE · (X;X²)_∞ = (-X⁴;X⁸)_∞`. -/
theorem tsum_eTerm_mul : (∑' n, eTerm 1 n) * ip (-1) 1 2 = ip 1 4 8 := by
  set D : ℕ → ℤ⟦X⟧ := fun i ↦
    ip (-1) (1 + 4 * i) 2 * ∑' n, eTerm (1 + 4 * i) n - ip 1 (2 * (1 + 4 * i) + 2) 8 with hD
  have hrec : ∀ i, D i = (1 + X ^ (2 * (1 + 4 * i) + 2)) * D (i + 1) := by
    intro i
    simp only [hD]
    rw [show 1 + 4 * (i + 1) = 1 + 4 * i + 4 by ring]
    exact eD_rec (1 + 4 * i) (by omega)
  have hdvd : ∀ i, (X : ℤ⟦X⟧) ^ i ∣ D i := fun i ↦
    dvd_trans (pow_dvd_pow _ (by omega)) (eD_dvd (1 + 4 * i))
  have := eq_zero_of_eq_mul_succ hrec hdvd
  simp only [hD, mul_zero, add_zero, sub_eq_zero] at this
  rw [mul_comm]
  exact this

/-! ### The odd single sum -/

/-- `b_n(t) = X^{n(n+1)} (-X^{t+4};X⁴)_n / ((X²;X²)_n (X^{t+6};X⁴)_n)`. -/
noncomputable def oTerm (t n : ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * tri (n + 1)) * fp 1 (t + 4) 4 n * Ring.inverse (fp (-1) 2 2 n * fp (-1) (t + 6) 4 n)

/-- The telescoping certificate for `oTerm`. -/
noncomputable def oCert (t n : ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * tri (n + 1)) * fp 1 (t + 4) 4 n *
    (X ^ (t + 4) * (1 - X ^ (2 * n)) * (1 - X ^ (t + 6)) * (1 - X ^ (t + 10)) *
      (X ^ (t + 6 + 4 * n) - (1 + X ^ 2) * X ^ (2 * n) - 1)) *
    Ring.inverse (fp (-1) 2 2 n * fp (-1) (t + 6) 4 (n + 1))

lemma summable_oTerm (t : ℕ) : Summable (oTerm t) := by
  apply summable_of_dvd
  intro N
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  apply X_pow_dvd_of_eq (fp 1 (t + 4) 4 n * Ring.inverse (fp (-1) 2 2 n * fp (-1) (t + 6) 4 n))
    (e := 2 * tri (n + 1)) (by unfold oTerm; ring)
  have := le_tri (show N + 1 ≤ n + 1 by omega)
  omega

lemma summable_oCert (t : ℕ) : Summable (oCert t) := by
  apply summable_of_dvd
  intro N
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  apply X_pow_dvd_of_eq (fp 1 (t + 4) 4 n *
    (X ^ (t + 4) * (1 - X ^ (2 * n)) * (1 - X ^ (t + 6)) * (1 - X ^ (t + 10)) *
      (X ^ (t + 6 + 4 * n) - (1 + X ^ 2) * X ^ (2 * n) - 1)) *
    Ring.inverse (fp (-1) 2 2 n * fp (-1) (t + 6) 4 (n + 1)))
    (e := 2 * tri (n + 1)) (by unfold oCert; ring)
  have := le_tri (show N + 1 ≤ n + 1 by omega)
  omega

lemma oCert_zero (t : ℕ) : oCert t 0 = 0 := by simp [oCert]

lemma oTerm_tele (t n : ℕ) :
    (1 + X ^ (t + 4)) * (1 - X ^ (t + 6)) * (1 - X ^ (t + 10)) * oTerm t n -
        (1 + X ^ (t + 4)) * (1 + X ^ (t + 8)) * oTerm (t + 8) n =
      oCert t (n + 1) - oCert t n := by
  set D := fp (-1) 2 2 (n + 1) * fp (-1) (t + 6) 4 (n + 1 + 1) with hD
  have hDu : IsUnit D := (isUnit_fp _ (by norm_num) _ _).mul (isUnit_fp _ (by omega) _ _)
  have i1 : Ring.inverse (fp (-1) 2 2 n * fp (-1) (t + 6) 4 n) =
      ((1 + -1 * X ^ (2 + 2 * n)) * (1 + -1 * X ^ (t + 6 + 4 * n)) *
        (1 + -1 * X ^ (t + 6 + 4 * (n + 1)))) * Ring.inverse D := by
    apply inverse_eq_mul_inverse hDu
    rw [hD, fp_succ (-1) 2 2 n, fp_succ (-1) (t + 6) 4 (n + 1), fp_succ (-1) (t + 6) 4 n]
    ring
  have i2 : Ring.inverse (fp (-1) 2 2 n * fp (-1) (t + 8 + 6) 4 n) =
      ((1 + -1 * X ^ (2 + 2 * n)) * (1 + -1 * X ^ (t + 6)) * (1 + -1 * X ^ (t + 10))) *
        Ring.inverse D := by
    apply inverse_eq_mul_inverse hDu
    rw [hD, fp_succ (-1) 2 2 n, fp_succ' (-1) (t + 6) 4 (n + 1), fp_succ' (-1) (t + 6 + 4) 4 n,
      show t + 6 + 4 + 4 = t + 8 + 6 by ring, show t + 6 + 4 = t + 10 by ring]
    ring
  have i3 : Ring.inverse (fp (-1) 2 2 n * fp (-1) (t + 6) 4 (n + 1)) =
      ((1 + -1 * X ^ (2 + 2 * n)) * (1 + -1 * X ^ (t + 6 + 4 * (n + 1)))) * Ring.inverse D := by
    apply inverse_eq_mul_inverse hDu
    rw [hD, fp_succ (-1) 2 2 n, fp_succ (-1) (t + 6) 4 (n + 1)]
    ring
  have hnum : (1 + X ^ (t + 4)) * (1 + X ^ (t + 8)) * fp 1 (t + 8 + 4) 4 n =
      fp 1 (t + 4) 4 n * (1 + 1 * X ^ (t + 4 + 4 * n)) * (1 + 1 * X ^ (t + 4 + 4 * (n + 1))) := by
    have e1 := fp_succ' 1 (t + 4) 4 (n + 1)
    have e2 := fp_succ' 1 (t + 4 + 4) 4 n
    have e3 := fp_succ 1 (t + 4) 4 (n + 1)
    have e4 := fp_succ 1 (t + 4) 4 n
    rw [show t + 4 + 4 + 4 = t + 8 + 4 by ring, show t + 4 + 4 = t + 8 by ring] at e2
    rw [show t + 4 + 4 = t + 8 by ring] at e1
    rw [e2] at e1
    rw [e4] at e3
    linear_combination e3 - e1
  unfold oTerm oCert
  rw [i1, i2, i3, ← hD, fp_succ 1 (t + 4) 4 n, tri_succ (n + 1)]
  linear_combination (-(X ^ (2 * tri (n + 1)) * ((1 + -1 * X ^ (2 + 2 * n)) *
    (1 + -1 * X ^ (t + 6)) * (1 + -1 * X ^ (t + 10))) * Ring.inverse D)) * hnum

lemma oSum_rec (t : ℕ) :
    (1 - X ^ (t + 6)) * (1 - X ^ (t + 10)) * ∑' n, oTerm t n =
      (1 + X ^ (t + 8)) * ∑' n, oTerm (t + 8) n := by
  have h := tsum_telescope (summable_oCert t)
  rw [oCert_zero, neg_zero] at h
  simp_rw [← oTerm_tele t] at h
  rw [Summable.tsum_sub ((summable_oTerm t).mul_left _) ((summable_oTerm (t + 8)).mul_left _),
    (summable_oTerm t).tsum_mul_left, (summable_oTerm (t + 8)).tsum_mul_left] at h
  have hne : (1 + X ^ (t + 4) : ℤ⟦X⟧) ≠ 0 := by
    simpa using (isUnit_one_add_X_pow 1 (a := t + 4) (by omega)).ne_zero
  apply mul_left_cancel₀ hne
  linear_combination h

lemma oD_rec (t : ℕ) :
    (∑' n, oTerm t n) * ip (-1) 2 4 * ip (-1) (t + 6) 4 - ip 1 (t + 8) 8 =
      (1 + X ^ (t + 8)) * ((∑' n, oTerm (t + 8) n) * ip (-1) 2 4 * ip (-1) (t + 8 + 6) 4 -
        ip 1 (t + 8 + 8) 8) := by
  have h1 : ip (-1) (t + 6) 4 =
      (1 + -1 * X ^ (t + 6)) * ((1 + -1 * X ^ (t + 10)) * ip (-1) (t + 8 + 6) 4) := by
    rw [ip_eq_mul (-1) (t + 6) (by norm_num), ip_eq_mul (-1) (t + 6 + 4) (by norm_num),
      show t + 6 + 4 + 4 = t + 8 + 6 by ring, show t + 6 + 4 = t + 10 by ring]
  have h2 : ip 1 (t + 8) 8 = (1 + 1 * X ^ (t + 8)) * ip 1 (t + 8 + 8) 8 :=
    ip_eq_mul 1 (t + 8) (by norm_num)
  have hr := oSum_rec t
  linear_combination ((∑' n, oTerm t n) * ip (-1) 2 4) * h1 +
    (ip (-1) 2 4 * ip (-1) (t + 8 + 6) 4) * hr - h2

lemma oTerm_sub_euler_dvd (t n : ℕ) :
    (X : ℤ⟦X⟧) ^ (t + 4) ∣ oTerm t n - X ^ (2 * n + 2 * tri n) * Ring.inverse (fp (-1) 2 2 n) := by
  set V := fp (-1) (t + 6) 4 n
  have hV : V * Ring.inverse V = 1 := Ring.mul_inverse_cancel _ (isUnit_fp _ (by omega) _ _)
  have key : oTerm t n - X ^ (2 * n + 2 * tri n) * Ring.inverse (fp (-1) 2 2 n) =
      X ^ (2 * n + 2 * tri n) * Ring.inverse (fp (-1) 2 2 n) * Ring.inverse V *
        ((fp 1 (t + 4) 4 n - 1) - (V - 1)) := by
    unfold oTerm
    rw [Ring.mul_inverse_rev, tri_succ]
    linear_combination (X ^ (2 * n + 2 * tri n) * Ring.inverse (fp (-1) 2 2 n)) * hV
  rw [key]
  apply dvd_mul_of_dvd_right
  exact dvd_sub (fp_sub_one_dvd _ _ _ _)
    (dvd_trans (pow_dvd_pow _ (by omega)) (fp_sub_one_dvd _ _ _ _))

lemma oD_dvd (t : ℕ) :
    (X : ℤ⟦X⟧) ^ (t + 4) ∣
      (∑' n, oTerm t n) * ip (-1) 2 4 * ip (-1) (t + 6) 4 - ip 1 (t + 8) 8 := by
  have he := euler 2 (b := 2) two_pos
  have hF : (X : ℤ⟦X⟧) ^ (t + 4) ∣ ∑' n, oTerm t n - ip 1 2 2 := by
    rw [← he.tsum_eq, ← (summable_oTerm t).tsum_sub he.summable]
    apply X_pow_dvd_tsum ((summable_oTerm t).sub he.summable)
    intro n
    exact oTerm_sub_euler_dvd t n
  have hB : (X : ℤ⟦X⟧) ^ (t + 4) ∣ ip (-1) (t + 6) 4 - 1 :=
    dvd_trans (pow_dvd_pow _ (by omega)) (ip_sub_one_dvd (-1) (t + 6) (by norm_num))
  have hC : (X : ℤ⟦X⟧) ^ (t + 4) ∣ ip 1 (t + 8) 8 - 1 :=
    dvd_trans (pow_dvd_pow _ (by omega)) (ip_sub_one_dvd 1 (t + 8) (by norm_num))
  have hP : ip 1 2 2 * ip (-1) 2 4 = 1 := ip_one_mul_ip_neg_one (a := 2) two_pos
  have : (∑' n, oTerm t n) * ip (-1) 2 4 * ip (-1) (t + 6) 4 - ip 1 (t + 8) 8 =
      (∑' n, oTerm t n - ip 1 2 2) * (ip (-1) 2 4 * ip (-1) (t + 6) 4) +
        ip 1 2 2 * ip (-1) 2 4 * (ip (-1) (t + 6) 4 - 1) - (ip 1 (t + 8) 8 - 1) := by
    linear_combination hP
  rw [this]
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hF _) (dvd_mul_of_dvd_right hB _)) hC

/-- The odd single sum (deformed form, multiplied out). -/
theorem tsum_oTerm_mul : (∑' n, oTerm 0 n) * ip (-1) 2 4 * ip (-1) 6 4 = ip 1 8 8 := by
  set D : ℕ → ℤ⟦X⟧ := fun i ↦
    (∑' n, oTerm (8 * i) n) * ip (-1) 2 4 * ip (-1) (8 * i + 6) 4 - ip 1 (8 * i + 8) 8 with hD
  have hrec : ∀ i, D i = (1 + X ^ (8 * i + 8)) * D (i + 1) := by
    intro i
    simp only [hD]
    rw [show 8 * (i + 1) = 8 * i + 8 by ring, show 8 * i + 8 + 6 = 8 * i + 8 + 6 by ring]
    exact oD_rec (8 * i)
  have hdvd : ∀ i, (X : ℤ⟦X⟧) ^ i ∣ D i := fun i ↦
    dvd_trans (pow_dvd_pow _ (by omega)) (oD_dvd (8 * i))
  have := eq_zero_of_eq_mul_succ hrec hdvd
  simpa only [hD, mul_zero, zero_add, sub_eq_zero] using this

/-! ### The two single sums in the form of the paper -/

lemma fp_two_two_even (k : ℕ) :
    fp (-1) 2 2 (2 * k) = fp (-1) 1 2 k * fp (-1) 4 4 k * fp 1 1 2 k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, fp_succ, fp_succ, ih, fp_succ (-1) 1 2 k,
      fp_succ (-1) 4 4 k, fp_succ 1 1 2 k]
    ring

lemma fp_two_two_odd (k : ℕ) :
    fp (-1) 2 2 (2 * k + 1) = (1 - X ^ 2) * fp (-1) 6 4 k * fp (-1) 2 2 k * fp 1 2 2 k := by
  induction k with
  | zero => simp [fp]; ring
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, fp_succ, fp_succ, ih,
      fp_succ (-1) 6 4 k, fp_succ (-1) 2 2 k, fp_succ 1 2 2 k]
    ring

/-- `e_k = X^{k²} (-X;X²)_k (-X²;X⁴)_k / (X²;X²)_{2k}`. -/
noncomputable def evenTerm (k : ℕ) : ℤ⟦X⟧ :=
  X ^ (k ^ 2) * fp 1 1 2 k * fp 1 2 4 k * Ring.inverse (fp (-1) 2 2 (2 * k))

/-- `o_k = X^{k²+k} (-X²;X²)_k (-X⁴;X⁴)_k / (X²;X²)_{2k+1}`. -/
noncomputable def oddTerm (k : ℕ) : ℤ⟦X⟧ :=
  X ^ (k ^ 2 + k) * fp 1 2 2 k * fp 1 4 4 k * Ring.inverse (fp (-1) 2 2 (2 * k + 1))

lemma evenTerm_eq (k : ℕ) : evenTerm k = eTerm 1 k := by
  unfold evenTerm eTerm
  rw [inverse_eq_mul_inverse (isUnit_fp (-1) (a := 2) two_pos 2 (2 * k)) (fp_two_two_even k)]
  have h := two_mul_tri_add k
  rw [show 1 * k + 2 * tri k = k ^ 2 by rw [sq]; omega]
  ring

lemma oddTerm_mul (k : ℕ) : oddTerm k * (1 - X ^ 2) = oTerm 0 k := by
  unfold oddTerm oTerm
  have hD : fp (-1) 2 2 (2 * k + 1) = (fp (-1) 2 2 k * fp (-1) (0 + 6) 4 k) *
      ((1 - X ^ 2) * fp 1 2 2 k) := by
    rw [fp_two_two_odd k]; ring
  rw [inverse_eq_mul_inverse (isUnit_fp (-1) (a := 2) two_pos 2 (2 * k + 1)) hD]
  have h := two_mul_tri_add k
  rw [show 2 * tri (k + 1) = k ^ 2 + k by rw [tri_succ, sq]; omega]
  ring

lemma summable_oddTerm : Summable oddTerm := by
  apply summable_of_dvd
  intro N
  filter_upwards [eventually_ge_atTop N] with n hn
  apply X_pow_dvd_of_eq (fp 1 2 2 n * fp 1 4 4 n * Ring.inverse (fp (-1) 2 2 (2 * n + 1)))
    (e := n ^ 2 + n) (by unfold oddTerm; ring)
  omega

/-- **The even single sum** (`(Ba)` with `x = p², b = ip, c = p`):
`∑_k p^{k²}(-p;p²)_k(-p²;p⁴)_k/(p²;p²)_{2k} = (-p⁴;p⁸)_∞/(p;p²)_∞`, multiplied out. -/
theorem evenSum_mul : (∑' k, evenTerm k) * ip (-1) 1 2 = ip 1 4 8 := by
  simp_rw [evenTerm_eq]
  exact tsum_eTerm_mul

/-- **The odd single sum** (`(Ga)` with `x = p², a = ip², b = -ip²`):
`∑_k p^{k²+k}(-p²;p²)_k(-p⁴;p⁴)_k/(p²;p²)_{2k+1} = (-p⁸;p⁸)_∞/(p²;p⁴)_∞²`, multiplied out. -/
theorem oddSum_mul : (∑' k, oddTerm k) * ip (-1) 2 4 ^ 2 = ip 1 8 8 := by
  have h1 : (∑' k, oddTerm k) * (1 - X ^ 2) = ∑' k, oTerm 0 k := by
    rw [← summable_oddTerm.tsum_mul_right]
    simp_rw [oddTerm_mul]
  have h2 : ip (-1) 2 4 = (1 + -1 * X ^ 2) * ip (-1) 6 4 := ip_eq_mul (-1) 2 (by norm_num)
  rw [← tsum_oTerm_mul, ← h1, sq]
  nth_rewrite 2 [h2]
  ring

/-- `∑_k p^{k²}(-p²;p⁴)_k/((p;p²)_k(p⁴;p⁴)_k) = (-p⁴;p⁸)_∞/(p;p²)_∞`. -/
theorem eSum :
    HasSum (fun k ↦ X ^ (k ^ 2) * fp 1 2 4 k * Ring.inverse (fp (-1) 1 2 k * fp (-1) 4 4 k))
      (ip 1 4 8 * Ring.inverse (ip (-1) 1 2)) := by
  have hf : (fun k ↦ X ^ (k ^ 2) * fp 1 2 4 k * Ring.inverse (fp (-1) 1 2 k * fp (-1) 4 4 k)) =
      eTerm 1 := by
    funext k
    unfold eTerm
    have h := two_mul_tri_add k
    rw [show 1 * k + 2 * tri k = k ^ 2 by rw [sq]; omega]
    ring
  rw [hf, ← tsum_eTerm_mul, mul_assoc, Ring.mul_inverse_cancel _ (isUnit_ip _ one_pos two_pos),
    mul_one]
  exact (summable_eTerm 1).hasSum

/-- `∑_k p^{k²+k}(-p²;p²)_k(-p⁴;p⁴)_k/(p²;p²)_{2k+1} = (-p⁸;p⁸)_∞/(p²;p⁴)_∞²`. -/
theorem oSum : HasSum oddTerm (ip 1 8 8 * Ring.inverse (ip (-1) 2 4 ^ 2)) := by
  rw [← oddSum_mul, mul_assoc,
    Ring.mul_inverse_cancel _ ((isUnit_ip _ two_pos (by norm_num)).pow 2), mul_one]
  exact summable_oddTerm.hasSum

/-! ### The triple sum and its reduction -/

/-- The quadratic form `n₁² + n₂² + 2n₃² - n₁n₂ - 2n₂n₃`. -/
def nahmExp (a m b : ℕ) : ℤ := (a : ℤ) ^ 2 + (m : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 - a * m - 2 * m * b

lemma two_mul_nahmExp (a m b : ℕ) :
    2 * nahmExp a m b = ((a : ℤ) - m) ^ 2 + (a : ℤ) ^ 2 + ((m : ℤ) - 2 * b) ^ 2 := by
  unfold nahmExp; ring

lemma nahmExp_nonneg (a m b : ℕ) : 0 ≤ nahmExp a m b := by
  have := two_mul_nahmExp a m b
  nlinarith [sq_nonneg ((a : ℤ) - m), sq_nonneg (a : ℤ), sq_nonneg ((m : ℤ) - 2 * b)]

lemma int_le_sq (x : ℤ) : x ≤ x ^ 2 := by
  rcases le_or_gt x 0 with h | h <;> nlinarith

lemma le_nahmExp (a m b : ℕ) :
    (a : ℤ) ≤ 2 * nahmExp a m b ∧ (m : ℤ) ≤ 2 * nahmExp a m b ∧ (b : ℤ) ≤ nahmExp a m b := by
  have h := two_mul_nahmExp a m b
  have h1 := int_le_sq (a : ℤ)
  have h2 := int_le_sq ((m : ℤ) - a)
  have h3 := int_le_sq (2 * (b : ℤ) - m)
  have s1 := sq_nonneg ((a : ℤ) - m)
  have s2 := sq_nonneg ((m : ℤ) - 2 * b)
  have e2 : ((m : ℤ) - a) ^ 2 = ((a : ℤ) - m) ^ 2 := by ring
  have e3 : (2 * (b : ℤ) - m) ^ 2 = ((m : ℤ) - 2 * b) ^ 2 := by ring
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The summand of the Nahm sum (indices `(n₁, n₂, n₃)`). -/
noncomputable def nahmTerm (n : ℕ × ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (nahmExp n.1 n.2.1 n.2.2).toNat *
    Ring.inverse (fp (-1) 2 2 n.1 * fp (-1) 2 2 n.2.1 * fp (-1) 4 4 n.2.2)

lemma summable_nahmTerm : Summable nahmTerm := by
  rw [summable_iff_summable_coeff]
  intro d
  apply summable_of_hasFiniteSupport
  apply Set.Finite.subset (range (2 * d + 1) ×ˢ range (2 * d + 1) ×ˢ range (2 * d + 1)).finite_toSet
  intro n hn
  rw [Function.mem_support] at hn
  unfold nahmTerm at hn
  rw [coeff_X_pow_mul'] at hn
  have hle : (nahmExp n.1 n.2.1 n.2.2).toNat ≤ d := by
    by_contra h
    exact hn (by simp [h])
  have hle' : nahmExp n.1 n.2.1 n.2.2 ≤ d := by
    have := Int.toNat_of_nonneg (nahmExp_nonneg n.1 n.2.1 n.2.2)
    omega
  obtain ⟨h1, h2, h3⟩ := le_nahmExp n.1 n.2.1 n.2.2
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
  omega

lemma nahmTerm_factor (k s a b : ℕ) (hs : s ≤ 1) :
    nahmTerm (a, 2 * k + s, b) = (X ^ (k ^ 2 + s * (k + 1)) * Ring.inverse (fp (-1) 2 2 (2 * k + s))) *
      (shTerm 1 s k a * shTerm 2 s k b) := by
  unfold nahmTerm shTerm
  simp only [Ring.mul_inverse_rev, show 2 * 1 = 2 by rfl, show 2 * 2 = 4 by rfl]
  have he : (nahmExp a (2 * k + s) b).toNat = k ^ 2 + s * (k + 1) + (shExp 1 s a k + shExp 2 s b k) := by
    have h1 := shExp_cast 1 s a k hs
    have h2 := shExp_cast 2 s b k hs
    have h0 := Int.toNat_of_nonneg (nahmExp_nonneg a (2 * k + s) b)
    have : ((nahmExp a (2 * k + s) b).toNat : ℤ) =
        ((k ^ 2 + s * (k + 1) + (shExp 1 s a k + shExp 2 s b k) : ℕ) : ℤ) := by
      rw [h0]
      push_cast
      rw [h1, h2]
      unfold nahmExp
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
      · push_cast; ring
      · push_cast; ring
    exact_mod_cast this
  rw [he, pow_add, pow_add]
  ring

/-- The reordering `(m, (a, b)) ↦ (a, m, b)`. -/
def nahmPerm : ℕ × ℕ × ℕ ≃ ℕ × ℕ × ℕ where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma fiber_tsum (k s : ℕ) (hs : s ≤ 1) :
    ∑' ab : ℕ × ℕ, (nahmTerm ∘ nahmPerm) (2 * k + s, ab) =
      (X ^ (k ^ 2 + s * (k + 1)) * Ring.inverse (fp (-1) 2 2 (2 * k + s))) *
        ((fp 1 (1 * (1 + s)) (2 * 1) k * ip 1 (1 * (1 - s)) (2 * 1)) *
          (fp 1 (2 * (1 + s)) (2 * 2) k * ip 1 (2 * (1 - s)) (2 * 2))) := by
  have hsum : Summable (nahmTerm ∘ nahmPerm) := (nahmPerm.summable_iff).mpr summable_nahmTerm
  rw [(hsum.prod_factor (2 * k + s)).tsum_prod]
  have hs1 := summable_shTerm 1 s k one_pos hs
  have hs2 := summable_shTerm 2 s k two_pos hs
  have e1 : HasSum (shTerm 1 s k) _ := shiftedEuler 1 s k one_pos hs
  have e2 : HasSum (shTerm 2 s k) _ := shiftedEuler 2 s k two_pos hs
  set c := X ^ (k ^ 2 + s * (k + 1)) * Ring.inverse (fp (-1) 2 2 (2 * k + s))
  have inner : ∀ a, ∑' b, (nahmTerm ∘ nahmPerm) (2 * k + s, (a, b)) =
      c * shTerm 1 s k a * ∑' b, shTerm 2 s k b := by
    intro a
    rw [← hs2.tsum_mul_left]
    congr 1
    funext b
    simp only [Function.comp, nahmPerm, Equiv.coe_fn_mk]
    rw [nahmTerm_factor k s a b hs]
    ring
  simp_rw [inner]
  rw [(hs1.mul_left c).tsum_mul_right, hs1.tsum_mul_left, e1.tsum_eq, e2.tsum_eq]
  ring

/-- **Reduction** (§2, steps 1–2): the triple sum equals
`(-X;X²)_∞(-X²;X⁴)_∞ ΣE + 4X (-X²;X²)_∞(-X⁴;X⁴)_∞ ΣO`. -/
theorem nahm_reduction :
    HasSum nahmTerm (ip 1 1 2 * ip 1 2 4 * ∑' k, evenTerm k +
      4 * X * (ip 1 2 2 * ip 1 4 4) * ∑' k, oddTerm k) := by
  rw [← nahmPerm.hasSum_iff]
  have hsum : Summable (nahmTerm ∘ nahmPerm) := (nahmPerm.summable_iff).mpr summable_nahmTerm
  have hfib := hsum.hasSum.prod_fiberwise (fun m ↦ (hsum.prod_factor m).hasSum)
  suffices hT : HasSum (fun m ↦ ∑' ab : ℕ × ℕ, (nahmTerm ∘ nahmPerm) (m, ab))
      (ip 1 1 2 * ip 1 2 4 * ∑' k, evenTerm k +
        4 * X * (ip 1 2 2 * ip 1 4 4) * ∑' k, oddTerm k) by
    rw [← hfib.unique hT]
    exact hsum.hasSum
  apply HasSum.even_add_odd
  · have hE : HasSum evenTerm (∑' k, evenTerm k) := by
      rw [show evenTerm = eTerm 1 from funext evenTerm_eq]
      exact (summable_eTerm 1).hasSum
    convert hE.mul_left (ip 1 1 2 * ip 1 2 4) using 1
    funext k
    have := fiber_tsum k 0 zero_le_one
    simp only [add_zero, zero_mul, Nat.sub_zero, mul_one] at this
    rw [this]
    unfold evenTerm
    norm_num
    ring
  · have hO : HasSum oddTerm (∑' k, oddTerm k) := summable_oddTerm.hasSum
    convert hO.mul_left (4 * X * (ip 1 2 2 * ip 1 4 4)) using 1
    funext k
    have := fiber_tsum k 1 le_rfl
    rw [this]
    have h2 : ip 1 0 2 = (1 + 1 * X ^ 0) * ip 1 2 2 := ip_eq_mul 1 0 two_pos
    have h4 : ip 1 0 4 = (1 + 1 * X ^ 0) * ip 1 4 4 := ip_eq_mul 1 0 (by norm_num)
    norm_num at h2 h4 ⊢
    rw [h2, h4]
    unfold oddTerm
    ring

/-! ### The main theorem -/

/-- **Theorem 1, the case `(C₃,A₁)`**, in `ip`/`fp` notation, multiplied out. -/
theorem nahm_C3A1_mul :
    HasSum nahmTerm ((ip 1 1 1 ^ 2 + 4 * X * ip 1 2 2 ^ 3 * ip 1 4 4 * ip 1 8 8 ^ 2) *
      Ring.inverse (ip 1 8 8)) := by
  have hR := nahm_reduction
  set SE := ∑' k, evenTerm k
  set SO := ∑' k, oddTerm k
  have hE := evenSum_mul
  have hO := oddSum_mul
  have hp1 : ip 1 1 1 * ip (-1) 1 2 = 1 := by simpa using ip_one_mul_ip_neg_one (a := 1) one_pos
  have hp2 : ip 1 2 2 * ip (-1) 2 4 = 1 := ip_one_mul_ip_neg_one (a := 2) two_pos
  have h1 : ip 1 1 2 * ip 1 2 2 = ip 1 1 1 := by simpa using ip_even_odd 1 1 (d := 1) one_pos
  have h2 : ip 1 2 4 * ip 1 4 4 = ip 1 2 2 := by simpa using ip_even_odd 1 2 (d := 2) two_pos
  have h3 : ip 1 4 8 * ip 1 8 8 = ip 1 4 4 := by simpa using ip_even_odd 1 4 (d := 4) (by norm_num)
  have hE' : SE = ip 1 4 8 * ip 1 1 1 := by
    linear_combination (-SE) * hp1 + ip 1 1 1 * hE
  have hO' : SO = ip 1 8 8 * ip 1 2 2 ^ 2 := by
    linear_combination (-SO) * (ip 1 2 2 * ip (-1) 2 4 + 1) * hp2 + ip 1 2 2 ^ 2 * hO
  have hu : ip 1 8 8 * Ring.inverse (ip 1 8 8) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_ip _ (by norm_num) (by norm_num))
  convert hR using 1
  rw [hE', hO']
  linear_combination (ip 1 1 2 * ip 1 2 4 * (ip 1 4 8 * ip 1 1 1) +
      4 * X * (ip 1 2 2 * ip 1 4 4) * (ip 1 8 8 * ip 1 2 2 ^ 2)) * hu -
    (Ring.inverse (ip 1 8 8)) * ((ip 1 1 2 * ip 1 2 4 * ip 1 1 1) * h3 +
      (ip 1 1 2 * ip 1 1 1) * h2 + ip 1 1 1 * h1)

lemma fp_neg_one_eq (a n : ℕ) :
    fp (-1) a a n = ∏ i ∈ range n, (1 - (X : ℤ⟦X⟧) ^ (a * (i + 1))) := by
  unfold fp
  exact prod_congr rfl fun i _ ↦ by ring_nf

lemma ip_one_eq (a : ℕ) : ip 1 a a = ∏' i, (1 + (X : ℤ⟦X⟧) ^ (a * (i + 1))) := by
  unfold ip
  congr 1
  funext i
  ring_nf

/-- **Theorem 1, the case `(C₃,A₁)`** (`ramanujan/directions/B_nahm_sums.md`, §2, product form
after step 5). With `p = X`:
`∑_{n ∈ ℕ³} p^{n₁²+n₂²+2n₃²-n₁n₂-2n₂n₃} / ((p²;p²)_{n₁}(p²;p²)_{n₂}(p⁴;p⁴)_{n₃})
  = (-p;p)_∞² / (-p⁸;p⁸)_∞ + 4p (-p²;p²)_∞³ (-p⁴;p⁴)_∞ (-p⁸;p⁸)_∞`
in `ℤ⟦X⟧` with the coefficientwise topology. The exponent is a nonnegative integer
(`nahmExp_nonneg`). -/
theorem nahm_C3A1 :
    HasSum (fun n : ℕ × ℕ × ℕ ↦
        (X : ℤ⟦X⟧) ^ ((n.1 : ℤ) ^ 2 + (n.2.1 : ℤ) ^ 2 + 2 * (n.2.2 : ℤ) ^ 2 - n.1 * n.2.1 -
            2 * n.2.1 * n.2.2).toNat *
          Ring.inverse ((∏ i ∈ range n.1, (1 - X ^ (2 * (i + 1)))) *
            (∏ i ∈ range n.2.1, (1 - X ^ (2 * (i + 1)))) *
            (∏ i ∈ range n.2.2, (1 - X ^ (4 * (i + 1))))))
      ((∏' i, (1 + (X : ℤ⟦X⟧) ^ (i + 1))) ^ 2 * Ring.inverse (∏' i, (1 + (X : ℤ⟦X⟧) ^ (8 * (i + 1)))) +
        4 * X * (∏' i, (1 + (X : ℤ⟦X⟧) ^ (2 * (i + 1)))) ^ 3 *
          (∏' i, (1 + (X : ℤ⟦X⟧) ^ (4 * (i + 1)))) * (∏' i, (1 + (X : ℤ⟦X⟧) ^ (8 * (i + 1))))) := by
  have h := nahm_C3A1_mul
  have hu : ip 1 8 8 * Ring.inverse (ip 1 8 8) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_ip _ (by norm_num) (by norm_num))
  rw [← ip_one_eq 2, ← ip_one_eq 4, ← ip_one_eq 8, show (fun i : ℕ ↦ (1 + (X : ℤ⟦X⟧) ^ (i + 1))) =
    fun i ↦ (1 + X ^ (1 * (i + 1))) by funext i; ring_nf, ← ip_one_eq 1]
  convert h using 1
  · funext n
    unfold nahmTerm nahmExp
    rw [fp_neg_one_eq 2, fp_neg_one_eq 2, fp_neg_one_eq 4]
  · linear_combination (-(4 * X * ip 1 2 2 ^ 3 * ip 1 4 4 * ip 1 8 8)) * hu

/-- The same identity with the denominator `(-p⁸;p⁸)_∞` cleared (it is a unit). -/
theorem nahm_C3A1_cleared :
    (∑' n, nahmTerm n) * ip 1 8 8 = ip 1 1 1 ^ 2 + 4 * X * ip 1 2 2 ^ 3 * ip 1 4 4 * ip 1 8 8 ^ 2 := by
  rw [nahm_C3A1_mul.tsum_eq, mul_assoc, Ring.inverse_mul_cancel _
    (isUnit_ip _ (by norm_num) (by norm_num)), mul_one]

end QSeries
end Ramanujan
