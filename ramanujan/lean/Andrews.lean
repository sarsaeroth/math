import NahmC3A1

/-!
# Andrews' `q`-analogues of Bailey's and Gauss's `₂F₁(1/2)` sums, with an arbitrary parameter

In `ℤ⟦X⟧` with the coefficientwise topology. For a power series `t` and `r = X^ρ` put

* `qp t r a d n = ∏_{i<n} (1 + t X^{a+di} + r X^{2(a+di)})`, `iqp t r a d` the infinite product.

If `t = -(b + x/b)` (resp. `t = -(a+b)`, `r = ab`) the factor `1 + t y + r y²` is
`(1 - b y)(1 - x y / b)` (resp. `(1 - a y)(1 - b y)`), so these products cover both real and
complex parameters (e.g. `b = i p`, `t = 0`).

* **(Ba)** (`andrewsBailey`), `x = X^γ`, `c = X^j`, `j, γ > 0`:
  `∑_n qp t x 0 γ n · c^n x^{n(n-1)/2} / ((c;x)_n (x²;x²)_n) = iqp t x j (2γ) / (c;x)_∞`.
  This is Andrews' `q`-analogue of Bailey's sum,
  `∑ (b;x)_n(x/b;x)_n c^n x^{n(n-1)/2}/((c;x)_n(x²;x²)_n) = (cx/b;x²)_∞(bc;x²)_∞/(c;x)_∞`.
* **(Ga)** (`andrewsGauss`), `x = X^γ`, `u = X^s`, `r = X^ρ`, `γ > 0`, `1 + t u + r u² ≠ 0`:
  `∑_n qp t r s γ n · x^{n(n+1)/2} / ((x;x)_n (r u² x;x²)_n)
     = iqp t r (s+γ) (2γ) / ((x;x²)_∞ (r u² x;x²)_∞)`,
  Andrews' `q`-analogue of Gauss's second theorem
  `∑ (a;x)_n(b;x)_n x^{n(n+1)/2}/((x;x)_n(abx;x²)_n) = (ax;x²)_∞(bx;x²)_∞/((x;x²)_∞(abx;x²)_∞)`
  with `a, b` the roots `a + b = -t u`, `ab = r u²`.

Both are proved as in `NahmC3A1`: a parameter (`c ↦ c x²`, resp.
`u ↦ u x²`) is deformed, a telescoping certificate (found with sympy, checked by `ring`) gives a
first-order recursion shared with the product side, and the uniqueness lemma
`eq_zero_of_eq_mul_succ` concludes.
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

/-! ### Quadratic `q`-Pochhammer products -/

/-- `qf t r e = t X^e + r X^{2e}`. -/
noncomputable def qf (t r : ℤ⟦X⟧) (e : ℕ) : ℤ⟦X⟧ := t * X ^ e + r * X ^ (2 * e)

/-- `qp t r a d n = ∏_{i<n} (1 + t X^{a+di} + r X^{2(a+di)})`. -/
noncomputable def qp (t r : ℤ⟦X⟧) (a d n : ℕ) : ℤ⟦X⟧ := ∏ i ∈ range n, (1 + qf t r (a + d * i))

/-- `iqp t r a d = ∏'_{i ≥ 0} (1 + t X^{a+di} + r X^{2(a+di)})`. -/
noncomputable def iqp (t r : ℤ⟦X⟧) (a d : ℕ) : ℤ⟦X⟧ := ∏' i, (1 + qf t r (a + d * i))

@[simp] lemma qp_zero (t r : ℤ⟦X⟧) (a d : ℕ) : qp t r a d 0 = 1 := by simp [qp]

lemma qp_succ (t r : ℤ⟦X⟧) (a d n : ℕ) :
    qp t r a d (n + 1) = qp t r a d n * (1 + qf t r (a + d * n)) :=
  prod_range_succ _ _

lemma qp_succ' (t r : ℤ⟦X⟧) (a d n : ℕ) :
    qp t r a d (n + 1) = (1 + qf t r a) * qp t r (a + d) d n := by
  unfold qp
  rw [prod_range_succ']
  simp only [mul_zero, add_zero]
  rw [mul_comm]
  congr 1
  exact prod_congr rfl fun i _ ↦ by ring_nf

lemma qf_dvd (t r : ℤ⟦X⟧) {a e : ℕ} (h : a ≤ e) : (X : ℤ⟦X⟧) ^ a ∣ qf t r e :=
  dvd_trans (pow_dvd_pow _ h) ⟨t + r * X ^ e, by unfold qf; ring⟩

lemma qp_sub_one_dvd (t r : ℤ⟦X⟧) (a d n : ℕ) : (X : ℤ⟦X⟧) ^ a ∣ qp t r a d n - 1 := by
  apply prod_sub_one_dvd
  intro j _
  rw [add_sub_cancel_left]
  exact qf_dvd t r (by omega)

lemma multipliable_iqp (t r : ℤ⟦X⟧) (a : ℕ) {d : ℕ} (hd : 0 < d) :
    Multipliable fun i ↦ (1 + qf t r (a + d * i)) := by
  apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro N
  filter_upwards [eventually_ge_atTop (N + 1)] with i hi
  have hi' : i ≤ d * i := Nat.le_mul_of_pos_left i hd
  have : ((N + 1 : ℕ) : ℕ∞) ≤ (qf t r (a + d * i)).order :=
    nat_le_order _ _ (fun m hm ↦ X_pow_dvd_iff.mp (qf_dvd t r (a := N + 1) (by omega)) m hm)
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self N)) this

lemma iqp_eq_mul (t r : ℤ⟦X⟧) (a : ℕ) {d : ℕ} (hd : 0 < d) :
    iqp t r a d = (1 + qf t r a) * iqp t r (a + d) d := by
  unfold iqp
  have h : ∀ i, a + d * (i + 1) = (a + d) + d * i := fun i ↦ by ring
  rw [tprod_eq_zero_mul']
  · simp only [h, mul_zero, add_zero]
  · simp only [h]
    exact multipliable_iqp t r (a + d) hd

lemma iqp_sub_one_dvd (t r : ℤ⟦X⟧) (a : ℕ) {d : ℕ} (hd : 0 < d) :
    (X : ℤ⟦X⟧) ^ a ∣ iqp t r a d - 1 := by
  rw [X_pow_dvd_iff]
  intro m hm
  have ht := (multipliable_iqp t r a hd).hasProd.tendsto_prod_nat
  have hc := ((continuous_coeff ℤ m).tendsto _).comp ht
  rw [nhds_discrete, Filter.tendsto_pure] at hc
  obtain ⟨M, hM⟩ := eventually_atTop.mp hc
  have h1 := hM M le_rfl
  simp only [Function.comp] at h1
  rw [map_sub]
  unfold iqp
  rw [← h1, ← map_sub]
  exact X_pow_dvd_iff.mp (qp_sub_one_dvd t r a d M) m hm

/-- Real parameters: `1 + (X^u + X^v) y + X^{u+v} y² = (1 + X^u y)(1 + X^v y)`. -/
lemma qp_split (u v a d n : ℕ) :
    qp (X ^ u + X ^ v) (X ^ (u + v)) a d n = fp 1 (u + a) d n * fp 1 (v + a) d n := by
  unfold qp fp qf
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by ring

lemma iqp_split (u v a : ℕ) {d : ℕ} (hd : 0 < d) :
    iqp (X ^ u + X ^ v) (X ^ (u + v)) a d = ip 1 (u + a) d * ip 1 (v + a) d := by
  unfold iqp ip
  rw [← (multipliable_ip 1 (u + a) hd).tprod_mul (multipliable_ip 1 (v + a) hd)]
  congr 1
  funext i
  unfold qf
  ring

/-- `t = 0`: `1 + X^ρ y²`. -/
lemma qp_zero_left (ρ a d n : ℕ) : qp 0 (X ^ ρ) a d n = fp 1 (ρ + 2 * a) (2 * d) n := by
  unfold qp fp qf
  exact prod_congr rfl fun i _ ↦ by ring

lemma iqp_zero_left (ρ a d : ℕ) : iqp 0 (X ^ ρ) a d = ip 1 (ρ + 2 * a) (2 * d) := by
  unfold iqp ip qf
  congr 1
  funext i
  ring

/-! ### Andrews' `q`-Bailey sum -/

/-- `T_n(c) = qp t x 0 γ n · c^n x^{n(n-1)/2} / ((c;x)_n (x²;x²)_n)` with `x = X^γ`, `c = X^j`. -/
noncomputable def baTerm (t : ℤ⟦X⟧) (γ j n : ℕ) : ℤ⟦X⟧ :=
  qp t (X ^ γ) 0 γ n * X ^ (j * n + γ * tri n) *
    Ring.inverse (fp (-1) j γ n * fp (-1) (2 * γ) (2 * γ) n)

/-- Certificate `R_n = -(1-c)(1-cx)(1-x^{2n}) T_n(c) / (1 - c x^n)`. -/
noncomputable def baCert (t : ℤ⟦X⟧) (γ j n : ℕ) : ℤ⟦X⟧ :=
  -(qp t (X ^ γ) 0 γ n * X ^ (j * n + γ * tri n) * (1 - X ^ j) * (1 - X ^ (j + γ)) *
      (1 - X ^ (2 * γ * n))) *
    Ring.inverse (fp (-1) j γ (n + 1) * fp (-1) (2 * γ) (2 * γ) n)

lemma summable_baTerm (t : ℤ⟦X⟧) {γ : ℕ} (hγ : 0 < γ) (j : ℕ) : Summable (baTerm t γ j) := by
  apply summable_of_dvd
  intro N
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  apply X_pow_dvd_of_eq (qp t (X ^ γ) 0 γ n * X ^ (j * n) *
      Ring.inverse (fp (-1) j γ n * fp (-1) (2 * γ) (2 * γ) n))
    (e := γ * tri n) (by unfold baTerm; ring)
  have := le_tri hn
  have : tri n ≤ γ * tri n := Nat.le_mul_of_pos_left _ hγ
  omega

lemma summable_baCert (t : ℤ⟦X⟧) {γ : ℕ} (hγ : 0 < γ) (j : ℕ) : Summable (baCert t γ j) := by
  apply summable_of_dvd
  intro N
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  apply X_pow_dvd_of_eq (-(qp t (X ^ γ) 0 γ n * X ^ (j * n) * (1 - X ^ j) * (1 - X ^ (j + γ)) *
      (1 - X ^ (2 * γ * n))) * Ring.inverse (fp (-1) j γ (n + 1) * fp (-1) (2 * γ) (2 * γ) n))
    (e := γ * tri n) (by unfold baCert; ring)
  have := le_tri hn
  have : tri n ≤ γ * tri n := Nat.le_mul_of_pos_left _ hγ
  omega

lemma baCert_zero (t : ℤ⟦X⟧) (γ j : ℕ) : baCert t γ j 0 = 0 := by simp [baCert]

lemma baTerm_zero (t : ℤ⟦X⟧) (γ j : ℕ) : baTerm t γ j 0 = 1 := by
  simp [baTerm, Ring.inverse_one]

lemma baTerm_tele (t : ℤ⟦X⟧) {γ j : ℕ} (hγ : 0 < γ) (hj : 0 < j) (n : ℕ) :
    (1 - X ^ j) * (1 - X ^ (j + γ)) * baTerm t γ j n -
        (1 + qf t (X ^ γ) j) * baTerm t γ (j + 2 * γ) n =
      baCert t γ j (n + 1) - baCert t γ j n := by
  set D := fp (-1) j γ (n + 1 + 1) * fp (-1) (2 * γ) (2 * γ) (n + 1) with hD
  have hDu : IsUnit D := (isUnit_fp _ hj _ _).mul (isUnit_fp _ (by omega) _ _)
  have i1 : Ring.inverse (fp (-1) j γ n * fp (-1) (2 * γ) (2 * γ) n) =
      ((1 + -1 * X ^ (j + γ * n)) * (1 + -1 * X ^ (j + γ * (n + 1))) *
        (1 + -1 * X ^ (2 * γ + 2 * γ * n))) * Ring.inverse D := by
    apply inverse_eq_mul_inverse hDu
    rw [hD, fp_succ (-1) j γ (n + 1), fp_succ (-1) j γ n, fp_succ (-1) (2 * γ) (2 * γ) n]
    ring
  have i2 : Ring.inverse (fp (-1) (j + 2 * γ) γ n * fp (-1) (2 * γ) (2 * γ) n) =
      ((1 + -1 * X ^ j) * (1 + -1 * X ^ (j + γ)) * (1 + -1 * X ^ (2 * γ + 2 * γ * n))) *
        Ring.inverse D := by
    apply inverse_eq_mul_inverse hDu
    rw [hD, fp_succ' (-1) j γ (n + 1), fp_succ' (-1) (j + γ) γ n,
      show j + γ + γ = j + 2 * γ by ring, fp_succ (-1) (2 * γ) (2 * γ) n]
    ring
  have i3 : Ring.inverse (fp (-1) j γ (n + 1) * fp (-1) (2 * γ) (2 * γ) n) =
      ((1 + -1 * X ^ (j + γ * (n + 1))) * (1 + -1 * X ^ (2 * γ + 2 * γ * n))) *
        Ring.inverse D := by
    apply inverse_eq_mul_inverse hDu
    rw [hD, fp_succ (-1) j γ (n + 1), fp_succ (-1) (2 * γ) (2 * γ) n]
    ring
  unfold baTerm baCert
  rw [i1, i2, i3, ← hD, qp_succ t (X ^ γ) 0 γ n, tri_succ]
  unfold qf
  ring

lemma baSum_rec (t : ℤ⟦X⟧) {γ j : ℕ} (hγ : 0 < γ) (hj : 0 < j) :
    (1 - X ^ j) * (1 - X ^ (j + γ)) * ∑' n, baTerm t γ j n =
      (1 + qf t (X ^ γ) j) * ∑' n, baTerm t γ (j + 2 * γ) n := by
  have h := tsum_telescope (summable_baCert t hγ j)
  rw [baCert_zero, neg_zero] at h
  simp_rw [← baTerm_tele t hγ hj] at h
  rw [Summable.tsum_sub ((summable_baTerm t hγ j).mul_left _)
      ((summable_baTerm t hγ (j + 2 * γ)).mul_left _),
    (summable_baTerm t hγ j).tsum_mul_left, (summable_baTerm t hγ (j + 2 * γ)).tsum_mul_left] at h
  linear_combination h

lemma baD_rec (t : ℤ⟦X⟧) {γ j : ℕ} (hγ : 0 < γ) (hj : 0 < j) :
    ip (-1) j γ * ∑' n, baTerm t γ j n - iqp t (X ^ γ) j (2 * γ) =
      (1 + qf t (X ^ γ) j) * (ip (-1) (j + 2 * γ) γ * ∑' n, baTerm t γ (j + 2 * γ) n -
        iqp t (X ^ γ) (j + 2 * γ) (2 * γ)) := by
  have h1 : ip (-1) j γ = (1 + -1 * X ^ j) * ((1 + -1 * X ^ (j + γ)) * ip (-1) (j + 2 * γ) γ) := by
    rw [ip_eq_mul (-1) j hγ, ip_eq_mul (-1) (j + γ) hγ, show j + γ + γ = j + 2 * γ by ring]
  have h2 := iqp_eq_mul t (X ^ γ) j (d := 2 * γ) (by omega)
  have hr := baSum_rec t hγ hj
  linear_combination (∑' n, baTerm t γ j n) * h1 + ip (-1) (j + 2 * γ) γ * hr - h2

lemma baD_dvd (t : ℤ⟦X⟧) {γ : ℕ} (hγ : 0 < γ) (j : ℕ) :
    (X : ℤ⟦X⟧) ^ j ∣ ip (-1) j γ * ∑' n, baTerm t γ j n - iqp t (X ^ γ) j (2 * γ) := by
  have h1 := ip_sub_one_dvd (-1) j hγ
  have h2 : (X : ℤ⟦X⟧) ^ j ∣ ∑' n, baTerm t γ j n - 1 := by
    have := X_pow_dvd_tsum_sub_zero (summable_baTerm t hγ j) (N := j) (fun n ↦ by
      apply X_pow_dvd_of_eq (qp t (X ^ γ) 0 γ (n + 1) * X ^ (j * n + γ * tri (n + 1)) *
        Ring.inverse (fp (-1) j γ (n + 1) * fp (-1) (2 * γ) (2 * γ) (n + 1))) (e := j)
        (by unfold baTerm; ring) le_rfl)
    rwa [baTerm_zero] at this
  have h3 := iqp_sub_one_dvd t (X ^ γ) j (d := 2 * γ) (by omega)
  have : ip (-1) j γ * ∑' n, baTerm t γ j n - iqp t (X ^ γ) j (2 * γ) =
      (ip (-1) j γ - 1) * ∑' n, baTerm t γ j n + (∑' n, baTerm t γ j n - 1) -
        (iqp t (X ^ γ) j (2 * γ) - 1) := by ring
  rw [this]
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_left h1 _) h2) h3

/-- **Andrews' `q`-Bailey sum** (multiplied out), `x = X^γ`, `c = X^j`:
`(∑_n qp t x 0 γ n · c^n x^{n(n-1)/2}/((c;x)_n(x²;x²)_n)) · (c;x)_∞ = iqp t x j (2γ)`. -/
theorem andrewsBailey_mul (t : ℤ⟦X⟧) {γ j : ℕ} (hγ : 0 < γ) (hj : 0 < j) :
    (∑' n, baTerm t γ j n) * ip (-1) j γ = iqp t (X ^ γ) j (2 * γ) := by
  set D : ℕ → ℤ⟦X⟧ := fun i ↦ ip (-1) (j + 2 * γ * i) γ * ∑' n, baTerm t γ (j + 2 * γ * i) n -
    iqp t (X ^ γ) (j + 2 * γ * i) (2 * γ) with hD
  have hrec : ∀ i, D i = (1 + qf t (X ^ γ) (j + 2 * γ * i)) * D (i + 1) := by
    intro i
    simp only [hD]
    rw [show j + 2 * γ * (i + 1) = j + 2 * γ * i + 2 * γ by ring]
    exact baD_rec t hγ (by omega)
  have hdvd : ∀ i, (X : ℤ⟦X⟧) ^ i ∣ D i := fun i ↦ by
    have : i ≤ 2 * γ * i := by
      have := Nat.le_mul_of_pos_left i (show 0 < 2 * γ by omega); omega
    exact dvd_trans (pow_dvd_pow _ (by omega)) (baD_dvd t hγ (j + 2 * γ * i))
  have := eq_zero_of_eq_mul_succ hrec hdvd
  simp only [hD, mul_zero, add_zero, sub_eq_zero] at this
  rw [mul_comm]
  exact this

/-- **Andrews' `q`-Bailey sum** as a `HasSum`. -/
theorem andrewsBailey (t : ℤ⟦X⟧) {γ j : ℕ} (hγ : 0 < γ) (hj : 0 < j) :
    HasSum (baTerm t γ j) (iqp t (X ^ γ) j (2 * γ) * Ring.inverse (ip (-1) j γ)) := by
  rw [← andrewsBailey_mul t hγ hj, mul_assoc, Ring.mul_inverse_cancel _ (isUnit_ip _ hj hγ),
    mul_one]
  exact (summable_baTerm t hγ j).hasSum

/-! ### Andrews' `q`-Gauss sum -/

/-- `G_n(u) = qp t r s γ n · x^{n(n+1)/2} / ((x;x)_n (r u² x; x²)_n)`, `x = X^γ`, `u = X^s`,
`r = X^ρ`. -/
noncomputable def gaTerm (t : ℤ⟦X⟧) (ρ γ s n : ℕ) : ℤ⟦X⟧ :=
  qp t (X ^ ρ) s γ n * X ^ (γ * tri (n + 1)) *
    Ring.inverse (fp (-1) γ γ n * fp (-1) (ρ + 2 * s + γ) (2 * γ) n)

/-- Certificate: `R_n = G_n · u (1 - xⁿ)(1 - r u² x)(1 - r u² x³)
  (r² u³ x^{2n+1} - r u (1+x) xⁿ - r u - t) / (1 - r u² x^{2n+1})`. -/
noncomputable def gaCert (t : ℤ⟦X⟧) (ρ γ s n : ℕ) : ℤ⟦X⟧ :=
  qp t (X ^ ρ) s γ n * X ^ (γ * tri (n + 1)) *
    (X ^ s * (1 - X ^ (γ * n)) * (1 - X ^ (ρ + 2 * s + γ)) * (1 - X ^ (ρ + 2 * s + γ + 2 * γ)) *
      (X ^ (2 * ρ + 3 * s + γ + 2 * γ * n) - X ^ (ρ + s) * (1 + X ^ γ) * X ^ (γ * n) -
        X ^ (ρ + s) - t)) *
    Ring.inverse (fp (-1) γ γ n * fp (-1) (ρ + 2 * s + γ) (2 * γ) (n + 1))

lemma summable_gaTerm (t : ℤ⟦X⟧) (ρ : ℕ) {γ : ℕ} (hγ : 0 < γ) (s : ℕ) :
    Summable (gaTerm t ρ γ s) := by
  apply summable_of_dvd
  intro N
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  apply X_pow_dvd_of_eq (qp t (X ^ ρ) s γ n *
      Ring.inverse (fp (-1) γ γ n * fp (-1) (ρ + 2 * s + γ) (2 * γ) n))
    (e := γ * tri (n + 1)) (by unfold gaTerm; ring)
  have := le_tri (show N + 1 ≤ n + 1 by omega)
  have : tri (n + 1) ≤ γ * tri (n + 1) := Nat.le_mul_of_pos_left _ hγ
  omega

lemma summable_gaCert (t : ℤ⟦X⟧) (ρ : ℕ) {γ : ℕ} (hγ : 0 < γ) (s : ℕ) :
    Summable (gaCert t ρ γ s) := by
  apply summable_of_dvd
  intro N
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  apply X_pow_dvd_of_eq (qp t (X ^ ρ) s γ n *
    (X ^ s * (1 - X ^ (γ * n)) * (1 - X ^ (ρ + 2 * s + γ)) * (1 - X ^ (ρ + 2 * s + γ + 2 * γ)) *
      (X ^ (2 * ρ + 3 * s + γ + 2 * γ * n) - X ^ (ρ + s) * (1 + X ^ γ) * X ^ (γ * n) -
        X ^ (ρ + s) - t)) *
    Ring.inverse (fp (-1) γ γ n * fp (-1) (ρ + 2 * s + γ) (2 * γ) (n + 1)))
    (e := γ * tri (n + 1)) (by unfold gaCert; ring)
  have := le_tri (show N + 1 ≤ n + 1 by omega)
  have : tri (n + 1) ≤ γ * tri (n + 1) := Nat.le_mul_of_pos_left _ hγ
  omega

lemma gaCert_zero (t : ℤ⟦X⟧) (ρ γ s : ℕ) : gaCert t ρ γ s 0 = 0 := by simp [gaCert]

lemma gaTerm_tele (t : ℤ⟦X⟧) (ρ : ℕ) {γ : ℕ} (hγ : 0 < γ) (s n : ℕ) :
    (1 + qf t (X ^ ρ) s) * ((1 - X ^ (ρ + 2 * s + γ)) * (1 - X ^ (ρ + 2 * s + γ + 2 * γ)) *
        gaTerm t ρ γ s n - (1 + qf t (X ^ ρ) (s + γ)) * gaTerm t ρ γ (s + 2 * γ) n) =
      gaCert t ρ γ s (n + 1) - gaCert t ρ γ s n := by
  set e := ρ + 2 * s + γ with he
  have he' : ρ + 2 * (s + 2 * γ) + γ = e + 2 * γ + 2 * γ := by rw [he]; ring
  set D := fp (-1) γ γ (n + 1) * fp (-1) e (2 * γ) (n + 1 + 1) with hD
  have hDu : IsUnit D := (isUnit_fp _ hγ _ _).mul (isUnit_fp _ (by omega) _ _)
  have i1 : Ring.inverse (fp (-1) γ γ n * fp (-1) e (2 * γ) n) =
      ((1 + -1 * X ^ (γ + γ * n)) * (1 + -1 * X ^ (e + 2 * γ * n)) *
        (1 + -1 * X ^ (e + 2 * γ * (n + 1)))) * Ring.inverse D := by
    apply inverse_eq_mul_inverse hDu
    rw [hD, fp_succ (-1) γ γ n, fp_succ (-1) e (2 * γ) (n + 1), fp_succ (-1) e (2 * γ) n]
    ring
  have i2 : Ring.inverse (fp (-1) γ γ n * fp (-1) (ρ + 2 * (s + 2 * γ) + γ) (2 * γ) n) =
      ((1 + -1 * X ^ (γ + γ * n)) * (1 + -1 * X ^ e) * (1 + -1 * X ^ (e + 2 * γ))) *
        Ring.inverse D := by
    apply inverse_eq_mul_inverse hDu
    rw [hD, he', fp_succ (-1) γ γ n, fp_succ' (-1) e (2 * γ) (n + 1),
      fp_succ' (-1) (e + 2 * γ) (2 * γ) n]
    ring
  have i3 : Ring.inverse (fp (-1) γ γ n * fp (-1) e (2 * γ) (n + 1)) =
      ((1 + -1 * X ^ (γ + γ * n)) * (1 + -1 * X ^ (e + 2 * γ * (n + 1)))) * Ring.inverse D := by
    apply inverse_eq_mul_inverse hDu
    rw [hD, fp_succ (-1) γ γ n, fp_succ (-1) e (2 * γ) (n + 1)]
    ring
  have hnum : (1 + qf t (X ^ ρ) s) * (1 + qf t (X ^ ρ) (s + γ)) * qp t (X ^ ρ) (s + 2 * γ) γ n =
      qp t (X ^ ρ) s γ n * (1 + qf t (X ^ ρ) (s + γ * n)) *
        (1 + qf t (X ^ ρ) (s + γ * (n + 1))) := by
    have e1 := qp_succ' t (X ^ ρ) s γ (n + 1)
    have e2 := qp_succ' t (X ^ ρ) (s + γ) γ n
    have e3 := qp_succ t (X ^ ρ) s γ (n + 1)
    have e4 := qp_succ t (X ^ ρ) s γ n
    rw [show s + γ + γ = s + 2 * γ by ring] at e2
    rw [e2] at e1
    rw [e4] at e3
    linear_combination e3 - e1
  unfold gaTerm gaCert
  rw [← he, i1, i2, i3, ← hD, qp_succ t (X ^ ρ) s γ n, tri_succ (n + 1)]
  unfold qf at hnum ⊢
  linear_combination (-(X ^ (γ * tri (n + 1)) * ((1 + -1 * X ^ (γ + γ * n)) *
    (1 + -1 * X ^ e) * (1 + -1 * X ^ (e + 2 * γ))) * Ring.inverse D)) * hnum

lemma one_add_qf_ne_zero (t : ℤ⟦X⟧) (ρ : ℕ) {s : ℕ} (hs : 0 < s) : (1 + qf t (X ^ ρ) s) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  unfold qf at this
  simp [zero_pow (show s ≠ 0 by omega), zero_pow (show 2 * s ≠ 0 by omega)] at this

lemma gaSum_rec (t : ℤ⟦X⟧) (ρ : ℕ) {γ : ℕ} (hγ : 0 < γ) (s : ℕ) (hg : 1 + qf t (X ^ ρ) s ≠ 0) :
    (1 - X ^ (ρ + 2 * s + γ)) * (1 - X ^ (ρ + 2 * s + γ + 2 * γ)) * ∑' n, gaTerm t ρ γ s n =
      (1 + qf t (X ^ ρ) (s + γ)) * ∑' n, gaTerm t ρ γ (s + 2 * γ) n := by
  have h := tsum_telescope (summable_gaCert t ρ hγ s)
  rw [gaCert_zero, neg_zero] at h
  simp_rw [← gaTerm_tele t ρ hγ s] at h
  rw [(((summable_gaTerm t ρ hγ s).mul_left _).sub
      ((summable_gaTerm t ρ hγ (s + 2 * γ)).mul_left _)).tsum_mul_left,
    Summable.tsum_sub ((summable_gaTerm t ρ hγ s).mul_left _)
      ((summable_gaTerm t ρ hγ (s + 2 * γ)).mul_left _),
    (summable_gaTerm t ρ hγ s).tsum_mul_left, (summable_gaTerm t ρ hγ (s + 2 * γ)).tsum_mul_left]
    at h
  apply mul_left_cancel₀ hg
  linear_combination h

lemma gaD_rec (t : ℤ⟦X⟧) (ρ : ℕ) {γ : ℕ} (hγ : 0 < γ) (s : ℕ) (hg : 1 + qf t (X ^ ρ) s ≠ 0) :
    (∑' n, gaTerm t ρ γ s n) * ip (-1) γ (2 * γ) * ip (-1) (ρ + 2 * s + γ) (2 * γ) -
        iqp t (X ^ ρ) (s + γ) (2 * γ) =
      (1 + qf t (X ^ ρ) (s + γ)) * ((∑' n, gaTerm t ρ γ (s + 2 * γ) n) * ip (-1) γ (2 * γ) *
        ip (-1) (ρ + 2 * (s + 2 * γ) + γ) (2 * γ) - iqp t (X ^ ρ) (s + 2 * γ + γ) (2 * γ)) := by
  have h1 : ip (-1) (ρ + 2 * s + γ) (2 * γ) = (1 + -1 * X ^ (ρ + 2 * s + γ)) *
      ((1 + -1 * X ^ (ρ + 2 * s + γ + 2 * γ)) * ip (-1) (ρ + 2 * (s + 2 * γ) + γ) (2 * γ)) := by
    rw [ip_eq_mul (-1) (ρ + 2 * s + γ) (d := 2 * γ) (by omega),
      ip_eq_mul (-1) (ρ + 2 * s + γ + 2 * γ) (d := 2 * γ) (by omega),
      show ρ + 2 * s + γ + 2 * γ + 2 * γ = ρ + 2 * (s + 2 * γ) + γ by ring]
  have h2 : iqp t (X ^ ρ) (s + γ) (2 * γ) =
      (1 + qf t (X ^ ρ) (s + γ)) * iqp t (X ^ ρ) (s + 2 * γ + γ) (2 * γ) := by
    rw [iqp_eq_mul t (X ^ ρ) (s + γ) (d := 2 * γ) (by omega),
      show s + γ + 2 * γ = s + 2 * γ + γ by ring]
  have hr := gaSum_rec t ρ hγ s hg
  linear_combination ((∑' n, gaTerm t ρ γ s n) * ip (-1) γ (2 * γ)) * h1 +
    (ip (-1) γ (2 * γ) * ip (-1) (ρ + 2 * (s + 2 * γ) + γ) (2 * γ)) * hr - h2

lemma gaTerm_sub_euler_dvd (t : ℤ⟦X⟧) (ρ : ℕ) {γ : ℕ} (hγ : 0 < γ) (s n : ℕ) :
    (X : ℤ⟦X⟧) ^ s ∣ gaTerm t ρ γ s n - X ^ (γ * n + γ * tri n) * Ring.inverse (fp (-1) γ γ n) := by
  set V := fp (-1) (ρ + 2 * s + γ) (2 * γ) n
  have hV : V * Ring.inverse V = 1 := Ring.mul_inverse_cancel _ (isUnit_fp _ (by omega) _ _)
  have key : gaTerm t ρ γ s n - X ^ (γ * n + γ * tri n) * Ring.inverse (fp (-1) γ γ n) =
      X ^ (γ * n + γ * tri n) * Ring.inverse (fp (-1) γ γ n) * Ring.inverse V *
        ((qp t (X ^ ρ) s γ n - 1) - (V - 1)) := by
    unfold gaTerm
    rw [Ring.mul_inverse_rev, tri_succ]
    linear_combination (X ^ (γ * n + γ * tri n) * Ring.inverse (fp (-1) γ γ n)) * hV
  rw [key]
  apply dvd_mul_of_dvd_right
  exact dvd_sub (qp_sub_one_dvd _ _ _ _ _)
    (dvd_trans (pow_dvd_pow _ (by omega)) (fp_sub_one_dvd _ _ _ _))

lemma gaD_dvd (t : ℤ⟦X⟧) (ρ : ℕ) {γ : ℕ} (hγ : 0 < γ) (s : ℕ) :
    (X : ℤ⟦X⟧) ^ s ∣ (∑' n, gaTerm t ρ γ s n) * ip (-1) γ (2 * γ) *
      ip (-1) (ρ + 2 * s + γ) (2 * γ) - iqp t (X ^ ρ) (s + γ) (2 * γ) := by
  have he := euler γ (b := γ) hγ
  have hF : (X : ℤ⟦X⟧) ^ s ∣ ∑' n, gaTerm t ρ γ s n - ip 1 γ γ := by
    rw [← he.tsum_eq, ← (summable_gaTerm t ρ hγ s).tsum_sub he.summable]
    apply X_pow_dvd_tsum ((summable_gaTerm t ρ hγ s).sub he.summable)
    intro n
    exact gaTerm_sub_euler_dvd t ρ hγ s n
  have hB : (X : ℤ⟦X⟧) ^ s ∣ ip (-1) (ρ + 2 * s + γ) (2 * γ) - 1 :=
    dvd_trans (pow_dvd_pow _ (by omega)) (ip_sub_one_dvd (-1) _ (d := 2 * γ) (by omega))
  have hC : (X : ℤ⟦X⟧) ^ s ∣ iqp t (X ^ ρ) (s + γ) (2 * γ) - 1 :=
    dvd_trans (pow_dvd_pow _ (by omega)) (iqp_sub_one_dvd t _ _ (d := 2 * γ) (by omega))
  have hP : ip 1 γ γ * ip (-1) γ (2 * γ) = 1 := ip_one_mul_ip_neg_one hγ
  have : (∑' n, gaTerm t ρ γ s n) * ip (-1) γ (2 * γ) * ip (-1) (ρ + 2 * s + γ) (2 * γ) -
      iqp t (X ^ ρ) (s + γ) (2 * γ) =
      (∑' n, gaTerm t ρ γ s n - ip 1 γ γ) * (ip (-1) γ (2 * γ) * ip (-1) (ρ + 2 * s + γ) (2 * γ)) +
        ip 1 γ γ * ip (-1) γ (2 * γ) * (ip (-1) (ρ + 2 * s + γ) (2 * γ) - 1) -
          (iqp t (X ^ ρ) (s + γ) (2 * γ) - 1) := by
    linear_combination hP
  rw [this]
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hF _) (dvd_mul_of_dvd_right hB _)) hC

/-- **Andrews' `q`-Gauss sum** (multiplied out), `x = X^γ`, `u = X^s`, `r = X^ρ`:
`(∑_n qp t r s γ n · x^{n(n+1)/2}/((x;x)_n(r u² x;x²)_n)) · (x;x²)_∞ (r u² x;x²)_∞
  = iqp t r (s+γ) (2γ)`, provided `1 + t u + r u² ≠ 0` (automatic if `s > 0`). -/
theorem andrewsGauss_mul (t : ℤ⟦X⟧) (ρ : ℕ) {γ : ℕ} (hγ : 0 < γ) (s : ℕ)
    (hg : 1 + qf t (X ^ ρ) s ≠ 0) :
    (∑' n, gaTerm t ρ γ s n) * ip (-1) γ (2 * γ) * ip (-1) (ρ + 2 * s + γ) (2 * γ) =
      iqp t (X ^ ρ) (s + γ) (2 * γ) := by
  set D : ℕ → ℤ⟦X⟧ := fun i ↦ (∑' n, gaTerm t ρ γ (s + 2 * γ * i) n) * ip (-1) γ (2 * γ) *
    ip (-1) (ρ + 2 * (s + 2 * γ * i) + γ) (2 * γ) - iqp t (X ^ ρ) (s + 2 * γ * i + γ) (2 * γ)
    with hD
  have hrec : ∀ i, D i = (1 + qf t (X ^ ρ) (s + 2 * γ * i + γ)) * D (i + 1) := by
    intro i
    have hg' : 1 + qf t (X ^ ρ) (s + 2 * γ * i) ≠ 0 := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; simpa using hg
      · exact one_add_qf_ne_zero t ρ (by positivity)
    simp only [hD]
    rw [show s + 2 * γ * (i + 1) = s + 2 * γ * i + 2 * γ by ring]
    exact gaD_rec t ρ hγ _ hg'
  have hdvd : ∀ i, (X : ℤ⟦X⟧) ^ i ∣ D i := fun i ↦ by
    have : i ≤ 2 * γ * i := by
      have := Nat.le_mul_of_pos_left i (show 0 < 2 * γ by omega); omega
    exact dvd_trans (pow_dvd_pow _ (by omega)) (gaD_dvd t ρ hγ (s + 2 * γ * i))
  have := eq_zero_of_eq_mul_succ hrec hdvd
  simpa only [hD, mul_zero, add_zero, sub_eq_zero] using this

/-- **Andrews' `q`-Gauss sum** as a `HasSum`. -/
theorem andrewsGauss (t : ℤ⟦X⟧) (ρ : ℕ) {γ : ℕ} (hγ : 0 < γ) (s : ℕ)
    (hg : 1 + qf t (X ^ ρ) s ≠ 0) :
    HasSum (gaTerm t ρ γ s) (iqp t (X ^ ρ) (s + γ) (2 * γ) *
      Ring.inverse (ip (-1) γ (2 * γ) * ip (-1) (ρ + 2 * s + γ) (2 * γ))) := by
  rw [← andrewsGauss_mul t ρ hγ s hg, mul_assoc (∑' n, gaTerm t ρ γ s n), mul_assoc,
    Ring.mul_inverse_cancel _ ((isUnit_ip _ hγ (by omega)).mul (isUnit_ip _ (by omega) (by omega))),
    mul_one]
  exact (summable_gaTerm t ρ hγ s).hasSum

end QSeries
end Ramanujan
