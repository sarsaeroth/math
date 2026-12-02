import Jacobi

/-!
# Euler's identity and shifted Euler products

Everything lives in `ℤ⟦X⟧` with the coefficientwise (`WithPiTopology`) topology.

* `fp ε a d n = ∏_{i<n} (1 + ε X^{a+d i})` and `ip ε a d = ∏'_{i} (1 + ε X^{a+d i})`; with
  `ε = 1` these are `(-X^a; X^d)_n` and `(-X^a; X^d)_∞`, with `ε = -1` they are `(X^a; X^d)_n`
  and `(X^a; X^d)_∞`.
* A small toolkit for `X`-adic approximation: `X^N ∣ ∑' t - ∑_{n<M} t n`,
  `X^{a + d M} ∣ ip ε a d - fp ε a d M`, and a uniqueness principle
  `eq_zero_of_eq_mul_succ` (if `D i = U i * D (i+1)` and `X^i ∣ D i` then `D 0 = 0`).
* **Euler's identity** (`euler`): for `b > 0`,
  `∑_n X^{a n + b n(n-1)/2} / (X^b; X^b)_n = (-X^a; X^b)_∞`.
  Proof: both sides `G a` satisfy `G a = (1 + X^a) G (a + b)` and `G a ≡ 1 (mod X^a)`.
* **Euler's partition identity** (`ip_one_mul_ip_neg_one`): `(-X^a;X^a)_∞ (X^a;X^{2a})_∞ = 1`.
* **Shifted Euler sums** (`shiftedEuler`): for `σ ∈ {0,1}`, `d > 0`, `k ∈ ℕ`,
  `∑_n X^{d (n-k)(n-k-σ)} / (X^{2d}; X^{2d})_n = (-X^{d(1+σ)}; X^{2d})_k (-X^{d(1-σ)}; X^{2d})_∞`.
  These are the identities `(-X^{d(1-2k)}; X^{2d})_∞ = X^{-dk²} (-X^d;X^{2d})_k (-X^d;X^{2d})_∞`
  and `(-X^{-2dk}; X^{2d})_∞ = 2 X^{-dk(k+1)} (-X^{2d};X^{2d})_k (-X^{2d};X^{2d})_∞`, multiplied
  out so that only nonnegative powers occur.
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

/-! ### `X`-adic toolkit -/

lemma eq_of_forall_X_pow_dvd {f g : ℤ⟦X⟧} (h : ∀ N, (X : ℤ⟦X⟧) ^ N ∣ f - g) : f = g := by
  ext m
  have := X_pow_dvd_iff.mp (h (m + 1)) m (by omega)
  rwa [map_sub, sub_eq_zero] at this

/-- Uniqueness principle: a sequence with `D i = U i * D (i+1)` and `X^i ∣ D i` vanishes at `0`. -/
lemma eq_zero_of_eq_mul_succ {D U : ℕ → ℤ⟦X⟧} (h : ∀ i, D i = U i * D (i + 1))
    (hd : ∀ i, (X : ℤ⟦X⟧) ^ i ∣ D i) : D 0 = 0 := by
  have key : ∀ k i, (X : ℤ⟦X⟧) ^ (i + k) ∣ D i := by
    intro k
    induction k with
    | zero => intro i; simpa using hd i
    | succ k ih =>
      intro i
      rw [h i]
      have := ih (i + 1)
      rw [show i + 1 + k = i + (k + 1) by ring] at this
      exact dvd_mul_of_dvd_right this _
  apply eq_of_forall_X_pow_dvd
  intro N
  simpa using key N 0

lemma summable_of_dvd {t : ℕ → ℤ⟦X⟧} (h : ∀ N, ∀ᶠ n in atTop, (X : ℤ⟦X⟧) ^ N ∣ t n) :
    Summable t := by
  apply summable_of_tendsto_order_atTop_nhds_top
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro N
  filter_upwards [h (N + 1)] with n hn
  have : ((N + 1 : ℕ) : ℕ∞) ≤ (t n).order :=
    nat_le_order _ _ (fun i hi ↦ X_pow_dvd_iff.mp hn i hi)
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self N)) this

lemma X_pow_dvd_tsum {ι : Type*} {t : ι → ℤ⟦X⟧} {N : ℕ} (hs : Summable t)
    (h : ∀ i, (X : ℤ⟦X⟧) ^ N ∣ t i) : (X : ℤ⟦X⟧) ^ N ∣ ∑' i, t i := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [hs.map_tsum (coeff m) (continuous_coeff ℤ m)]
  simp [X_pow_dvd_iff.mp (h _) m hm]

lemma X_pow_dvd_tsum_sub_sum {t : ℕ → ℤ⟦X⟧} (hs : Summable t) {N M : ℕ}
    (h : ∀ n, M ≤ n → (X : ℤ⟦X⟧) ^ N ∣ t n) :
    (X : ℤ⟦X⟧) ^ N ∣ ∑' n, t n - ∑ n ∈ range M, t n := by
  rw [← hs.sum_add_tsum_nat_add M, add_sub_cancel_left]
  exact X_pow_dvd_tsum ((summable_nat_add_iff M).mpr hs) (fun n ↦ h _ (by omega))

/-- `X^N ∣ ∑' t - t 0` when all later terms are divisible by `X^N`. -/
lemma X_pow_dvd_tsum_sub_zero {t : ℕ → ℤ⟦X⟧} (hs : Summable t) {N : ℕ}
    (h : ∀ n, (X : ℤ⟦X⟧) ^ N ∣ t (n + 1)) : (X : ℤ⟦X⟧) ^ N ∣ ∑' n, t n - t 0 := by
  have := X_pow_dvd_tsum_sub_sum hs (M := 1) (N := N) (fun n hn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact h m)
  simpa using this

/-- Inverse of a factor of a unit product. -/
lemma inverse_eq_mul_inverse {D U E : ℤ⟦X⟧} (hD : IsUnit D) (h : D = U * E) :
    Ring.inverse U = E * Ring.inverse D := by
  have hU : IsUnit U := isUnit_of_mul_isUnit_left (h ▸ hD)
  calc Ring.inverse U = Ring.inverse U * (D * Ring.inverse D) := by
        rw [Ring.mul_inverse_cancel D hD, mul_one]
    _ = (Ring.inverse U * U) * E * Ring.inverse D := by rw [h]; ring
    _ = E * Ring.inverse D := by rw [Ring.inverse_mul_cancel U hU, one_mul]

/-! ### Finite and infinite products -/

/-- `fp ε a d n = ∏_{i<n} (1 + ε X^{a + d i})`. -/
noncomputable def fp (ε : ℤ⟦X⟧) (a d n : ℕ) : ℤ⟦X⟧ := ∏ i ∈ range n, (1 + ε * X ^ (a + d * i))

/-- `ip ε a d = ∏'_{i ≥ 0} (1 + ε X^{a + d i})`. -/
noncomputable def ip (ε : ℤ⟦X⟧) (a d : ℕ) : ℤ⟦X⟧ := ∏' i, (1 + ε * X ^ (a + d * i))

@[simp] lemma fp_zero (ε : ℤ⟦X⟧) (a d : ℕ) : fp ε a d 0 = 1 := by simp [fp]

lemma fp_succ (ε : ℤ⟦X⟧) (a d n : ℕ) : fp ε a d (n + 1) = fp ε a d n * (1 + ε * X ^ (a + d * n)) :=
  prod_range_succ _ _

lemma fp_succ' (ε : ℤ⟦X⟧) (a d n : ℕ) : fp ε a d (n + 1) = (1 + ε * X ^ a) * fp ε (a + d) d n := by
  unfold fp
  rw [prod_range_succ']
  simp only [mul_zero, add_zero]
  rw [mul_comm]
  congr 1
  exact prod_congr rfl fun i _ ↦ by ring_nf

lemma fp_add (ε : ℤ⟦X⟧) (a d m n : ℕ) : fp ε a d (m + n) = fp ε a d m * fp ε (a + d * m) d n := by
  unfold fp
  rw [prod_range_add]
  congr 1
  exact prod_congr rfl fun i _ ↦ by ring_nf

lemma fp_sub_one_dvd (ε : ℤ⟦X⟧) (a d n : ℕ) : (X : ℤ⟦X⟧) ^ a ∣ fp ε a d n - 1 := by
  apply prod_sub_one_dvd
  intro j _
  exact ⟨ε * X ^ (d * j), by ring⟩

lemma constantCoeff_fp (ε : ℤ⟦X⟧) {a : ℕ} (ha : 0 < a) (d n : ℕ) :
    constantCoeff (fp ε a d n) = 1 := by
  unfold fp
  rw [map_prod]
  apply prod_eq_one
  intro i _
  rw [map_add, map_one, map_mul, map_pow, constantCoeff_X, zero_pow (by omega), mul_zero,
    add_zero]

lemma isUnit_fp (ε : ℤ⟦X⟧) {a : ℕ} (ha : 0 < a) (d n : ℕ) : IsUnit (fp ε a d n) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_fp ε ha]
  exact isUnit_one

lemma multipliable_ip (ε : ℤ⟦X⟧) (a : ℕ) {d : ℕ} (hd : 0 < d) :
    Multipliable fun i ↦ (1 + ε * X ^ (a + d * i) : ℤ⟦X⟧) := by
  apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro N
  filter_upwards [eventually_ge_atTop (N + 1)] with i hi
  have : ((a + d * i : ℕ) : ℕ∞) ≤ (ε * X ^ (a + d * i)).order :=
    nat_le_order _ _ (fun m hm ↦ by rw [coeff_mul_X_pow', ite_eq_right_iff]; intro h; omega)
  have hi' : i ≤ d * i := Nat.le_mul_of_pos_left i hd
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) this

lemma ip_eq_mul (ε : ℤ⟦X⟧) (a : ℕ) {d : ℕ} (hd : 0 < d) :
    ip ε a d = (1 + ε * X ^ a) * ip ε (a + d) d := by
  unfold ip
  have h : ∀ i, a + d * (i + 1) = (a + d) + d * i := fun i ↦ by ring
  rw [tprod_eq_zero_mul']
  · simp only [h, mul_zero, add_zero]
  · simp only [h]
    exact multipliable_ip ε (a + d) hd

lemma ip_eq_fp_mul (ε : ℤ⟦X⟧) (a : ℕ) {d : ℕ} (hd : 0 < d) (M : ℕ) :
    ip ε a d = fp ε a d M * ip ε (a + d * M) d := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [ih, ip_eq_mul ε (a + d * M) hd, fp_succ, show a + d * M + d = a + d * (M + 1) by ring]
    ring

lemma ip_sub_one_dvd (ε : ℤ⟦X⟧) (a : ℕ) {d : ℕ} (hd : 0 < d) :
    (X : ℤ⟦X⟧) ^ a ∣ ip ε a d - 1 := by
  rw [X_pow_dvd_iff]
  intro m hm
  have ht := (multipliable_ip ε a hd).hasProd.tendsto_prod_nat
  have hc := ((continuous_coeff ℤ m).tendsto _).comp ht
  rw [nhds_discrete, Filter.tendsto_pure] at hc
  obtain ⟨M, hM⟩ := eventually_atTop.mp hc
  have h1 := hM M le_rfl
  simp only [Function.comp] at h1
  rw [map_sub]
  unfold ip
  rw [← h1, ← map_sub]
  exact X_pow_dvd_iff.mp (fp_sub_one_dvd ε a d M) m hm

lemma ip_sub_fp_dvd (ε : ℤ⟦X⟧) (a : ℕ) {d : ℕ} (hd : 0 < d) (M : ℕ) :
    (X : ℤ⟦X⟧) ^ (a + d * M) ∣ ip ε a d - fp ε a d M := by
  rw [ip_eq_fp_mul ε a hd M, show ∀ u v : ℤ⟦X⟧, u * v - u = u * (v - 1) from fun u v ↦ by ring]
  exact dvd_mul_of_dvd_right (ip_sub_one_dvd ε _ hd) _

lemma constantCoeff_ip (ε : ℤ⟦X⟧) {a : ℕ} (ha : 0 < a) {d : ℕ} (hd : 0 < d) :
    constantCoeff (ip ε a d) = 1 := by
  have := X_pow_dvd_iff.mp (ip_sub_one_dvd ε a hd) 0 ha
  rwa [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_one,
    sub_eq_zero] at this

lemma isUnit_ip (ε : ℤ⟦X⟧) {a : ℕ} (ha : 0 < a) {d : ℕ} (hd : 0 < d) : IsUnit (ip ε a d) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_ip ε ha hd]
  exact isUnit_one

lemma ip_ne_zero (ε : ℤ⟦X⟧) {a : ℕ} (ha : 0 < a) {d : ℕ} (hd : 0 < d) : ip ε a d ≠ 0 :=
  (isUnit_ip ε ha hd).ne_zero

/-- `(-X^a; X^d)_∞ (X^a; X^d)_∞ = (X^{2a}; X^{2d})_∞`. -/
lemma ip_one_mul_ip_neg_one' (a : ℕ) {d : ℕ} (hd : 0 < d) :
    ip 1 a d * ip (-1) a d = ip (-1) (2 * a) (2 * d) := by
  unfold ip
  rw [← (multipliable_ip 1 a hd).tprod_mul (multipliable_ip (-1) a hd)]
  congr 1
  funext i
  rw [show 2 * a + 2 * d * i = 2 * (a + d * i) by ring, pow_mul']
  ring

/-- Even/odd splitting: `(εX^a; X^d)_∞ = (εX^a; X^{2d})_∞ (εX^{a+d}; X^{2d})_∞`. -/
lemma ip_even_odd (ε : ℤ⟦X⟧) (a : ℕ) {d : ℕ} (hd : 0 < d) :
    ip ε a (2 * d) * ip ε (a + d) (2 * d) = ip ε a d := by
  unfold ip
  rw [← tprod_even_mul_odd (f := fun i ↦ (1 + ε * X ^ (a + d * i) : ℤ⟦X⟧))]
  · congr 1
    · congr 1; funext k; ring_nf
    · congr 1; funext k; ring_nf
  · have := multipliable_ip ε a (d := 2 * d) (by omega)
    convert this using 2 with k
    ring_nf
  · have := multipliable_ip ε (a + d) (d := 2 * d) (by omega)
    convert this using 2 with k
    ring_nf

/-- **Euler's partition identity** `(-X^a; X^a)_∞ (X^a; X^{2a})_∞ = 1`. -/
theorem ip_one_mul_ip_neg_one {a : ℕ} (ha : 0 < a) : ip 1 a a * ip (-1) a (2 * a) = 1 := by
  have h1 := ip_one_mul_ip_neg_one' a ha
  have h2 := ip_even_odd (-1) a ha
  rw [show a + a = 2 * a by ring] at h2
  have hne := ip_ne_zero (-1) (a := 2 * a) (by omega) (d := 2 * a) (by omega)
  apply mul_right_cancel₀ hne
  rw [mul_assoc, h2, h1, one_mul]

/-! ### Euler's identity -/

lemma le_tri {N n : ℕ} (h : N + 1 ≤ n) : N ≤ tri n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = N + 1 + m := ⟨n - (N + 1), by omega⟩
  rw [tri_add]
  have := le_tri_succ N
  omega

/-- The `n`-th term `X^{a n + b n(n-1)/2} / (X^b; X^b)_n` of Euler's series. -/
noncomputable def eulerTerm (a b n : ℕ) : ℤ⟦X⟧ :=
  X ^ (a * n + b * tri n) * Ring.inverse (fp (-1) b b n)

lemma summable_eulerTerm (a : ℕ) {b : ℕ} (hb : 0 < b) : Summable (eulerTerm a b) := by
  apply summable_of_dvd
  intro N
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  apply dvd_mul_of_dvd_left
  apply pow_dvd_pow
  have := le_tri hn
  have : tri n ≤ b * tri n := Nat.le_mul_of_pos_left _ hb
  omega

lemma eulerTerm_succ (a : ℕ) {b : ℕ} (hb : 0 < b) (n : ℕ) :
    eulerTerm a b (n + 1) = eulerTerm (a + b) b (n + 1) + X ^ a * eulerTerm (a + b) b n := by
  unfold eulerTerm
  rw [fp_succ, Ring.mul_inverse_rev, tri_succ]
  have hu : (1 + -1 * X ^ (b + b * n) : ℤ⟦X⟧) * Ring.inverse (1 + -1 * X ^ (b + b * n)) = 1 := by
    apply Ring.mul_inverse_cancel
    rw [isUnit_iff_constantCoeff]
    simp [zero_pow (show b + b * n ≠ 0 by omega)]
  linear_combination (X ^ (a * (n + 1) + b * (tri n + n)) * Ring.inverse (fp (-1) b b n)) * hu

lemma eulerTerm_zero (a b : ℕ) : eulerTerm a b 0 = 1 := by
  simp [eulerTerm, Ring.inverse_one]

lemma tsum_eulerTerm_rec (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ∑' n, eulerTerm a b n = (1 + X ^ a) * ∑' n, eulerTerm (a + b) b n := by
  have hs1 := summable_eulerTerm a hb
  have hs2 := summable_eulerTerm (a + b) hb
  have hs2' := (summable_nat_add_iff 1).mpr hs2
  rw [hs1.tsum_eq_zero_add, hs2.tsum_eq_zero_add]
  simp_rw [eulerTerm_succ a hb]
  rw [hs2'.tsum_add (hs2.mul_left _), hs2.tsum_mul_left, hs2.tsum_eq_zero_add, eulerTerm_zero,
    eulerTerm_zero]
  ring

/-- **Euler's identity**: `∑_n X^{a n + b n(n-1)/2} / (X^b; X^b)_n = (-X^a; X^b)_∞` for `b > 0`. -/
theorem euler (a : ℕ) {b : ℕ} (hb : 0 < b) :
    HasSum (fun n ↦ X ^ (a * n + b * tri n) * Ring.inverse (fp (-1) b b n)) (ip 1 a b) := by
  have hs : ∀ a, Summable (eulerTerm a b) := fun a ↦ summable_eulerTerm a hb
  suffices h : ∑' n, eulerTerm a b n = ip 1 a b by
    rw [← h]
    exact (hs a).hasSum
  set D : ℕ → ℤ⟦X⟧ := fun i ↦ ∑' n, eulerTerm (a + b * i) b n - ip 1 (a + b * i) b with hD
  have hrec : ∀ i, D i = (1 + X ^ (a + b * i)) * D (i + 1) := by
    intro i
    simp only [hD]
    rw [tsum_eulerTerm_rec _ hb, ip_eq_mul 1 _ hb, show a + b * i + b = a + b * (i + 1) by ring]
    ring
  have hdvd : ∀ i, (X : ℤ⟦X⟧) ^ i ∣ D i := by
    intro i
    have hle : i ≤ a + b * i := by
      have := Nat.le_mul_of_pos_left i hb
      omega
    apply dvd_trans (pow_dvd_pow _ hle)
    have h1 : (X : ℤ⟦X⟧) ^ (a + b * i) ∣ ∑' n, eulerTerm (a + b * i) b n - 1 := by
      have := X_pow_dvd_tsum_sub_zero (hs (a + b * i)) (N := a + b * i) (fun n ↦ by
        unfold eulerTerm
        apply dvd_mul_of_dvd_left
        apply pow_dvd_pow
        nlinarith)
      rwa [eulerTerm_zero] at this
    have h2 := ip_sub_one_dvd 1 (a + b * i) hb
    simp only [hD]
    have := dvd_sub h1 h2
    rwa [sub_sub_sub_cancel_right] at this
  have := eq_zero_of_eq_mul_succ hrec hdvd
  simp only [hD, mul_zero, add_zero, sub_eq_zero] at this
  exact this

/-! ### Shifted Euler sums -/

lemma int_mul_sub_nonneg (m : ℤ) {s : ℕ} (hs : s ≤ 1) : 0 ≤ m * (m - s) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
  · simp; nlinarith
  · rcases le_or_gt m 0 with h | h
    · push_cast; nlinarith
    · push_cast; nlinarith

/-- The exponent `d (n-k)(n-k-s)` as a natural number. -/
def shExp (d s n k : ℕ) : ℕ := d * (((n : ℤ) - k) * ((n : ℤ) - k - s)).toNat

lemma shExp_cast (d s n k : ℕ) (hs : s ≤ 1) :
    (shExp d s n k : ℤ) = d * (((n : ℤ) - k) * ((n : ℤ) - k - s)) := by
  rw [shExp]
  push_cast
  rw [Int.toNat_of_nonneg (by simpa [sub_sub] using int_mul_sub_nonneg ((n : ℤ) - k) hs)]

/-- The `n`-th term of the shifted Euler sum. -/
noncomputable def shTerm (d s k n : ℕ) : ℤ⟦X⟧ :=
  X ^ shExp d s n k * Ring.inverse (fp (-1) (2 * d) (2 * d) n)

lemma shTerm_succ_succ (d s k n : ℕ) (hd : 0 < d) (hs : s ≤ 1) :
    shTerm d s (k + 1) (n + 1) = shTerm d s k n + X ^ (d * (2 * k + 1 + s)) * shTerm d s k (n + 1) := by
  unfold shTerm
  rw [fp_succ, Ring.mul_inverse_rev]
  have hu : (1 + -1 * X ^ (2 * d + 2 * d * n) : ℤ⟦X⟧) *
      Ring.inverse (1 + -1 * X ^ (2 * d + 2 * d * n)) = 1 := by
    apply Ring.mul_inverse_cancel
    rw [isUnit_iff_constantCoeff]
    simp [zero_pow (show 2 * d + 2 * d * n ≠ 0 by omega)]
  have e1 : shExp d s (n + 1) (k + 1) = shExp d s n k := by
    have h1 := shExp_cast d s (n + 1) (k + 1) hs
    have h2 := shExp_cast d s n k hs
    push_cast at h1
    have : (shExp d s (n + 1) (k + 1) : ℤ) = shExp d s n k := by rw [h1, h2]; ring
    exact_mod_cast this
  have e2 : shExp d s n k + (2 * d + 2 * d * n) = d * (2 * k + 1 + s) + shExp d s (n + 1) k := by
    have h1 := shExp_cast d s (n + 1) k hs
    have h2 := shExp_cast d s n k hs
    push_cast at h1
    have : ((shExp d s n k + (2 * d + 2 * d * n) : ℕ) : ℤ) =
        ((d * (2 * k + 1 + s) + shExp d s (n + 1) k : ℕ) : ℤ) := by
      push_cast; rw [h1, h2]; ring
    exact_mod_cast this
  rw [e1]
  have e3 : (X : ℤ⟦X⟧) ^ (d * (2 * k + 1 + s)) * X ^ shExp d s (n + 1) k =
      X ^ shExp d s n k * X ^ (2 * d + 2 * d * n) := by
    rw [← pow_add, ← pow_add, e2]
  linear_combination (X ^ shExp d s n k * Ring.inverse (fp (-1) (2 * d) (2 * d) n)) * hu -
    (Ring.inverse (fp (-1) (2 * d) (2 * d) n) *
      Ring.inverse (1 + -1 * X ^ (2 * d + 2 * d * n))) * e3

lemma shTerm_succ_zero (d s k : ℕ) (hs : s ≤ 1) :
    shTerm d s (k + 1) 0 = X ^ (d * (2 * k + 1 + s)) * shTerm d s k 0 := by
  unfold shTerm
  have e : shExp d s 0 (k + 1) = d * (2 * k + 1 + s) + shExp d s 0 k := by
    have h1 := shExp_cast d s 0 (k + 1) hs
    have h2 := shExp_cast d s 0 k hs
    push_cast at h1
    have : ((shExp d s 0 (k + 1) : ℕ) : ℤ) = ((d * (2 * k + 1 + s) + shExp d s 0 k : ℕ) : ℤ) := by
      push_cast; rw [h1, h2]; ring
    exact_mod_cast this
  rw [e, pow_add]
  ring

lemma summable_shTerm (d s k : ℕ) (hd : 0 < d) (hs : s ≤ 1) : Summable (shTerm d s k) := by
  apply summable_of_dvd
  intro N
  filter_upwards [eventually_ge_atTop (N + 2 * k + 2)] with n hn
  apply dvd_mul_of_dvd_left
  apply pow_dvd_pow
  have h := shExp_cast d s n k hs
  have hn' : (N : ℤ) + 2 * k + 2 ≤ n := by exact_mod_cast hn
  have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℤ) ≤ 1 := by exact_mod_cast hs
  have hs0 : (0 : ℤ) ≤ s := by positivity
  have : (N : ℤ) ≤ shExp d s n k := by
    rw [h]
    have h1 : (N : ℤ) + 1 ≤ (n : ℤ) - k - s := by linarith
    have h2 : (N : ℤ) ≤ ((n : ℤ) - k) * ((n : ℤ) - k - s) := by nlinarith
    nlinarith
  exact_mod_cast this

/-- **Shifted Euler sums**: for `s ∈ {0,1}`,
`∑_n X^{d (n-k)(n-k-s)} / (X^{2d}; X^{2d})_n = (-X^{d(1+s)}; X^{2d})_k (-X^{d(1-s)}; X^{2d})_∞`. -/
theorem shiftedEuler (d s k : ℕ) (hd : 0 < d) (hs : s ≤ 1) :
    HasSum (fun n : ℕ ↦ X ^ (d * (((n : ℤ) - k) * ((n : ℤ) - k - s)).toNat) *
        Ring.inverse (fp (-1) (2 * d) (2 * d) n))
      (fp 1 (d * (1 + s)) (2 * d) k * ip 1 (d * (1 - s)) (2 * d)) := by
  have h2d : 0 < 2 * d := by omega
  show HasSum (shTerm d s k) _
  suffices h : ∑' n, shTerm d s k n = fp 1 (d * (1 + s)) (2 * d) k * ip 1 (d * (1 - s)) (2 * d) by
    rw [← h]
    exact (summable_shTerm d s k hd hs).hasSum
  induction k with
  | zero =>
    rw [fp_zero, one_mul]
    have he := euler (d * (1 - s)) h2d
    rw [← he.tsum_eq]
    congr 1
    funext n
    unfold shTerm
    congr 2
    have h := shExp_cast d s n 0 hs
    have h2 := two_mul_tri_add n
    have hs1 : ((1 - s : ℕ) : ℤ) = 1 - s := by push_cast [Nat.cast_sub hs]; ring
    have : (shExp d s n 0 : ℤ) = ((d * (1 - s) * n + 2 * d * tri n : ℕ) : ℤ) := by
      rw [h]
      push_cast [Nat.cast_sub hs]
      have h2' : (2 * tri n + n : ℤ) = n * n := by exact_mod_cast h2
      linear_combination (-(d : ℤ)) * h2'
    exact_mod_cast this
  | succ k ih =>
    have hs1 := summable_shTerm d s k hd hs
    have hs2 := summable_shTerm d s (k + 1) hd hs
    have hs1' := (summable_nat_add_iff 1).mpr hs1
    rw [hs2.tsum_eq_zero_add]
    simp_rw [shTerm_succ_succ d s k _ hd hs]
    rw [hs1.tsum_add (hs1'.mul_left _), hs1'.tsum_mul_left, shTerm_succ_zero d s k hs]
    have : ∑' n, shTerm d s k n = shTerm d s k 0 + ∑' n, shTerm d s k (n + 1) :=
      hs1.tsum_eq_zero_add
    rw [fp_succ, show d * (1 + s) + 2 * d * k = d * (2 * k + 1 + s) by ring]
    linear_combination (-X ^ (d * (2 * k + 1 + s)) : ℤ⟦X⟧) * this + (1 + X ^ (d * (2 * k + 1 + s))) * ih

end QSeries
end Ramanujan
