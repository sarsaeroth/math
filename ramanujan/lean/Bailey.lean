import NahmC3A1

/-!
# Bailey machinery in `ℤ⟦X⟧`

Base `x = X^d` (`d > 0`), parameter `a = X^s`. Notation `(y;x)_n = fp (-1) _ d n`.

* **Cauchy / Durfee identity** (`cauchy`, `durfee`):
  `∑_k A^k x^{k²} / ((x;x)_k (Ax;x)_k) = 1/(Ax;x)_∞` for `A = X^e`; with `d = 1`, `e = m` this is
  `∑_n q^{n(n+m)}/((q)_n (q)_{n+m}) = 1/(q)_∞`.
* **Finite Cauchy identity** (`finiteCauchy`):
  `∑_{j+l=N} A^j x^{j²} (A x^{j+1};x)_l / ((x;x)_j (x;x)_l) = 1/(x;x)_N`.
* **Bailey pairs** (`IsBaileyPair s d α β`):
  `β_n = ∑_{r=0}^{n} α_r / ((x;x)_{n-r} (a x;x)_{n+r})`.
* **Bailey's lemma** with `ρ₁, ρ₂ → ∞` (`bailey_lemma`):
  `∑ a^n x^{n²} β_n = (1/(a x;x)_∞) ∑ a^n x^{n²} α_n`.
* **Bailey chain step** with `ρ₁, ρ₂ → ∞` (`baileyPair_chain`): `(a^n x^{n²} α_n,
  ∑_{k ≤ n} a^k x^{k²} β_k/(x;x)_{n-k})` is again a Bailey pair relative to `a`.
* **`a = 1 → a = x`** (`baileyPair_shift`, `ramanujan/directions/G3_proof_companion.md`, Step 2.6):
  if `(α, β)` is a pair relative to `1` then `β'_n = (1 - x^{n+1}) β_{n+1}` is a pair relative to `x`
  with `(1-x) α'_0 = α_0 + α_1/(1+x)` and `(1-x) α'_s = α_s x^s/(1+x^s) + α_{s+1}/(1+x^{s+1})`.
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

/-! ### The Cauchy (Durfee) identity -/

/-- `A^k x^{k²}/((x;x)_k (Ax;x)_k)` with `A = X^e`, `x = X^d`. -/
noncomputable def cTerm (d e k : ℕ) : ℤ⟦X⟧ :=
  X ^ (e * k + d * k ^ 2) * Ring.inverse (fp (-1) d d k * fp (-1) (e + d) d k)

/-- Certificate `R_k = -(1 - Ax)(1 - x^k) T_k`. -/
noncomputable def cCert (d e k : ℕ) : ℤ⟦X⟧ :=
  -((1 - X ^ (e + d)) * (1 - X ^ (d * k)) * X ^ (e * k + d * k ^ 2)) *
    Ring.inverse (fp (-1) d d k * fp (-1) (e + d) d k)

lemma summable_cTerm {d : ℕ} (hd : 0 < d) (e : ℕ) : Summable (cTerm d e) := by
  apply summable_of_dvd
  intro N
  filter_upwards [eventually_ge_atTop N] with k hk
  apply X_pow_dvd_of_eq (X ^ (e * k) * Ring.inverse (fp (-1) d d k * fp (-1) (e + d) d k))
    (e := d * k ^ 2) (by unfold cTerm; ring)
  have : k ≤ k ^ 2 := by nlinarith
  have : k ^ 2 ≤ d * k ^ 2 := Nat.le_mul_of_pos_left _ hd
  omega

lemma summable_cCert {d : ℕ} (hd : 0 < d) (e : ℕ) : Summable (cCert d e) := by
  apply summable_of_dvd
  intro N
  filter_upwards [eventually_ge_atTop N] with k hk
  apply X_pow_dvd_of_eq (-((1 - X ^ (e + d)) * (1 - X ^ (d * k)) * X ^ (e * k)) *
      Ring.inverse (fp (-1) d d k * fp (-1) (e + d) d k))
    (e := d * k ^ 2) (by unfold cCert; ring)
  have : k ≤ k ^ 2 := by nlinarith
  have : k ^ 2 ≤ d * k ^ 2 := Nat.le_mul_of_pos_left _ hd
  omega

lemma cCert_zero (d e : ℕ) : cCert d e 0 = 0 := by simp [cCert]

lemma cTerm_zero (d e : ℕ) : cTerm d e 0 = 1 := by simp [cTerm, Ring.inverse_one]

lemma cTerm_tele {d : ℕ} (hd : 0 < d) (e k : ℕ) :
    (1 - X ^ (e + d)) * cTerm d e k - cTerm d (e + d) k = cCert d e (k + 1) - cCert d e k := by
  set D := fp (-1) d d (k + 1) * fp (-1) (e + d) d (k + 1) with hD
  have hDu : IsUnit D := (isUnit_fp _ hd _ _).mul (isUnit_fp _ (by omega) _ _)
  have i1 : Ring.inverse (fp (-1) d d k * fp (-1) (e + d) d k) =
      ((1 + -1 * X ^ (d + d * k)) * (1 + -1 * X ^ (e + d + d * k))) * Ring.inverse D := by
    apply inverse_eq_mul_inverse hDu
    rw [hD, fp_succ (-1) d d k, fp_succ (-1) (e + d) d k]
    ring
  have i2 : Ring.inverse (fp (-1) d d k * fp (-1) (e + d + d) d k) =
      ((1 + -1 * X ^ (d + d * k)) * (1 + -1 * X ^ (e + d))) * Ring.inverse D := by
    apply inverse_eq_mul_inverse hDu
    rw [hD, fp_succ (-1) d d k, fp_succ' (-1) (e + d) d k]
    ring
  unfold cTerm cCert
  rw [i1, i2, ← hD]
  ring

lemma cSum_rec {d : ℕ} (hd : 0 < d) (e : ℕ) :
    (1 - X ^ (e + d)) * ∑' k, cTerm d e k = ∑' k, cTerm d (e + d) k := by
  have h := tsum_telescope (summable_cCert hd e)
  rw [cCert_zero, neg_zero] at h
  simp_rw [← cTerm_tele hd e] at h
  rw [Summable.tsum_sub ((summable_cTerm hd e).mul_left _) (summable_cTerm hd (e + d)),
    (summable_cTerm hd e).tsum_mul_left] at h
  linear_combination h

/-- **Cauchy's identity** (multiplied out): with `A = X^e`, `x = X^d`,
`(∑_k A^k x^{k²}/((x;x)_k(Ax;x)_k)) · (Ax;x)_∞ = 1`. -/
theorem cauchy_mul {d : ℕ} (hd : 0 < d) (e : ℕ) : (∑' k, cTerm d e k) * ip (-1) (e + d) d = 1 := by
  set D : ℕ → ℤ⟦X⟧ := fun i ↦ (∑' k, cTerm d (e + d * i) k) * ip (-1) (e + d * i + d) d - 1
    with hDdef
  have hrec : ∀ i, D i = 1 * D (i + 1) := by
    intro i
    simp only [hDdef, one_mul]
    have h1 : ip (-1) (e + d * i + d) d = (1 + -1 * X ^ (e + d * i + d)) *
        ip (-1) (e + d * i + d + d) d := ip_eq_mul (-1) _ hd
    have h2 := cSum_rec hd (e + d * i)
    rw [show e + d * (i + 1) = e + d * i + d by ring, h1]
    linear_combination ip (-1) (e + d * i + d + d) d * h2
  have hdvd : ∀ i, (X : ℤ⟦X⟧) ^ i ∣ D i := by
    intro i
    have hi : i ≤ e + d * i := by
      have := Nat.le_mul_of_pos_left i hd; omega
    apply dvd_trans (pow_dvd_pow _ hi)
    have h1 : (X : ℤ⟦X⟧) ^ (e + d * i) ∣ ∑' k, cTerm d (e + d * i) k - 1 := by
      have := X_pow_dvd_tsum_sub_zero (summable_cTerm hd (e + d * i)) (N := e + d * i) (fun k ↦ by
        apply X_pow_dvd_of_eq (X ^ ((e + d * i) * k + d * (k + 1) ^ 2) *
          Ring.inverse (fp (-1) d d (k + 1) * fp (-1) (e + d * i + d) d (k + 1))) (e := e + d * i)
          (by unfold cTerm; ring) le_rfl)
      rwa [cTerm_zero] at this
    have h2 : (X : ℤ⟦X⟧) ^ (e + d * i) ∣ ip (-1) (e + d * i + d) d - 1 :=
      dvd_trans (pow_dvd_pow _ (by omega)) (ip_sub_one_dvd (-1) _ hd)
    have : D i = (∑' k, cTerm d (e + d * i) k - 1) * ip (-1) (e + d * i + d) d +
        (ip (-1) (e + d * i + d) d - 1) := by simp only [hDdef]; ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) h2
  have := eq_zero_of_eq_mul_succ hrec hdvd
  simpa only [hDdef, mul_zero, add_zero, sub_eq_zero] using this

/-- **Cauchy's identity**: `∑_k A^k x^{k²}/((x;x)_k(Ax;x)_k) = 1/(Ax;x)_∞`, `A = X^e`, `x = X^d`. -/
theorem cauchy {d : ℕ} (hd : 0 < d) (e : ℕ) :
    HasSum (cTerm d e) (Ring.inverse (ip (-1) (e + d) d)) := by
  have h := cauchy_mul hd e
  have hU : ip (-1) (e + d) d * Ring.inverse (ip (-1) (e + d) d) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_ip _ (by omega) hd)
  have : ∑' k, cTerm d e k = Ring.inverse (ip (-1) (e + d) d) := by
    linear_combination (-(∑' k, cTerm d e k)) * hU + Ring.inverse (ip (-1) (e + d) d) * h
  rw [← this]
  exact (summable_cTerm hd e).hasSum

/-- **The Durfee/Cauchy identity** `∑_n q^{n(n+m)}/((q;q)_n (q;q)_{n+m}) = 1/(q;q)_∞`. -/
theorem durfee (m : ℕ) :
    HasSum (fun n ↦ (X : ℤ⟦X⟧) ^ (n * (n + m)) * Ring.inverse (fp (-1) 1 1 n * fp (-1) 1 1 (n + m)))
      (Ring.inverse (ip (-1) 1 1)) := by
  have hc := (cauchy one_pos m).mul_left (Ring.inverse (fp (-1) 1 1 m))
  have hip : ip (-1) 1 1 = fp (-1) 1 1 m * ip (-1) (m + 1) 1 := by
    rw [ip_eq_fp_mul (-1) 1 one_pos m, show 1 + 1 * m = m + 1 by ring]
  rw [hip, Ring.mul_inverse_rev, mul_comm (Ring.inverse (ip (-1) (m + 1) 1))]
  convert hc using 1
  funext n
  unfold cTerm
  rw [show n + m = m + n by ring, fp_add, show 1 + 1 * m = m + 1 by ring, Ring.mul_inverse_rev,
    Ring.mul_inverse_rev, Ring.mul_inverse_rev, show n * (m + n) = m * n + 1 * n ^ 2 by ring]
  ring

/-! ### The finite Cauchy identity -/

/-- `A^j x^{j²} (A x^{j+1};x)_l / ((x;x)_j (x;x)_l)` with `A = X^e`, `x = X^d`. -/
noncomputable def fcTerm (d e j l : ℕ) : ℤ⟦X⟧ :=
  X ^ (e * j + d * j ^ 2) * fp (-1) (e + d * (j + 1)) d l *
    Ring.inverse (fp (-1) d d j * fp (-1) d d l)

lemma fcTerm_succ_right {d : ℕ} (hd : 0 < d) (e j l : ℕ) :
    fcTerm d e j (l + 1) * (1 - X ^ (d + d * l)) =
      fcTerm d e j l * (1 - X ^ (e + d * (j + 1) + d * l)) := by
  have hu : IsUnit (fp (-1) d d j * fp (-1) d d (l + 1)) :=
    (isUnit_fp _ hd _ _).mul (isUnit_fp _ hd _ _)
  have i1 : Ring.inverse (fp (-1) d d j * fp (-1) d d l) =
      (1 + -1 * X ^ (d + d * l)) * Ring.inverse (fp (-1) d d j * fp (-1) d d (l + 1)) := by
    apply inverse_eq_mul_inverse hu
    rw [fp_succ (-1) d d l]; ring
  unfold fcTerm
  rw [i1, fp_succ (-1) (e + d * (j + 1)) d l]
  ring

lemma fcTerm_succ_left {d : ℕ} (hd : 0 < d) (e j l : ℕ) :
    fcTerm d e (j + 1) l * (X ^ (d * l) * (1 - X ^ (d + d * j))) =
      X ^ (e + d + d * (j + l)) * fcTerm d (e + d) j l := by
  have hu : IsUnit (fp (-1) d d (j + 1) * fp (-1) d d l) :=
    (isUnit_fp _ hd _ _).mul (isUnit_fp _ hd _ _)
  have i1 : Ring.inverse (fp (-1) d d j * fp (-1) d d l) =
      (1 + -1 * X ^ (d + d * j)) * Ring.inverse (fp (-1) d d (j + 1) * fp (-1) d d l) := by
    apply inverse_eq_mul_inverse hu
    rw [fp_succ (-1) d d j]; ring
  unfold fcTerm
  rw [i1, show e + d * (j + 1 + 1) = e + d + d * (j + 1) by ring]
  ring

/-- **Finite Cauchy identity**:
`∑_{j+l=N} A^j x^{j²}(Ax^{j+1};x)_l/((x;x)_j(x;x)_l) = 1/(x;x)_N`. -/
theorem finiteCauchy {d : ℕ} (hd : 0 < d) (N : ℕ) : ∀ e : ℕ,
    ∑ p ∈ antidiagonal N, fcTerm d e p.1 p.2 = Ring.inverse (fp (-1) d d N) := by
  induction N with
  | zero =>
    intro e
    simp [fcTerm, Ring.inverse_one]
  | succ N ih =>
    intro e
    set S := ∑ p ∈ antidiagonal (N + 1), fcTerm d e p.1 p.2 with hS
    -- `(1 - x^{N+1}) S = (1 - A x^{N+1}) S_N(A) + A x^{N+1} S_N(Ax)`
    have split : ∀ p ∈ antidiagonal (N + 1), fcTerm d e p.1 p.2 * (1 - X ^ (d + d * N)) =
        fcTerm d e p.1 p.2 * (1 - X ^ (d * p.2)) +
          fcTerm d e p.1 p.2 * (X ^ (d * p.2) * (1 - X ^ (d * p.1))) := by
      intro p hp
      rw [mem_antidiagonal] at hp
      have e1 : d + d * N = d * p.2 + d * p.1 := by
        have h1 : N + 1 = p.2 + p.1 := by omega
        calc d + d * N = d * (N + 1) := by ring
          _ = d * (p.2 + p.1) := by rw [h1]
          _ = d * p.2 + d * p.1 := by ring
      have : (X : ℤ⟦X⟧) ^ (d + d * N) = X ^ (d * p.2) * X ^ (d * p.1) := by
        rw [e1, pow_add]
      rw [this]; ring
    have hU : ∑ p ∈ antidiagonal (N + 1), fcTerm d e p.1 p.2 * (1 - X ^ (d * p.2)) =
        (1 - X ^ (e + d + d * N)) * ∑ p ∈ antidiagonal N, fcTerm d e p.1 p.2 := by
      rw [Finset.Nat.sum_antidiagonal_succ', mul_sum]
      simp only [mul_zero, pow_zero, sub_self, mul_zero, zero_add]
      apply sum_congr rfl
      intro p hp
      rw [mem_antidiagonal] at hp
      have := fcTerm_succ_right hd e p.1 p.2
      rw [show d * (p.2 + 1) = d + d * p.2 by ring, this,
        show e + d * (p.1 + 1) + d * p.2 = e + d + d * N by rw [← hp]; ring]
      ring
    have hV : ∑ p ∈ antidiagonal (N + 1), fcTerm d e p.1 p.2 * (X ^ (d * p.2) * (1 - X ^ (d * p.1))) =
        X ^ (e + d + d * N) * ∑ p ∈ antidiagonal N, fcTerm d (e + d) p.1 p.2 := by
      rw [Finset.Nat.sum_antidiagonal_succ, mul_sum]
      simp only [mul_zero, pow_zero, sub_self, mul_zero, zero_add]
      apply sum_congr rfl
      intro p hp
      rw [mem_antidiagonal] at hp
      rw [show d * (p.1 + 1) = d + d * p.1 by ring, fcTerm_succ_left hd e p.1 p.2, hp]
    have key : S * (1 - X ^ (d + d * N)) = Ring.inverse (fp (-1) d d N) := by
      rw [hS, sum_mul, sum_congr rfl split, sum_add_distrib, hU, hV, ih e, ih (e + d)]
      ring
    have hu : fp (-1) d d (N + 1) * Ring.inverse (fp (-1) d d (N + 1)) = 1 :=
      Ring.mul_inverse_cancel _ (isUnit_fp _ hd _ _)
    rw [fp_succ] at hu
    have hfN : fp (-1) d d N * Ring.inverse (fp (-1) d d N) = 1 :=
      Ring.mul_inverse_cancel _ (isUnit_fp _ hd _ _)
    rw [fp_succ]
    linear_combination (-S) * hu +
      (fp (-1) d d N * Ring.inverse (fp (-1) d d N * (1 + -1 * X ^ (d + d * N)))) * key +
      Ring.inverse (fp (-1) d d N * (1 + -1 * X ^ (d + d * N))) * hfN

/-! ### Bailey pairs -/

/-- The Bailey kernel `1/((x;x)_{n-r}(ax;x)_{n+r})`, `x = X^d`, `a = X^s`. -/
noncomputable def bKer (s d n r : ℕ) : ℤ⟦X⟧ :=
  Ring.inverse (fp (-1) d d (n - r) * fp (-1) (s + d) d (n + r))

/-- `(α, β)` is a **Bailey pair relative to `a = X^s` in base `x = X^d`**:
`β_n = ∑_{r=0}^{n} α_r/((x;x)_{n-r}(ax;x)_{n+r})`. -/
def IsBaileyPair (s d : ℕ) (α β : ℕ → ℤ⟦X⟧) : Prop :=
  ∀ n, β n = ∑ r ∈ range (n + 1), α r * bKer s d n r

lemma bKer_split {s d : ℕ} (r k : ℕ) :
    bKer s d (r + k) r = Ring.inverse (fp (-1) (s + d) d (2 * r)) *
      Ring.inverse (fp (-1) d d k * fp (-1) (s + 2 * d * r + d) d k) := by
  unfold bKer
  rw [show r + k - r = k by omega, show r + k + r = 2 * r + k by ring, fp_add,
    show s + d + d * (2 * r) = s + 2 * d * r + d by ring]
  simp only [Ring.mul_inverse_rev]
  ring

/-- **Bailey's lemma** with `ρ₁, ρ₂ → ∞`: if `(α, β)` is a Bailey pair relative to `a = X^s` in
base `x = X^d`, then `∑ a^n x^{n²} β_n = (1/(ax;x)_∞) ∑ a^n x^{n²} α_n`. -/
theorem bailey_lemma {s d : ℕ} (hd : 0 < d) {α β : ℕ → ℤ⟦X⟧} (h : IsBaileyPair s d α β) :
    HasSum (fun n ↦ X ^ (s * n + d * n ^ 2) * β n)
      (Ring.inverse (ip (-1) (s + d) d) * ∑' n, X ^ (s * n + d * n ^ 2) * α n) := by
  set G : ℕ × ℕ → ℤ⟦X⟧ := fun p ↦
    X ^ (s * (p.1 + p.2) + d * (p.1 + p.2) ^ 2) * (α p.1 * bKer s d (p.1 + p.2) p.1) with hGdef
  have hG : Summable G := by
    rw [summable_iff_summable_coeff]
    intro m
    apply summable_of_hasFiniteSupport
    apply Set.Finite.subset (range (m + 1) ×ˢ range (m + 1)).finite_toSet
    intro p hp
    rw [Function.mem_support] at hp
    simp only [hGdef] at hp
    rw [coeff_X_pow_mul'] at hp
    have hle : s * (p.1 + p.2) + d * (p.1 + p.2) ^ 2 ≤ m := by
      by_contra hc
      exact hp (by simp [hc])
    have h1 : p.1 + p.2 ≤ (p.1 + p.2) ^ 2 := by nlinarith
    have h2 : (p.1 + p.2) ^ 2 ≤ d * (p.1 + p.2) ^ 2 := Nat.le_mul_of_pos_left _ hd
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    omega
  -- fibres over `r`
  set g : ℕ → ℤ⟦X⟧ := fun r ↦ X ^ (s * r + d * r ^ 2) * α r * Ring.inverse (ip (-1) (s + d) d)
    with hgdef
  have hfib : ∀ r, HasSum (fun k ↦ G (r, k)) (g r) := by
    intro r
    have hc := (cauchy hd (s + 2 * d * r)).mul_left
      (X ^ (s * r + d * r ^ 2) * α r * Ring.inverse (fp (-1) (s + d) d (2 * r)))
    have hip : ip (-1) (s + d) d = fp (-1) (s + d) d (2 * r) * ip (-1) (s + 2 * d * r + d) d := by
      rw [ip_eq_fp_mul (-1) (s + d) hd (2 * r), show s + d + d * (2 * r) = s + 2 * d * r + d by ring]
    convert hc using 1
    · funext k
      simp only [hGdef]
      rw [bKer_split]
      unfold cTerm
      have : (X : ℤ⟦X⟧) ^ (s * (r + k) + d * (r + k) ^ 2) =
          X ^ (s * r + d * r ^ 2) * X ^ ((s + 2 * d * r) * k + d * k ^ 2) := by
        rw [← pow_add]; ring_nf
      rw [this]
      ring
    · simp only [hgdef]
      rw [hip, Ring.mul_inverse_rev]
      ring
  have h1 : HasSum g (∑' p, G p) := hG.hasSum.prod_fiberwise hfib
  -- fibres over `n = r + k`
  have h2 : HasSum (fun n ↦ X ^ (s * n + d * n ^ 2) * β n) (∑' p, G p) := by
    have hs := ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      hG.hasSum).sigma (fun n ↦ hasSum_fintype _)
    convert hs using 1
    funext n
    simp only [Function.comp, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [Finset.sum_coe_sort (antidiagonal n) G, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      h n, mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    simp only [hGdef]
    rw [show k + (n - k) = n by omega]
  have hα : Summable fun n ↦ X ^ (s * n + d * n ^ 2) * α n := by
    apply summable_of_dvd
    intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    apply dvd_mul_of_dvd_left
    apply pow_dvd_pow
    have : n ≤ n ^ 2 := by nlinarith
    have : n ^ 2 ≤ d * n ^ 2 := Nat.le_mul_of_pos_left _ hd
    omega
  have hval : Ring.inverse (ip (-1) (s + d) d) * ∑' n, X ^ (s * n + d * n ^ 2) * α n =
      ∑' p, G p := by
    rw [← h1.tsum_eq]
    simp only [hgdef]
    rw [hα.tsum_mul_right]
    ring
  rw [hval]
  exact h2

/-- **Bailey chain step** with `ρ₁, ρ₂ → ∞`: `(a^n x^{n²} α_n, ∑_{k ≤ n} a^k x^{k²} β_k/(x;x)_{n-k})`
is again a Bailey pair relative to `a = X^s`. -/
theorem baileyPair_chain {s d : ℕ} (hd : 0 < d) {α β : ℕ → ℤ⟦X⟧} (h : IsBaileyPair s d α β) :
    IsBaileyPair s d (fun n ↦ X ^ (s * n + d * n ^ 2) * α n)
      (fun n ↦ ∑ k ∈ range (n + 1), X ^ (s * k + d * k ^ 2) * β k *
        Ring.inverse (fp (-1) d d (n - k))) := by
  intro n
  have h' : ∀ m, β m = ∑ r ∈ range (m + 1), α r * bKer s d m r := h
  simp only [h', mul_sum, sum_mul]
  rw [sum_comm' (t' := range (n + 1)) (s' := fun r ↦ Ico r (n + 1)) (by
    intro k r
    simp only [mem_range, mem_Ico]
    omega)]
  apply sum_congr rfl
  intro r hr
  rw [mem_range] at hr
  obtain ⟨N, rfl⟩ : ∃ N, n = r + N := ⟨n - r, by omega⟩
  rw [sum_Ico_eq_sum_range, show r + N + 1 - r = N + 1 by omega]
  have hfc := finiteCauchy hd N (s + 2 * d * r)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j l ↦ fcTerm d (s + 2 * d * r) j l)] at hfc
  have hK : bKer s d (r + N) r = Ring.inverse (fp (-1) (s + d) d (r + N + r)) *
      Ring.inverse (fp (-1) d d N) := by
    unfold bKer
    rw [show r + N - r = N by omega, Ring.mul_inverse_rev]
  rw [hK, ← hfc]
  simp only [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  obtain ⟨l, rfl⟩ : ∃ l, N = j + l := ⟨N - j, by omega⟩
  rw [show j + l - j = l by omega, show r + (j + l) - (r + j) = l by omega, bKer_split]
  have hu : IsUnit (fp (-1) d d j * fp (-1) (s + d) d (r + (j + l) + r)) :=
    (isUnit_fp _ hd _ _).mul (isUnit_fp _ (by omega) _ _)
  have i1 : Ring.inverse (fp (-1) (s + d) d (2 * r) * (fp (-1) d d j *
      fp (-1) (s + 2 * d * r + d) d j)) = fp (-1) (s + 2 * d * r + d * (j + 1)) d l *
      Ring.inverse (fp (-1) d d j * fp (-1) (s + d) d (r + (j + l) + r)) := by
    apply inverse_eq_mul_inverse hu
    rw [show r + (j + l) + r = (2 * r + j) + l by ring, fp_add, fp_add,
      show s + d + d * (2 * r) = s + 2 * d * r + d by ring,
      show s + d + d * (2 * r + j) = s + 2 * d * r + d * (j + 1) by ring]
    ring
  have i2 : Ring.inverse (fp (-1) (s + d) d (2 * r)) *
      Ring.inverse (fp (-1) d d j * fp (-1) (s + 2 * d * r + d) d j) =
      Ring.inverse (fp (-1) (s + d) d (2 * r) * (fp (-1) d d j *
        fp (-1) (s + 2 * d * r + d) d j)) := by
    rw [Ring.mul_inverse_rev (fp (-1) (s + d) d (2 * r))]; ring
  rw [i2, i1]
  unfold fcTerm
  simp only [Ring.mul_inverse_rev]
  have : (X : ℤ⟦X⟧) ^ (s * (r + j) + d * (r + j) ^ 2) =
      X ^ (s * r + d * r ^ 2) * X ^ ((s + 2 * d * r) * j + d * j ^ 2) := by
    rw [← pow_add]; ring_nf
  rw [this]
  ring

/-! ### From `a = 1` to `a = x` -/

/-- `k_s = 1/((x;x)_{n-s}(x;x)_{n+s+1})`. -/
noncomputable def kSh (d n r : ℕ) : ℤ⟦X⟧ := Ring.inverse (fp (-1) d d (n - r) * fp (-1) d d (n + r + 1))

/-- The coefficient `c_0 = 1`, `c_s = x^s/(1+x^s)`. -/
noncomputable def cSh (d r : ℕ) : ℤ⟦X⟧ :=
  if r = 0 then 1 else X ^ (d * r) * Ring.inverse (1 + X ^ (d * r))

lemma cSh_zero (d : ℕ) : cSh d 0 = 1 := by simp [cSh]

lemma isUnit_one_add_X_pow' {e : ℕ} (he : 0 < e) : IsUnit (1 + X ^ e : ℤ⟦X⟧) := by
  simpa using isUnit_one_add_X_pow (1 : ℤ⟦X⟧) he

lemma shift_term_zero {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (1 - X ^ (d + d * n)) * Ring.inverse (fp (-1) d d (n + 1 - 0) * fp (-1) (0 + d) d (n + 1 + 0)) =
      cSh d 0 * kSh d n 0 := by
  unfold kSh
  rw [cSh_zero, one_mul]
  simp only [Nat.sub_zero, add_zero, zero_add]
  have hu : IsUnit (fp (-1) d d (n + 1) * fp (-1) d d (n + 1)) :=
    (isUnit_fp _ hd _ _).mul (isUnit_fp _ hd _ _)
  rw [inverse_eq_mul_inverse hu (show fp (-1) d d (n + 1) * fp (-1) d d (n + 1) =
    (fp (-1) d d n * fp (-1) d d (n + 1)) * (1 + -1 * X ^ (d + d * n)) by rw [fp_succ]; ring)]
  ring

lemma shift_term_mid {d : ℕ} (hd : 0 < d) (r m : ℕ) :
    (1 - X ^ (d + d * (r + 1 + m))) * Ring.inverse (fp (-1) d d (r + 1 + m + 1 - (r + 1)) *
        fp (-1) (0 + d) d (r + 1 + m + 1 + (r + 1))) =
      cSh d (r + 1) * kSh d (r + 1 + m) (r + 1) +
        Ring.inverse (1 + X ^ (d * (r + 1))) * kSh d (r + 1 + m) r := by
  unfold kSh cSh
  rw [if_neg (by omega), zero_add, show r + 1 + m + 1 - (r + 1) = m + 1 by omega,
    show r + 1 + m - (r + 1) = m by omega, show r + 1 + m - r = m + 1 by omega]
  set D := fp (-1) d d (m + 1) * fp (-1) d d (r + 1 + m + 1 + (r + 1)) * (1 + X ^ (d * (r + 1)))
    with hD
  have hu : IsUnit D := ((isUnit_fp _ hd _ _).mul (isUnit_fp _ hd _ _)).mul
    (isUnit_one_add_X_pow' (e := d * (r + 1)) (by positivity))
  have i0 : Ring.inverse (fp (-1) d d (m + 1) * fp (-1) d d (r + 1 + m + 1 + (r + 1))) =
      (1 + X ^ (d * (r + 1))) * Ring.inverse D := inverse_eq_mul_inverse hu (by rw [hD])
  have i1 : Ring.inverse (fp (-1) d d m * fp (-1) d d (r + 1 + m + (r + 1) + 1)) =
      ((1 + -1 * X ^ (d + d * m)) * (1 + X ^ (d * (r + 1)))) * Ring.inverse D := by
    apply inverse_eq_mul_inverse hu
    rw [hD, fp_succ (-1) d d m, show r + 1 + m + 1 + (r + 1) = r + 1 + m + (r + 1) + 1 by ring]
    ring
  have i3 : Ring.inverse (fp (-1) d d (m + 1) * fp (-1) d d (r + 1 + m + r + 1)) =
      ((1 + -1 * X ^ (d + d * (r + 1 + m + r + 1))) * (1 + X ^ (d * (r + 1)))) *
        Ring.inverse D := by
    apply inverse_eq_mul_inverse hu
    rw [hD, show r + 1 + m + 1 + (r + 1) = r + 1 + m + r + 1 + 1 by ring,
      fp_succ (-1) d d (r + 1 + m + r + 1)]
    ring
  rw [i0, i1, i3]
  have hY : Ring.inverse (1 + X ^ (d * (r + 1)) : ℤ⟦X⟧) * (1 + X ^ (d * (r + 1))) = 1 :=
    Ring.inverse_mul_cancel _ (isUnit_one_add_X_pow' (e := d * (r + 1)) (by positivity))
  linear_combination (-(X ^ (d * (r + 1)) * (1 + -1 * X ^ (d + d * m)) +
    (1 + -1 * X ^ (d + d * (r + 1 + m + r + 1)))) * Ring.inverse D) * hY

lemma shift_term_end {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (1 - X ^ (d + d * n)) * Ring.inverse (fp (-1) d d (n + 1 - (n + 1)) *
        fp (-1) (0 + d) d (n + 1 + (n + 1))) =
      Ring.inverse (1 + X ^ (d * (n + 1))) * kSh d n n := by
  unfold kSh
  simp only [Nat.sub_self, zero_add, fp_zero, one_mul]
  rw [show n + 1 + (n + 1) = n + n + 1 + 1 by ring]
  set D := fp (-1) d d (n + n + 1 + 1) * (1 + X ^ (d * (n + 1))) with hD
  have hu : IsUnit D := (isUnit_fp _ hd _ _).mul (isUnit_one_add_X_pow' (e := d * (n + 1)) (by positivity))
  have i0 : Ring.inverse (fp (-1) d d (n + n + 1 + 1)) = (1 + X ^ (d * (n + 1))) * Ring.inverse D :=
    inverse_eq_mul_inverse hu (by rw [hD])
  have i1 : Ring.inverse (fp (-1) d d (n + n + 1)) =
      ((1 + -1 * X ^ (d + d * (n + n + 1))) * (1 + X ^ (d * (n + 1)))) * Ring.inverse D := by
    apply inverse_eq_mul_inverse hu
    rw [hD, fp_succ (-1) d d (n + n + 1)]
    ring
  rw [i0, i1]
  have hY : Ring.inverse (1 + X ^ (d * (n + 1)) : ℤ⟦X⟧) * (1 + X ^ (d * (n + 1))) = 1 :=
    Ring.inverse_mul_cancel _ (isUnit_one_add_X_pow' (e := d * (n + 1)) (by positivity))
  linear_combination (-(1 + -1 * X ^ (d + d * (n + n + 1))) * Ring.inverse D) * hY

/-- **Lemma (`a = 1 → a = x`)** (`G3_proof_companion.md`, Step 2.6). If `(α, β)` is a Bailey pair
relative to `1` in base `x = X^d`, then `β'_n = (1 - x^{n+1}) β_{n+1}` and
`α'_s = (1-x)^{-1} (c_s α_s + α_{s+1}/(1 + x^{s+1}))`, with `c_0 = 1`, `c_s = x^s/(1+x^s)`, form a
Bailey pair relative to `x`. -/
theorem baileyPair_shift {d : ℕ} (hd : 0 < d) {α β : ℕ → ℤ⟦X⟧} (h : IsBaileyPair 0 d α β) :
    IsBaileyPair d d
      (fun r ↦ Ring.inverse (1 - X ^ d) *
        (cSh d r * α r + Ring.inverse (1 + X ^ (d * (r + 1))) * α (r + 1)))
      (fun n ↦ (1 - X ^ (d + d * n)) * β (n + 1)) := by
  intro n
  have h' : ∀ m, β m = ∑ r ∈ range (m + 1), α r * bKer 0 d m r := h
  simp only [h']
  have hk : ∀ r, Ring.inverse (1 - X ^ d) * bKer d d n r = kSh d n r := by
    intro r
    unfold bKer kSh
    rw [show (1 : ℤ⟦X⟧) - X ^ d = 1 + -1 * X ^ d by ring, show n + r + 1 = (n + r) + 1 by rfl,
      fp_succ' (-1) d d (n + r)]
    simp only [Ring.mul_inverse_rev]
    ring
  have hR : ∑ r ∈ range (n + 1), Ring.inverse (1 - X ^ d) *
        (cSh d r * α r + Ring.inverse (1 + X ^ (d * (r + 1))) * α (r + 1)) * bKer d d n r =
      ∑ r ∈ range (n + 1), cSh d r * α r * kSh d n r +
        ∑ r ∈ range (n + 1), Ring.inverse (1 + X ^ (d * (r + 1))) * α (r + 1) * kSh d n r := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    rw [← hk r]
    ring
  rw [hR, mul_sum, sum_range_succ, sum_range_succ', sum_range_succ' (fun r ↦ cSh d r * α r * kSh d n r),
    sum_range_succ (fun r ↦ Ring.inverse (1 + X ^ (d * (r + 1))) * α (r + 1) * kSh d n r)]
  have hT0 := shift_term_zero hd n
  have hTe := shift_term_end hd n
  unfold bKer
  have hmid : ∑ r ∈ range n, (1 - X ^ (d + d * n)) * (α (r + 1) *
        Ring.inverse (fp (-1) d d (n + 1 - (r + 1)) * fp (-1) (0 + d) d (n + 1 + (r + 1)))) =
      ∑ r ∈ range n, (cSh d (r + 1) * α (r + 1) * kSh d n (r + 1) +
        Ring.inverse (1 + X ^ (d * (r + 1))) * α (r + 1) * kSh d n r) := by
    apply sum_congr rfl
    intro r hr
    rw [mem_range] at hr
    obtain ⟨m, rfl⟩ : ∃ m, n = r + 1 + m := ⟨n - (r + 1), by omega⟩
    have := shift_term_mid hd r m
    linear_combination α (r + 1) * this
  rw [hmid, sum_add_distrib]
  linear_combination α 0 * hT0 + α (n + 1) * hTe

end QSeries
end Ramanujan
