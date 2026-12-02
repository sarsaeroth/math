import WChain

/-!
# The general-`c` Durfee lemma (base `Q = X⁴`, `q = X²`)

For `m ∈ ℤ`, `c ∈ ℕ`: `g_m(c) = ∑_{n ≥ 0, n+m ≥ 0} q^{(n+m)² + (n-c)²}/((Q;Q)_n (Q;Q)_{n+m})` satisfies
`(Q;Q)_∞ g_m(c) = ∑_{k ≤ c} [c,k]_Q q^{(c-k)² + (k+m)²}` (`durfee_general`).
Proof: both sides satisfy `F_m(c+1) = q^{2c+1} F_m(c) + F_{m+1}(c)`; at `c = 0` this is the
Durfee/Cauchy identity. (This is the preprint's Lemma `lem:durfee`, multiplied by `q^{m²+c²}`, which
keeps every series a power series.)
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

/-- `X^{z}` for an integer `z` (used only with `z ≥ 0`). -/
noncomputable def Xz (z : ℤ) : ℤ⟦X⟧ := X ^ z.toNat

lemma Xz_add {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Xz (a + b) = Xz a * Xz b := by
  unfold Xz; rw [← pow_add]; congr 1; omega

lemma Xz_nat (n : ℕ) : Xz n = X ^ n := by simp [Xz]

/-- Terms of `g_m(c)` (exponent in `X = q^{1/2}`). -/
noncomputable def gt (m : ℤ) (c n : ℕ) : ℤ⟦X⟧ :=
  if 0 ≤ (n : ℤ) + m then
    Xz (2 * (((n : ℤ) + m) ^ 2 + ((n : ℤ) - c) ^ 2)) *
      Ring.inverse (fp (-1) 4 4 n * fp (-1) 4 4 ((n : ℤ) + m).toNat)
  else 0

lemma summable_gt (m : ℤ) (c : ℕ) : Summable (gt m c) := by
  apply summable_of_dvd
  intro N
  filter_upwards [eventually_ge_atTop (N + c)] with n hn
  unfold gt
  split_ifs
  · apply dvd_mul_of_dvd_left
    unfold Xz
    apply pow_dvd_pow
    have : (N : ℤ) ≤ ((n : ℤ) - c) ^ 2 := by
      have h : (N : ℤ) ≤ (n : ℤ) - c := by omega
      nlinarith
    have := sq_nonneg ((n : ℤ) + m)
    omega
  · exact dvd_zero _

noncomputable def gD (m : ℤ) (c : ℕ) : ℤ⟦X⟧ := ∑' n, gt m c n

lemma gt_zero (m : ℤ) (c : ℕ) : gt m (c + 1) 0 = X ^ (2 * (2 * c + 1)) * gt m c 0 := by
  unfold gt
  split_ifs with h
  · rw [← Xz_nat, ← mul_assoc, ← Xz_add (by positivity) (by positivity)]
    congr 2; push_cast; ring
  · ring

lemma gt_succ (m : ℤ) (c n : ℕ) :
    gt m (c + 1) (n + 1) = X ^ (2 * (2 * c + 1)) * gt m c (n + 1) + gt (m + 1) c n := by
  unfold gt
  have hc : ((n + 1 : ℕ) : ℤ) + m = (n : ℤ) + (m + 1) := by push_cast; ring
  rw [hc]
  split_ifs with h
  · set G := fp (-1) 4 4 ((n : ℤ) + (m + 1)).toNat
    have hF : IsUnit (fp (-1) 4 4 n) := isUnit_fp _ (by norm_num) _ _
    have hG : IsUnit G := isUnit_fp _ (by norm_num) _ _
    have hu : IsUnit (1 + -1 * X ^ (4 + 4 * n) : ℤ⟦X⟧) := isUnit_one_add_X_pow (-1) (by omega)
    rw [fp_succ]
    set u := (1 + -1 * X ^ (4 + 4 * n) : ℤ⟦X⟧)
    set D := fp (-1) 4 4 n * u * G with hDdef
    have hD : IsUnit D := (hF.mul hu).mul hG
    have i1 : Ring.inverse (fp (-1) 4 4 n * u * G) = Ring.inverse D := rfl
    have i2 : Ring.inverse (fp (-1) 4 4 n * G) = u * Ring.inverse D :=
      inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
    rw [i2]
    set E := ((n : ℤ) + (m + 1)) ^ 2 + ((n : ℤ) - c) ^ 2 with hE
    have hE0 : 0 ≤ E := by positivity
    have e1 : Xz (2 * (((n : ℤ) + (m + 1)) ^ 2 + (((n + 1 : ℕ) : ℤ) - (c + 1 : ℕ)) ^ 2)) = Xz (2 * E) := by
      congr 1; push_cast; ring
    have e2 : X ^ (2 * (2 * c + 1)) * Xz (2 * (((n : ℤ) + (m + 1)) ^ 2 + (((n + 1 : ℕ) : ℤ) - c) ^ 2)) =
        Xz (2 * E) * X ^ (4 + 4 * n) := by
      rw [← Xz_nat, ← Xz_nat, ← Xz_add (by positivity) (by positivity),
        ← Xz_add (by positivity) (by positivity)]
      congr 1; push_cast; ring
    rw [e1, ← mul_assoc, e2]
    simp only [u]; ring
  · ring

lemma gD_rec (m : ℤ) (c : ℕ) : gD m (c + 1) = X ^ (2 * (2 * c + 1)) * gD m c + gD (m + 1) c := by
  unfold gD
  rw [(summable_gt m (c + 1)).tsum_eq_zero_add, (summable_gt m c).tsum_eq_zero_add]
  simp_rw [gt_succ m c]
  have hs1 : Summable (fun n ↦ gt m c (n + 1)) := (summable_nat_add_iff 1).mpr (summable_gt m c)
  rw [Summable.tsum_add (hs1.mul_left _) (summable_gt (m + 1) c), hs1.tsum_mul_left, gt_zero]
  ring

/-- Gaussian coefficient `[c,k]` in base `Q = X⁴`. -/
noncomputable def gq (c k : ℕ) : ℤ⟦X⟧ :=
  fp (-1) 4 4 c * Ring.inverse (fp (-1) 4 4 k * fp (-1) 4 4 (c - k))

lemma gq_zero (c : ℕ) : gq c 0 = 1 := by
  unfold gq
  rw [fp_zero, one_mul, Nat.sub_zero, Ring.mul_inverse_cancel _ (isUnit_fp _ (by norm_num) _ _)]

lemma gq_self (c : ℕ) : gq c c = 1 := by
  unfold gq
  rw [Nat.sub_self, fp_zero, mul_one, Ring.mul_inverse_cancel _ (isUnit_fp _ (by norm_num) _ _)]

lemma gq_pascal (k r : ℕ) :
    gq (k + 1 + r + 1) (k + 1) = X ^ (4 * (k + 1)) * gq (k + 1 + r) (k + 1) + gq (k + 1 + r) k := by
  unfold gq
  rw [show k + 1 + r + 1 - (k + 1) = r + 1 by omega, show k + 1 + r - (k + 1) = r by omega,
    show k + 1 + r - k = r + 1 by omega, fp_succ (-1) 4 4 (k + 1 + r), fp_succ (-1) 4 4 r,
    fp_succ (-1) 4 4 k]
  set A := fp (-1) 4 4 k
  set B := fp (-1) 4 4 r
  set C := fp (-1) 4 4 (k + 1 + r)
  set ua := (1 + -1 * X ^ (4 + 4 * k) : ℤ⟦X⟧)
  set ub := (1 + -1 * X ^ (4 + 4 * r) : ℤ⟦X⟧)
  have hA : IsUnit A := isUnit_fp _ (by norm_num) _ _
  have hB : IsUnit B := isUnit_fp _ (by norm_num) _ _
  have hua : IsUnit ua := isUnit_one_add_X_pow (-1) (by omega)
  have hub : IsUnit ub := isUnit_one_add_X_pow (-1) (by omega)
  set D := A * ua * B * ub with hDdef
  have hD : IsUnit D := ((hA.mul hua).mul hB).mul hub
  have i1 : Ring.inverse (A * ua * (B * ub)) = Ring.inverse D := by rw [hDdef]; congr 1; ring
  have i2 : Ring.inverse (A * ua * B) = ub * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef])
  have i3 : Ring.inverse (A * (B * ub)) = ua * Ring.inverse D :=
    inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
  rw [i1, i2, i3]
  simp only [ua, ub]
  ring

lemma X_mul_Xz (n : ℕ) {a : ℤ} (ha : 0 ≤ a) : X ^ n * Xz a = Xz (n + a) := by
  rw [← Xz_nat, ← Xz_add (by positivity) ha]

/-- The right-hand side `∑_{k ≤ c} [c,k]_Q q^{(c-k)² + (k+m)²}`. -/
noncomputable def hq (m : ℤ) (c : ℕ) : ℤ⟦X⟧ :=
  ∑ k ∈ range (c + 1), gq c k * Xz (2 * (((c : ℤ) - k) ^ 2 + ((k : ℤ) + m) ^ 2))

lemma hq_rec (m : ℤ) (c : ℕ) : hq m (c + 1) = X ^ (2 * (2 * c + 1)) * hq m c + hq (m + 1) c := by
  unfold hq
  rw [sum_range_succ' _ (c + 1), sum_range_succ _ c, sum_range_succ' _ c, sum_range_succ _ c,
    gq_zero, gq_zero, gq_self, gq_self]
  have hmid : ∀ j ∈ range c, gq (c + 1) (j + 1) *
      Xz (2 * ((((c + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) ^ 2 + (((j + 1 : ℕ) : ℤ) + m) ^ 2)) =
      X ^ (2 * (2 * c + 1)) * (gq c (j + 1) *
        Xz (2 * (((c : ℤ) - ((j + 1 : ℕ) : ℤ)) ^ 2 + (((j + 1 : ℕ) : ℤ) + m) ^ 2))) +
      gq c j * Xz (2 * (((c : ℤ) - (j : ℤ)) ^ 2 + ((j : ℤ) + (m + 1)) ^ 2)) := by
    intro j hj
    rw [mem_range] at hj
    obtain ⟨r, rfl⟩ : ∃ r, c = j + 1 + r := ⟨c - (j + 1), by omega⟩
    rw [gq_pascal j r]
    have e1 : X ^ (4 * (j + 1)) * Xz (2 * ((((j + 1 + r + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) ^ 2 +
        (((j + 1 : ℕ) : ℤ) + m) ^ 2)) = X ^ (2 * (2 * (j + 1 + r) + 1)) *
        Xz (2 * ((((j + 1 + r : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) ^ 2 + (((j + 1 : ℕ) : ℤ) + m) ^ 2)) := by
      rw [X_mul_Xz _ (by positivity), X_mul_Xz _ (by positivity)]
      congr 1; push_cast; ring
    have e2 : Xz (2 * ((((j + 1 + r + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) ^ 2 +
        (((j + 1 : ℕ) : ℤ) + m) ^ 2)) =
        Xz (2 * ((((j + 1 + r : ℕ) : ℤ) - (j : ℤ)) ^ 2 + ((j : ℤ) + (m + 1)) ^ 2)) := by
      congr 1; push_cast; ring
    rw [add_mul, mul_assoc]
    linear_combination gq (j + 1 + r) (j + 1) * e1 + gq (j + 1 + r) j * e2
  rw [sum_congr rfl hmid, sum_add_distrib, ← mul_sum]
  have e0 : Xz (2 * ((((c + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) ^ 2 + (((0 : ℕ) : ℤ) + m) ^ 2)) =
      X ^ (2 * (2 * c + 1)) * Xz (2 * (((c : ℤ) - ((0 : ℕ) : ℤ)) ^ 2 + (((0 : ℕ) : ℤ) + m) ^ 2)) := by
    rw [X_mul_Xz _ (by positivity)]; congr 1; push_cast; ring
  have ec : Xz (2 * ((((c + 1 : ℕ) : ℤ) - ((c + 1 : ℕ) : ℤ)) ^ 2 + (((c + 1 : ℕ) : ℤ) + m) ^ 2)) =
      Xz (2 * (((c : ℤ) - (c : ℤ)) ^ 2 + ((c : ℤ) + (m + 1)) ^ 2)) := by
    congr 1; push_cast; ring
  rw [e0, ec]
  ring

lemma gD_base_nat (M : ℕ) : gD M 0 * ip (-1) 4 4 = Xz (2 * (M : ℤ) ^ 2) := by
  have hc := (cauchy (d := 4) (by norm_num) (4 * M)).mul_left
    (Xz (2 * (M : ℤ) ^ 2) * Ring.inverse (fp (-1) 4 4 M))
  have hip : ip (-1) 4 4 = fp (-1) 4 4 M * ip (-1) (4 * M + 4) 4 := by
    rw [ip_eq_fp_mul (-1) 4 (by norm_num) M, show 4 + 4 * M = 4 * M + 4 by ring]
  have hval : gD M 0 = Xz (2 * (M : ℤ) ^ 2) * Ring.inverse (fp (-1) 4 4 M) *
      Ring.inverse (ip (-1) (4 * M + 4) 4) := by
    unfold gD
    rw [← hc.tsum_eq]
    congr 1; funext n
    unfold gt cTerm
    rw [if_pos (by positivity), show (((n : ℤ) + M).toNat) = M + n by omega, fp_add,
      show 4 + 4 * M = 4 * M + 4 by ring]
    have e : Xz (2 * (((n : ℤ) + M) ^ 2 + ((n : ℤ) - ((0 : ℕ) : ℤ)) ^ 2)) =
        Xz (2 * (M : ℤ) ^ 2) * X ^ (4 * M * n + 4 * n ^ 2) := by
      rw [← Xz_nat, ← Xz_add (by positivity) (by positivity)]; congr 1; push_cast; ring
    rw [e]
    simp only [Ring.mul_inverse_rev]
    ring
  rw [hval, hip]
  have h1 : fp (-1) 4 4 M * Ring.inverse (fp (-1) 4 4 M) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_fp _ (by norm_num) _ _)
  have h2 : ip (-1) (4 * M + 4) 4 * Ring.inverse (ip (-1) (4 * M + 4) 4) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_ip _ (by omega) (by norm_num))
  linear_combination (Xz (2 * (M : ℤ) ^ 2) * (ip (-1) (4 * M + 4) 4 *
    Ring.inverse (ip (-1) (4 * M + 4) 4))) * h1 + Xz (2 * (M : ℤ) ^ 2) * h2

lemma gD_base (m : ℤ) : gD m 0 * ip (-1) 4 4 = Xz (2 * m ^ 2) := by
  rcases Int.eq_nat_or_neg m with ⟨M, rfl | rfl⟩
  · exact gD_base_nat M
  · rcases Nat.eq_zero_or_pos M with rfl | hM
    · simpa using gD_base_nat 0
    obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by omega⟩
    have hs := (summable_gt (-((K + 1 : ℕ) : ℤ)) 0)
    have h0 : ∑ i ∈ range (K + 1), gt (-((K + 1 : ℕ) : ℤ)) 0 i = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [mem_range] at hi
      unfold gt
      rw [if_neg (by push_cast; omega)]
    have hshift : (fun n ↦ gt (-((K + 1 : ℕ) : ℤ)) 0 (n + (K + 1))) = gt ((K + 1 : ℕ) : ℤ) 0 := by
      funext n
      unfold gt
      rw [if_pos (by push_cast; omega), if_pos (by positivity)]
      rw [show (((n + (K + 1) : ℕ) : ℤ) + -((K + 1 : ℕ) : ℤ)).toNat = n by push_cast; omega,
        show (((n : ℤ) + ((K + 1 : ℕ) : ℤ))).toNat = n + (K + 1) by push_cast; omega, mul_comm (fp (-1) 4 4 n)]
      congr 2; push_cast; ring
    have : gD (-((K + 1 : ℕ) : ℤ)) 0 = gD ((K + 1 : ℕ) : ℤ) 0 := by
      unfold gD
      rw [← hs.sum_add_tsum_nat_add (K + 1), h0, zero_add, hshift]
    rw [this, gD_base_nat]
    congr 1

/-- **The Durfee lemma** for general `c` (all `m ∈ ℤ`). -/
theorem durfee_general (c : ℕ) : ∀ m : ℤ, gD m c * ip (-1) 4 4 = hq m c := by
  induction c with
  | zero =>
    intro m
    rw [gD_base]
    simp [hq, gq_zero]
  | succ c ih =>
    intro m
    rw [gD_rec, hq_rec, ← ih m, ← ih (m + 1)]
    ring

end QSeries
end Ramanujan
