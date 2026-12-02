import F0

/-!
# The general-`c` Durfee lemma in base `x = X` (for `(C3,T1)`, `q = X`)

The preprint's Lemma `lem:durfee` in base `x = q`. Since `x^{1/2}` is not available here, the
normalising factor is `x^{⌈(m²+c²)/2⌉}` instead of `x^{(m²+c²)/2}`:
with `hf u v = ⌈(u² + v²)/2⌉ = (u² + v² + (u+v) mod 2)/2`,

`G_m(c) = ∑_{n ≥ 0, n+m ≥ 0} x^{hf(n+m, n-c)}/((x;x)_n (x;x)_{n+m})`,
`(x;x)_∞ G_m(c) = ∑_{k ≤ c} [c,k]_x x^{hf(c-k, k+m)}` (`durfeeC_general`).

Both sides satisfy `F_m(c+1) = x^{c+1-δ} F_m(c) + F_{m+1}(c)`, `δ = (m+c) mod 2`.
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

lemma sq_emod_two (m : ℤ) : m ^ 2 % 2 = m % 2 := by
  rcases Int.even_or_odd' m with ⟨a, rfl | rfl⟩ <;> ring_nf <;> omega

/-- `hf u v = ⌈(u²+v²)/2⌉`. -/
def hf (u v : ℤ) : ℤ := (u ^ 2 + v ^ 2 + (u + v) % 2) / 2

lemma two_hf (u v : ℤ) : 2 * hf u v = u ^ 2 + v ^ 2 + (u + v) % 2 := by
  unfold hf
  have hu := sq_emod_two u
  have hv := sq_emod_two v
  omega

lemma hf_nonneg (u v : ℤ) : 0 ≤ hf u v := by
  have h := two_hf u v
  have h1 := sq_nonneg u
  have h2 := sq_nonneg v
  have h3 : 0 ≤ (u + v) % 2 := by omega
  linarith

lemma hf_comm (u v : ℤ) : hf u v = hf v u := by
  unfold hf; rw [add_comm (u ^ 2), add_comm u]

/-- The recursion exponent `c + 1 - (m+c) mod 2`. -/
def rc (m : ℤ) (c : ℕ) : ℤ := c + 1 - (m + c) % 2

lemma rc_nonneg (m : ℤ) (c : ℕ) : 0 ≤ rc m c := by unfold rc; omega

/-- Terms of `G_m(c)`. -/
noncomputable def gtC (m : ℤ) (c n : ℕ) : ℤ⟦X⟧ :=
  if 0 ≤ (n : ℤ) + m then
    Xz (hf ((n : ℤ) + m) ((n : ℤ) - c)) *
      Ring.inverse (fp (-1) 1 1 n * fp (-1) 1 1 ((n : ℤ) + m).toNat)
  else 0

lemma summable_gtC (m : ℤ) (c : ℕ) : Summable (gtC m c) := by
  apply summable_of_dvd
  intro N
  filter_upwards [eventually_ge_atTop (2 * N + c)] with n hn
  unfold gtC
  split_ifs
  · apply dvd_mul_of_dvd_left
    unfold Xz
    apply pow_dvd_pow
    have h := two_hf ((n : ℤ) + m) ((n : ℤ) - c)
    have h1 : (2 * N : ℤ) ≤ (n : ℤ) - c := by omega
    have h2 : (n : ℤ) - c ≤ ((n : ℤ) - c) ^ 2 := by nlinarith
    have h3 := sq_nonneg ((n : ℤ) + m)
    have h4 : 0 ≤ ((n : ℤ) + m + ((n : ℤ) - c)) % 2 := by omega
    omega
  · exact dvd_zero _

noncomputable def gDC (m : ℤ) (c : ℕ) : ℤ⟦X⟧ := ∑' n, gtC m c n

lemma Xz_mul_Xz {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Xz a * Xz b = Xz (a + b) :=
  (Xz_add ha hb).symm

lemma gtC_zero (m : ℤ) (c : ℕ) : gtC m (c + 1) 0 = Xz (rc m c) * gtC m c 0 := by
  unfold gtC
  split_ifs with h
  · rw [← mul_assoc, Xz_mul_Xz (rc_nonneg m c) (hf_nonneg _ _)]
    congr 2
    have h1 := two_hf (((0 : ℕ) : ℤ) + m) (((0 : ℕ) : ℤ) - ((c + 1 : ℕ) : ℤ))
    have h2 := two_hf (((0 : ℕ) : ℤ) + m) (((0 : ℕ) : ℤ) - (c : ℤ))
    unfold rc
    push_cast at h1 h2 ⊢
    have p : (0 + m + (0 - ((c : ℤ) + 1))) % 2 = 1 - (0 + m + (0 - (c : ℤ))) % 2 := by omega
    have p2 : (0 + m + (0 - (c : ℤ))) % 2 = (m + c) % 2 := by omega
    nlinarith
  · ring

lemma gtC_succ (m : ℤ) (c n : ℕ) :
    gtC m (c + 1) (n + 1) = Xz (rc m c) * gtC m c (n + 1) + gtC (m + 1) c n := by
  unfold gtC
  have hc : ((n + 1 : ℕ) : ℤ) + m = (n : ℤ) + (m + 1) := by push_cast; ring
  rw [hc]
  split_ifs with h
  · set G := fp (-1) 1 1 ((n : ℤ) + (m + 1)).toNat
    have hF : IsUnit (fp (-1) 1 1 n) := isUnit_fp _ (by norm_num) _ _
    have hG : IsUnit G := isUnit_fp _ (by norm_num) _ _
    have hu : IsUnit (1 + -1 * X ^ (1 + 1 * n) : ℤ⟦X⟧) := isUnit_one_add_X_pow (-1) (by omega)
    rw [fp_succ]
    set u := (1 + -1 * X ^ (1 + 1 * n) : ℤ⟦X⟧)
    set D := fp (-1) 1 1 n * u * G with hDdef
    have hD : IsUnit D := (hF.mul hu).mul hG
    have i2 : Ring.inverse (fp (-1) 1 1 n * G) = u * Ring.inverse D :=
      inverse_eq_mul_inverse hD (by rw [hDdef]; ring)
    rw [i2]
    set E := hf ((n : ℤ) + (m + 1)) ((n : ℤ) - c) with hE
    have e1 : Xz (hf ((n : ℤ) + (m + 1)) (((n + 1 : ℕ) : ℤ) - (c + 1 : ℕ))) = Xz E := by
      congr 2; push_cast; ring
    have e2 : Xz (rc m c) * Xz (hf ((n : ℤ) + (m + 1)) (((n + 1 : ℕ) : ℤ) - c)) =
        Xz E * X ^ (1 + 1 * n) := by
      rw [Xz_mul_Xz (rc_nonneg m c) (hf_nonneg _ _), ← Xz_nat, Xz_mul_Xz (hf_nonneg _ _) (by positivity)]
      congr 1
      have h1 := two_hf ((n : ℤ) + (m + 1)) (((n + 1 : ℕ) : ℤ) - c)
      have h2 := two_hf ((n : ℤ) + (m + 1)) ((n : ℤ) - c)
      unfold rc
      push_cast at h1 h2 ⊢
      have p : ((n : ℤ) + (m + 1) + ((n : ℤ) + 1 - c)) % 2 = (m + c) % 2 := by omega
      have p2 : ((n : ℤ) + (m + 1) + ((n : ℤ) - c)) % 2 = 1 - (m + c) % 2 := by omega
      nlinarith
    rw [e1, ← mul_assoc, e2]
    simp only [u]; ring
  · ring

lemma gDC_rec (m : ℤ) (c : ℕ) : gDC m (c + 1) = Xz (rc m c) * gDC m c + gDC (m + 1) c := by
  unfold gDC
  rw [(summable_gtC m (c + 1)).tsum_eq_zero_add, (summable_gtC m c).tsum_eq_zero_add]
  simp_rw [gtC_succ m c]
  have hs1 : Summable (fun n ↦ gtC m c (n + 1)) := (summable_nat_add_iff 1).mpr (summable_gtC m c)
  rw [Summable.tsum_add (hs1.mul_left _) (summable_gtC (m + 1) c), hs1.tsum_mul_left, gtC_zero]
  ring

/-- Gaussian coefficient `[c,k]` in base `x = X`. -/
noncomputable def gqC (c k : ℕ) : ℤ⟦X⟧ :=
  fp (-1) 1 1 c * Ring.inverse (fp (-1) 1 1 k * fp (-1) 1 1 (c - k))

lemma gqC_zero (c : ℕ) : gqC c 0 = 1 := by
  unfold gqC
  rw [fp_zero, one_mul, Nat.sub_zero, Ring.mul_inverse_cancel _ (isUnit_fp _ (by norm_num) _ _)]

lemma gqC_self (c : ℕ) : gqC c c = 1 := by
  unfold gqC
  rw [Nat.sub_self, fp_zero, mul_one, Ring.mul_inverse_cancel _ (isUnit_fp _ (by norm_num) _ _)]

lemma gqC_pascal (k r : ℕ) :
    gqC (k + 1 + r + 1) (k + 1) = X ^ (k + 1) * gqC (k + 1 + r) (k + 1) + gqC (k + 1 + r) k := by
  unfold gqC
  rw [show k + 1 + r + 1 - (k + 1) = r + 1 by omega, show k + 1 + r - (k + 1) = r by omega,
    show k + 1 + r - k = r + 1 by omega, fp_succ (-1) 1 1 (k + 1 + r), fp_succ (-1) 1 1 r,
    fp_succ (-1) 1 1 k]
  set A := fp (-1) 1 1 k
  set B := fp (-1) 1 1 r
  set C := fp (-1) 1 1 (k + 1 + r)
  set ua := (1 + -1 * X ^ (1 + 1 * k) : ℤ⟦X⟧)
  set ub := (1 + -1 * X ^ (1 + 1 * r) : ℤ⟦X⟧)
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

/-- The right-hand side `∑_{k ≤ c} [c,k]_x x^{hf(c-k, k+m)}`. -/
noncomputable def hqC (m : ℤ) (c : ℕ) : ℤ⟦X⟧ :=
  ∑ k ∈ range (c + 1), gqC c k * Xz (hf ((c : ℤ) - k) ((k : ℤ) + m))

lemma hqC_rec (m : ℤ) (c : ℕ) : hqC m (c + 1) = Xz (rc m c) * hqC m c + hqC (m + 1) c := by
  unfold hqC
  rw [sum_range_succ' _ (c + 1), sum_range_succ _ c, sum_range_succ' _ c, sum_range_succ _ c,
    gqC_zero, gqC_zero, gqC_self, gqC_self]
  have hmid : ∀ j ∈ range c, gqC (c + 1) (j + 1) *
      Xz (hf (((c + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) (((j + 1 : ℕ) : ℤ) + m)) =
      Xz (rc m c) * (gqC c (j + 1) * Xz (hf ((c : ℤ) - ((j + 1 : ℕ) : ℤ)) (((j + 1 : ℕ) : ℤ) + m))) +
      gqC c j * Xz (hf ((c : ℤ) - (j : ℤ)) ((j : ℤ) + (m + 1))) := by
    intro j hj
    rw [mem_range] at hj
    obtain ⟨r, rfl⟩ : ∃ r, c = j + 1 + r := ⟨c - (j + 1), by omega⟩
    rw [gqC_pascal j r]
    have e1 : X ^ (j + 1) * Xz (hf ((((j + 1 + r + 1 : ℕ) : ℤ)) - ((j + 1 : ℕ) : ℤ))
        (((j + 1 : ℕ) : ℤ) + m)) = Xz (rc m (j + 1 + r)) *
        Xz (hf (((j + 1 + r : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) (((j + 1 : ℕ) : ℤ) + m)) := by
      rw [← Xz_nat, Xz_mul_Xz (by positivity) (hf_nonneg _ _),
        Xz_mul_Xz (rc_nonneg _ _) (hf_nonneg _ _)]
      congr 1
      have h1 := two_hf ((((j + 1 + r + 1 : ℕ) : ℤ)) - ((j + 1 : ℕ) : ℤ)) (((j + 1 : ℕ) : ℤ) + m)
      have h2 := two_hf (((j + 1 + r : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) (((j + 1 : ℕ) : ℤ) + m)
      unfold rc
      push_cast at h1 h2 ⊢
      have p : ((j : ℤ) + 1 + r + 1 - (j + 1) + (j + 1 + m)) % 2 =
        1 - (m + (j + 1 + r)) % 2 := by omega
      have p2 : ((j : ℤ) + 1 + r - (j + 1) + (j + 1 + m)) % 2 = (m + (j + 1 + r)) % 2 := by omega
      nlinarith
    have e2 : Xz (hf ((((j + 1 + r + 1 : ℕ) : ℤ)) - ((j + 1 : ℕ) : ℤ)) (((j + 1 : ℕ) : ℤ) + m)) =
        Xz (hf (((j + 1 + r : ℕ) : ℤ) - (j : ℤ)) ((j : ℤ) + (m + 1))) := by
      congr 2 <;> push_cast <;> ring
    rw [add_mul, mul_assoc]
    linear_combination gqC (j + 1 + r) (j + 1) * e1 + gqC (j + 1 + r) j * e2
  rw [sum_congr rfl hmid, sum_add_distrib, ← mul_sum]
  have e0 : Xz (hf (((c + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) (((0 : ℕ) : ℤ) + m)) =
      Xz (rc m c) * Xz (hf ((c : ℤ) - ((0 : ℕ) : ℤ)) (((0 : ℕ) : ℤ) + m)) := by
    rw [Xz_mul_Xz (rc_nonneg _ _) (hf_nonneg _ _)]
    congr 1
    have h1 := two_hf (((c + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) (((0 : ℕ) : ℤ) + m)
    have h2 := two_hf ((c : ℤ) - ((0 : ℕ) : ℤ)) (((0 : ℕ) : ℤ) + m)
    unfold rc
    push_cast at h1 h2 ⊢
    have p : ((c : ℤ) + 1 - 0 + (0 + m)) % 2 = 1 - (m + c) % 2 := by omega
    have p2 : ((c : ℤ) - 0 + (0 + m)) % 2 = (m + c) % 2 := by omega
    nlinarith
  have ec : Xz (hf (((c + 1 : ℕ) : ℤ) - ((c + 1 : ℕ) : ℤ)) (((c + 1 : ℕ) : ℤ) + m)) =
      Xz (hf ((c : ℤ) - (c : ℤ)) ((c : ℤ) + (m + 1))) := by
    congr 2 <;> push_cast <;> ring
  rw [e0, ec]
  ring

lemma gDC_base_nat (M : ℕ) : gDC M 0 * ip (-1) 1 1 = Xz (hf 0 M) := by
  have hc := (cauchy (d := 1) (by norm_num) M).mul_left
    (Xz (hf 0 M) * Ring.inverse (fp (-1) 1 1 M))
  have hip : ip (-1) 1 1 = fp (-1) 1 1 M * ip (-1) (M + 1) 1 := by
    rw [ip_eq_fp_mul (-1) 1 (by norm_num) M, show 1 + 1 * M = M + 1 by ring]
  have hval : gDC M 0 = Xz (hf 0 M) * Ring.inverse (fp (-1) 1 1 M) *
      Ring.inverse (ip (-1) (M + 1) 1) := by
    unfold gDC
    rw [← hc.tsum_eq]
    congr 1; funext n
    unfold gtC cTerm
    rw [if_pos (by positivity), show (((n : ℤ) + M).toNat) = M + n by omega, fp_add,
      show 1 + 1 * M = M + 1 by ring]
    have e : Xz (hf ((n : ℤ) + M) ((n : ℤ) - ((0 : ℕ) : ℤ))) =
        Xz (hf 0 M) * X ^ (M * n + 1 * n ^ 2) := by
      rw [← Xz_nat, Xz_mul_Xz (hf_nonneg _ _) (by positivity)]
      congr 1
      have h1 := two_hf ((n : ℤ) + M) ((n : ℤ) - ((0 : ℕ) : ℤ))
      have h2 := two_hf 0 M
      push_cast at h1 h2 ⊢
      have p : ((n : ℤ) + M + (n - 0)) % 2 = (0 + (M : ℤ)) % 2 := by omega
      nlinarith
    rw [e]
    simp only [Ring.mul_inverse_rev]
    ring
  rw [hval, hip]
  have h1 : fp (-1) 1 1 M * Ring.inverse (fp (-1) 1 1 M) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_fp _ (by norm_num) _ _)
  have h2 : ip (-1) (M + 1) 1 * Ring.inverse (ip (-1) (M + 1) 1) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_ip _ (by omega) (by norm_num))
  linear_combination (Xz (hf 0 M) * (ip (-1) (M + 1) 1 *
    Ring.inverse (ip (-1) (M + 1) 1))) * h1 + Xz (hf 0 M) * h2

lemma gDC_base (m : ℤ) : gDC m 0 * ip (-1) 1 1 = Xz (hf 0 m) := by
  rcases Int.eq_nat_or_neg m with ⟨M, rfl | rfl⟩
  · exact gDC_base_nat M
  · rcases Nat.eq_zero_or_pos M with rfl | hM
    · simpa using gDC_base_nat 0
    obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by omega⟩
    have hs := (summable_gtC (-((K + 1 : ℕ) : ℤ)) 0)
    have h0 : ∑ i ∈ range (K + 1), gtC (-((K + 1 : ℕ) : ℤ)) 0 i = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [mem_range] at hi
      unfold gtC
      rw [if_neg (by push_cast; omega)]
    have hshift : (fun n ↦ gtC (-((K + 1 : ℕ) : ℤ)) 0 (n + (K + 1))) = gtC ((K + 1 : ℕ) : ℤ) 0 := by
      funext n
      unfold gtC
      rw [if_pos (by push_cast; omega), if_pos (by positivity)]
      rw [show (((n + (K + 1) : ℕ) : ℤ) + -((K + 1 : ℕ) : ℤ)).toNat = n by push_cast; omega,
        show (((n : ℤ) + ((K + 1 : ℕ) : ℤ))).toNat = n + (K + 1) by push_cast; omega,
        mul_comm (fp (-1) 1 1 n), hf_comm]
      congr 3; push_cast; ring
    have : gDC (-((K + 1 : ℕ) : ℤ)) 0 = gDC ((K + 1 : ℕ) : ℤ) 0 := by
      unfold gDC
      rw [← hs.sum_add_tsum_nat_add (K + 1), h0, zero_add, hshift]
    rw [this, gDC_base_nat]
    congr 1
    unfold hf
    rw [neg_sq]
    congr 2
    omega

/-- **The Durfee lemma in base `x = X`**, all `c ≥ 0`, all `m ∈ ℤ` (normalised by `x^{⌈(m²+c²)/2⌉}`). -/
theorem durfeeC_general (c : ℕ) : ∀ m : ℤ, gDC m c * ip (-1) 1 1 = hqC m c := by
  induction c with
  | zero =>
    intro m
    rw [gDC_base]
    simp [hqC, gqC_zero]
  | succ c ih =>
    intro m
    rw [gDC_rec, hqC_rec, ← ih m, ← ih (m + 1)]
    ring

end QSeries
end Ramanujan
