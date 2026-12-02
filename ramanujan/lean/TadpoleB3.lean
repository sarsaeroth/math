import PairP1
import BaileyLemmas

/-!
# (B3,T1): the double-sum identity of G6 (Remark) / preprint Theorem `thm:W`, case `W_{0,0}`

With `p = X`, `x = p²`:
`∑_{n} x^{n²} ∑_{k ≤ n} x^{k²} β^{(2)}_k / (x;x)_{n-k} = (p⁴,p⁵,p⁹;p⁹)_∞ / (p²;p²)_∞`,
where `β^{(2)}_k = (-1)^k p^{k²}/((p⁴;p⁴)_k(-p;p²)_k)`. Writing `n = i + k` this is
`∑_{i,k} (-1)^k p^{2i²+4ik+5k²}/((p²;p²)_i(p⁴;p⁴)_k(-p;p²)_k) = (p⁴,p⁵,p⁹;p⁹)_∞/(p²;p²)_∞`.
Proof: the base pair (P2), one chain step, Bailey's lemma and Jacobi's triple product.
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

/-- `∑_n x^{2n²} α^{(2)}_n = (p⁴,p⁵,p⁹;p⁹)_∞` at `t = p = X`. -/
theorem sum_alphaP2_theta :
    HasSum (fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (4 * n ^ 2) * alphaP2 X n)
      (ip (-1) 4 9 * ip (-1) 5 9 * ip (-1) 9 9) := by
  rw [theta9_four]
  set a : ℕ → ℤ⟦X⟧ := fun n ↦ (-1) ^ n * X ^ (4 * n + 9 * tri n) with ha
  set b : ℕ → ℤ⟦X⟧ := fun m ↦ (-1) ^ (m + 1) * X ^ (5 * (m + 1) + 9 * tri (m + 1)) with hb
  have hsa : Summable a := by
    apply summable_of_dvd; intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  have hsb : Summable b := by
    apply summable_of_dvd; intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  set g : ℕ → ℤ⟦X⟧ := fun n ↦ if n = 0 then 0 else b (n - 1) with hg
  have hgs : HasSum g (∑' m, b m) := by
    have e : (fun n ↦ g (n + 1)) = b := by
      funext n; simp only [hg]; rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    have h1 : HasSum (fun n ↦ g (n + 1)) (∑' m, b m) := by rw [e]; exact hsb.hasSum
    have h0 : g 0 = 0 := by simp only [hg, ite_true]
    have := (hasSum_nat_add_iff 1).mp h1
    rwa [sum_range_one, h0, add_zero] at this
  convert hsa.hasSum.add hgs using 1
  funext n
  simp only [ha, hg, hb, alphaP2, wt]
  have h2 := two_tri_add n
  rcases n with _ | n
  · simp
  · simp only [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    have h2' := two_tri_add (n + 1)
    have e1 : 4 * (n + 1) ^ 2 + tri (n + 1) = 4 * (n + 1) + 9 * tri (n + 1) := by nlinarith
    have e2 : 4 * (n + 1) ^ 2 + (tri (n + 1) + (n + 1)) = 5 * (n + 1) + 9 * tri (n + 1) := by
      nlinarith
    rw [← e1, ← e2]
    ring

/-- **(B3,T1) double-sum identity** (G6 Remark; `W_{0,0}` of the preprint), in iterated form:
`∑_n p^{2n²} ∑_{k≤n} p^{2k²} β^{(2)}_k/(p²;p²)_{n-k} = (p⁴,p⁵,p⁹;p⁹)_∞/(p²;p²)_∞`. -/
theorem b3t1_doubleSum :
    HasSum (fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (2 * n ^ 2) *
        ∑ k ∈ range (n + 1), X ^ (2 * k ^ 2) * betaP2 X k * Ring.inverse (fp (-1) 2 2 (n - k)))
      (ip (-1) 4 9 * ip (-1) 5 9 * ip (-1) 9 9 * Ring.inverse (ip (-1) 2 2)) := by
  have hP := pairP2 (t := X) rfl
  have hC := baileyPair_chain (s := 0) (d := 2) two_pos hP
  have hL := bailey_lemma (s := 0) (d := 2) two_pos hC
  simp only [zero_mul, zero_add] at hL
  have hT := sum_alphaP2_theta
  have : (∑' n, (X : ℤ⟦X⟧) ^ (2 * n ^ 2) * (X ^ (2 * n ^ 2) * alphaP2 X n)) =
      ip (-1) 4 9 * ip (-1) 5 9 * ip (-1) 9 9 := by
    rw [← hT.tsum_eq]
    congr 1; funext n
    rw [← mul_assoc, ← pow_add]; ring_nf
  rw [this] at hL
  rw [mul_comm]
  exact hL

/-- Rearranging the two halves of a triple-product series. -/
lemma hasSum_combo {F G : ℕ → ℤ⟦X⟧} (hF : Summable F) (hG : Summable G) :
    HasSum (fun n ↦ (if n = 0 then F 0 else G (n - 1)) + F (n + 1)) (∑' n, F n + ∑' n, G n) := by
  have h1 : HasSum (fun n ↦ F (n + 1)) (∑' n, F n - F 0) := by
    have := (hasSum_nat_add_iff' 1).mpr hF.hasSum
    simpa using this
  set g : ℕ → ℤ⟦X⟧ := fun n ↦ if n = 0 then F 0 else G (n - 1) with hg
  have e : (fun n ↦ g (n + 1)) = G := by
    funext n; simp only [hg]; rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
  have h2 : HasSum g (∑' n, G n + F 0) := by
    have := (hasSum_nat_add_iff 1).mp (show HasSum (fun n ↦ g (n + 1)) (∑' n, G n) by
      rw [e]; exact hG.hasSum)
    rwa [sum_range_one, show g 0 = F 0 by simp [hg]] at this
  convert h2.add h1 using 1
  ring

lemma summable_sign_pow (e : ℕ → ℕ) (he : ∀ n, n ≤ e n) :
    Summable fun n : ℕ ↦ ((-1 : ℤ⟦X⟧) ^ n * X ^ e n) := by
  apply summable_of_dvd; intro N
  filter_upwards [eventually_ge_atTop N] with n hn
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (le_trans hn (he n))) _

/-- **`W_{2,2}`** (G7; preprint Theorem `thm:W`), Bailey-sum form:
`∑_j x^{j²+j} ∑_{k≤j} x^{k²+k} β^{(3)}_k/(x;x)_{j-k} = Θ₁(p)/((1-p)(x²;x)_∞)`, `p = X`, `x = p²`. -/
theorem b3t1_W22_doubleSum :
    HasSum (fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (2 * n + 2 * n ^ 2) *
        ∑ k ∈ range (n + 1), X ^ (2 * k + 2 * k ^ 2) * betaP3 X k * Ring.inverse (fp (-1) 2 2 (n - k)))
      (Ring.inverse (ip (-1) (2 + 2) 2) *
        (ip (-1) 1 9 * ip (-1) 8 9 * ip (-1) 9 9 * Ring.inverse (1 - X))) := by
  have hP := pairP3 (t := X) rfl
  have hC := baileyPair_chain (s := 2) (d := 2) two_pos hP
  have hL := bailey_lemma (s := 2) (d := 2) two_pos hC
  convert hL using 2
  have hJ := jacobiTripleProduct (-1) (by ring) 1 8 (by norm_num)
  norm_num at hJ
  rw [hJ]
  set F : ℕ → ℤ⟦X⟧ := fun n ↦ (-1) ^ n * X ^ (n + 9 * tri n) with hFdef
  set G : ℕ → ℤ⟦X⟧ := fun m ↦ (-1) ^ (m + 1) * X ^ (8 * (m + 1) + 9 * tri (m + 1)) with hGdef
  have hF : Summable F := summable_sign_pow (fun n ↦ n + 9 * tri n) (fun n ↦ by omega)
  have hG : Summable G := by
    have := summable_sign_pow (fun m ↦ 8 * (m + 1) + 9 * tri (m + 1)) (fun n ↦ by omega)
    convert this.mul_left (-1) using 1; funext m; simp only [hGdef]; ring
  have hc := (hasSum_combo hF hG).mul_right (Ring.inverse (1 - X))
  rw [← hc.tsum_eq]
  congr 1; funext n
  simp only [hFdef, hGdef, alphaP3]
  have h2 := two_mul_tri_add n
  have h3 := two_mul_tri_add (n + 1)
  rcases n with _ | n
  · simp [tri]; left; ring
  · rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    have e1 : 2 * (n + 1) + 2 * (n + 1) ^ 2 + (2 * (n + 1) + 2 * (n + 1) ^ 2) + tri (n + 1) =
        8 * (n + 1) + 9 * tri (n + 1) := by nlinarith [h2]
    have e2 : 2 * (n + 1) + 2 * (n + 1) ^ 2 + (2 * (n + 1) + 2 * (n + 1) ^ 2) + tri (n + 1) +
        (1 + 2 * (n + 1)) = n + 1 + 1 + 9 * tri (n + 1 + 1) := by
      rw [tri_succ (n + 1)]; nlinarith [h2]
    rw [← e1, ← e2]
    ring

lemma sum_alphaP2 (t : ℤ⟦X⟧) (r : ℕ) :
    ∑ j ∈ range (r + 1), alphaP2 t j = (-1) ^ r * t ^ tri (r + 1) := by
  induction r with
  | zero => simp [alphaP2, wt, tri]
  | succ r ih =>
    rw [sum_range_succ, ih]
    simp only [alphaP2, wt, if_neg (Nat.succ_ne_zero r)]
    rw [tri_succ (r + 1)]
    ring

/-- **`W_{0,2}`** (G7; preprint Theorem `thm:W`), Bailey-sum form, from Lemma B applied to (P2):
`∑_j x^{j²+j} ∑_{k≤j} x^{k²} β^{(2)}_k/(x;x)_{j-k} = Θ₂(p)/((1-p²)(x²;x)_∞)`, `p = X`, `x = p²`. -/
theorem b3t1_W02_doubleSum :
    HasSum (fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ ((0 + 2) * n + 2 * n ^ 2) *
        ∑ k ∈ range (n + 1), X ^ ((0 + 2) * k + 2 * 2 * tri k) * betaP2 X k *
          Ring.inverse (fp (-1) 2 2 (n - k)))
      (Ring.inverse (ip (-1) (0 + 2 + 2) 2) *
        (ip (-1) 2 9 * ip (-1) 7 9 * ip (-1) 9 9 * Ring.inverse (1 - X ^ (0 + 2)))) := by
  have hB := baileyPair_B (s := 0) (d := 2) two_pos (pairP2 (t := X) rfl)
  have hC := baileyPairTw_chain (s := 0 + 2) (d := 2) two_pos hB
  have hL := bailey_lemma (s := 0 + 2) (d := 2) two_pos hC
  convert hL using 2
  have hJ := jacobiTripleProduct (-1) (by ring) 2 7 (by norm_num)
  norm_num at hJ
  rw [hJ]
  set F : ℕ → ℤ⟦X⟧ := fun n ↦ (-1) ^ n * X ^ (2 * n + 9 * tri n) with hFdef
  set G : ℕ → ℤ⟦X⟧ := fun m ↦ (-1) ^ (m + 1) * X ^ (7 * (m + 1) + 9 * tri (m + 1)) with hGdef
  have hF : Summable F := summable_sign_pow (fun n ↦ 2 * n + 9 * tri n) (fun n ↦ by omega)
  have hG : Summable G := by
    have := summable_sign_pow (fun m ↦ 7 * (m + 1) + 9 * tri (m + 1)) (fun n ↦ by omega)
    convert this.mul_left (-1) using 1; funext m; simp only [hGdef]; ring
  have hc := (hasSum_combo hF hG).mul_right (Ring.inverse (1 - X ^ (0 + 2)))
  rw [← hc.tsum_eq]
  congr 1; funext n
  simp only [hFdef, hGdef, sum_alphaP2]
  rcases n with _ | n
  · simp [tri]; left; ring
  · rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    have h2 := two_mul_tri_add (n + 1)
    have e1 : (0 + 2) * (n + 1) + 2 * (n + 1) ^ 2 + ((0 + 2) * (n + 1) + 2 * 2 * tri (n + 1)) +
        tri (n + 1 + 1) = 7 * (n + 1) + 9 * tri (n + 1) := by
      rw [tri_succ (n + 1)]; nlinarith [h2]
    have e2 : (0 + 2) * (n + 1) + 2 * (n + 1) ^ 2 + ((0 + 2) * (n + 1) + 2 * 2 * tri (n + 1)) +
        tri (n + 1 + 1) + (0 + 2 + 2 * 2 * (n + 1)) = 2 * (n + 1 + 1) + 9 * tri (n + 1 + 1) := by
      rw [tri_succ (n + 1)]; nlinarith [h2]
    rw [← e1, ← e2]
    ring

end QSeries
end Ramanujan
