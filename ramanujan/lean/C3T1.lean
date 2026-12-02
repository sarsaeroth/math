import UVC

/-!
# (C3,T1), `B = 0`, end to end (preprint Theorem `thm:C3T1`, `a = 4`)

With `q = X` and
`f₀(q) = ∑_{n∈ℕ³} q^{n₁²+n₂²+2n₃²-n₁n₂-2n₂n₃}/((q;q)_{n₁}(q;q)_{n₂}(q²;q²)_{n₃})`:

`(q;q)_∞ f₀(q) = (-q;q²)³_∞ (q¹⁶,q²⁰,q³⁶;q³⁶)_∞ + 2q (-q²;q²)³_∞ T(q)`,
`T(q) = ∑_{m∈ℤ} (-1)^{m(m+1)/2} q^{(9m²+7m)/2}
      = ∑_{n≥0} (-1)^{n(n+1)/2} (q^{(9n²+7n)/2} + q^{(9n²+11n+2)/2})` (`c3t1_B0`).

Equivalently (dividing by `φ(q) = (-q;q²)²_∞(q²;q²)_∞`, `Ψ(q) = 2(-q²;q²)²_∞(q²;q²)_∞`):
`(q;q)_∞ f₀ = φ(q)(-q;q²)_∞Θ₄(q⁴)/(q²;q²)_∞ + qΨ(q)(-q²;q²)_∞T(q)/(q²;q²)_∞` (`c3t1_B0_phiPsi`).
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

/-- `Ψ(q) = ∑_{r∈ℤ} q^{r²+r} = 2(-q²;q²)²_∞(q²;q²)_∞` (Jacobi's triple product). -/
theorem psiS_product : psiS = 2 * (ip 1 2 2 ^ 2 * ip (-1) 2 2) := by
  have h := jacobiTripleProduct 1 (by ring) 2 0 (by norm_num)
  simp only [one_pow, one_mul, add_zero, zero_mul, zero_add] at h
  have h0 : ip 1 0 2 = 2 * ip 1 2 2 := by
    rw [ip_eq_mul 1 0 two_pos]; norm_num
  have e1 : (fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (2 * n + 2 * tri n)) = fun n ↦ X ^ (n ^ 2 + n) := by
    funext n; congr 1; have := two_tri_add n; omega
  have e2 : (fun m : ℕ ↦ (X : ℤ⟦X⟧) ^ (2 * tri (m + 1))) = fun n ↦ X ^ (n ^ 2 + n) := by
    funext n; congr 1; have := two_tri_add n; rw [tri_succ]; omega
  rw [e1, e2, h0] at h
  unfold psiS
  linear_combination -h

/-- **(C₃,T₁), `B = 0`**, in `ip`-form:
`(q;q)_∞ f₀ = (-q;q²)³_∞ Θ₄(q⁴) + 2q(-q²;q²)³_∞ T(q)`. -/
theorem c3t1_B0_ip :
    ip (-1) 1 1 * ∑' x, f0CC x =
      ip 1 1 2 ^ 3 * (ip (-1) 16 36 * ip (-1) 20 36 * ip (-1) 36 36) +
        2 * X * ip 1 2 2 ^ 3 * ∑' n, tT n := by
  rw [f0C3_durfee, U_product.tsum_eq, V_product.tsum_eq, psiS_product]
  have hphi : phiS = ip 1 1 2 * ip 1 1 2 * ip (-1) 2 2 := gauss_phi.symm
  rw [hphi]
  have hu : ip (-1) 2 2 * Ring.inverse (ip (-1) 2 2) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_ip _ (by norm_num) (by norm_num))
  linear_combination (ip 1 1 2 ^ 3 * (ip (-1) 16 36 * ip (-1) 20 36 * ip (-1) 36 36) +
    2 * X * ip 1 2 2 ^ 3 * ∑' n, tT n) * hu

/-- The same statement with `φ` and `Ψ` kept as theta series over `ℤ`:
`(q;q)_∞ f₀ = φ(q) · (-q;q²)_∞Θ₄(q⁴)/(q²;q²)_∞ + Ψ(q) · q(-q²;q²)_∞T(q)/(q²;q²)_∞`,
with `φ(q) = ∑_{r∈ℤ} q^{r²}` and `Ψ(q) = ∑_{r∈ℤ} q^{r²+r}`. -/
theorem c3t1_B0_phiPsi :
    ip (-1) 1 1 * ∑' x, f0CC x =
      (∑' r : ℤ, Xz (r ^ 2)) * (ip 1 1 2 * (ip (-1) 16 36 * ip (-1) 20 36 * ip (-1) 36 36) *
          Ring.inverse (ip (-1) 2 2)) +
        (∑' r : ℤ, Xz (r ^ 2 + r)) * (X * ip 1 2 2 * (∑' n, tT n) * Ring.inverse (ip (-1) 2 2)) := by
  rw [f0C3_durfee, U_product.tsum_eq, V_product.tsum_eq, hasSum_phiZ.tsum_eq, hasSum_psiZ.tsum_eq]
  ring

lemma tT_explicit (n : ℕ) : tT n = (-1) ^ ((n ^ 2 + n) / 2) *
    ((X : ℤ⟦X⟧) ^ ((9 * n ^ 2 + 7 * n) / 2) + X ^ ((9 * n ^ 2 + 11 * n + 2) / 2)) := by
  unfold tT
  have h := two_tri_add n
  rw [tri_succ, show tri n + n = (n ^ 2 + n) / 2 by omega,
    show 4 * n + 4 * n ^ 2 + tri n + (2 * n + 1) = (9 * n ^ 2 + 11 * n + 2) / 2 by omega,
    show 4 * n + 4 * n ^ 2 + tri n = (9 * n ^ 2 + 7 * n) / 2 by omega]

lemma ip_neg_one_one_one : ip (-1) 1 1 = ∏' i, (1 - (X : ℤ⟦X⟧) ^ (i + 1)) := by
  rw [ip_neg_one_eq_tprod']; congr 1; funext i; ring_nf

/-- **(C₃,T₁), `B = 0`** (preprint Theorem `thm:C3T1`, `a = 4`; Sun–Wang modularity of `f^C_0`),
fully explicit. With `q = X`:
`(q;q)_∞ ∑_{n∈ℕ³} q^{n₁²+n₂²+2n₃²-n₁n₂-2n₂n₃}/((q;q)_{n₁}(q;q)_{n₂}(q²;q²)_{n₃})
  = (-q;q²)³_∞ (q¹⁶;q³⁶)_∞(q²⁰;q³⁶)_∞(q³⁶;q³⁶)_∞
    + 2q(-q²;q²)³_∞ ∑_{n≥0} (-1)^{n(n+1)/2}(q^{(9n²+7n)/2} + q^{(9n²+11n+2)/2})`.
The last sum is `∑_{m∈ℤ}(-1)^{m(m+1)/2}q^{(9m²+7m)/2}` (terms `m = n` and `m = -n-1`). -/
theorem c3t1_B0 :
    (∏' i, (1 - (X : ℤ⟦X⟧) ^ (i + 1))) * ∑' n : ℕ × ℕ × ℕ,
        (X : ℤ⟦X⟧) ^ ((n.1 : ℤ) ^ 2 + (n.2.1 : ℤ) ^ 2 + 2 * (n.2.2 : ℤ) ^ 2 -
          n.1 * n.2.1 - 2 * n.2.1 * n.2.2).toNat *
        Ring.inverse ((∏ i ∈ range n.1, (1 - X ^ (i + 1))) *
          (∏ i ∈ range n.2.1, (1 - X ^ (i + 1))) * (∏ i ∈ range n.2.2, (1 - X ^ (2 * (i + 1)))))
      = (∏' i, (1 + (X : ℤ⟦X⟧) ^ (1 + 2 * i))) ^ 3 * ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (16 + 36 * i))) *
          (∏' i, (1 - (X : ℤ⟦X⟧) ^ (20 + 36 * i))) * (∏' i, (1 - (X : ℤ⟦X⟧) ^ (36 + 36 * i)))) +
        2 * X * (∏' i, (1 + (X : ℤ⟦X⟧) ^ (2 + 2 * i))) ^ 3 *
          ∑' n : ℕ, (-1) ^ ((n ^ 2 + n) / 2) *
            ((X : ℤ⟦X⟧) ^ ((9 * n ^ 2 + 7 * n) / 2) + X ^ ((9 * n ^ 2 + 11 * n + 2) / 2)) := by
  simp only [← ip_one_eq_tprod', ← ip_neg_one_eq_tprod', ← ip_neg_one_one_one, ← tT_explicit]
  rw [← c3t1_B0_ip]
  congr 1
  let e : ℕ × ℕ × ℕ ≃ ℕ × ℕ × ℕ :=
    { toFun := fun n ↦ (n.2.2, n.1, n.2.1), invFun := fun x ↦ (x.2.1, x.2.2, x.1),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← e.tsum_eq f0CC]
  congr 1
  funext n
  obtain ⟨n1, n2, n3⟩ := n
  simp only [e, Equiv.coe_fn_mk, f0CC, pFC, Xz]
  rw [fp_neg_one_eq 1, fp_neg_one_eq 1, fp_neg_one_eq 2]
  simp only [one_mul]
  have ex : ((n1 : ℤ) ^ 2 + (n2 : ℤ) ^ 2 + 2 * (n3 : ℤ) ^ 2 - n1 * n2 - 2 * n2 * n3).toNat =
      ((n1 : ℤ) ^ 2 - n1 * n2 + (n2 : ℤ) ^ 2 - 2 * n3 * n2 + 2 * (n3 : ℤ) ^ 2).toNat := by
    congr 1; ring
  rw [ex, Ring.mul_inverse_rev ((∏ i ∈ range n1, (1 - (X : ℤ⟦X⟧) ^ (i + 1))) *
    ∏ i ∈ range n2, (1 - (X : ℤ⟦X⟧) ^ (i + 1)))]
  ring

end QSeries
end Ramanujan
