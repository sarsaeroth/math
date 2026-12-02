import F0

/-!
# (B3,T1), `B = 0`, end to end (G6 Theorem 1)

With `p = X`, `G(p) = (-p;p²)_∞³ (p⁴,p⁵,p⁹;p⁹)_∞` and `f₀(q) = ∑ q^{2n₁²+2n₂²+n₃²-2n₁n₂-2n₂n₃}/
((q²;q²)_{n₁}(q²;q²)_{n₂}(q;q)_{n₃})`:
`2 (p⁴;p⁴)_∞ f₀(p²) = G(p) + G(-p)` (`b3t1_B0`), i.e. `f₀(q)` is the even part of
`F(p) = G(p)/(p⁴;p⁴)_∞` (the factor `(p⁴;p⁴)_∞` is even in `p`).
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

lemma hasSum_rescale {ι : Type*} {f : ι → ℤ⟦X⟧} {g : ℤ⟦X⟧} (h : HasSum f g) (a : ℤ) :
    HasSum (fun i ↦ rescale a (f i)) (rescale a g) := by
  rw [hasSum_iff_hasSum_coeff] at h ⊢
  intro d; simp only [coeff_rescale]; exact (h d).mul_left _

lemma rescale_X_pow (n : ℕ) : rescale (-1 : ℤ) (X ^ n : ℤ⟦X⟧) = (-1) ^ n * X ^ n := by
  rw [map_pow, rescale_X, mul_pow, map_neg, map_one]

lemma neg_one_pow_sq (k : ℕ) : ((-1 : ℤ⟦X⟧)) ^ (k ^ 2) = (-1) ^ k := by
  have h := two_mul_tri_add k
  rw [show k ^ 2 = 2 * tri k + k by rw [sq]; omega, pow_add, pow_mul]; simp

lemma rescale_inverse {u : ℤ⟦X⟧} (hu : IsUnit u) (a : ℤ) :
    rescale a (Ring.inverse u) = Ring.inverse (rescale a u) := by
  have hu' : IsUnit (rescale a u) := hu.map _
  have h1 : rescale a u * rescale a (Ring.inverse u) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one]
  calc rescale a (Ring.inverse u) = Ring.inverse (rescale a u) * (rescale a u * rescale a (Ring.inverse u)) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hu', one_mul]
    _ = Ring.inverse (rescale a u) := by rw [h1, mul_one]

lemma rescale_fp_even (ε : ℤ⟦X⟧) (hε : rescale (-1 : ℤ) ε = ε) (a d n : ℕ) (ha : Even a) (hd : Even d) :
    rescale (-1 : ℤ) (fp ε a d n) = fp ε a d n := by
  unfold fp
  rw [map_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [map_add, map_one, map_mul, hε, rescale_X_pow, (ha.add (hd.mul_right i)).neg_one_pow, one_mul]

lemma rescale_one : rescale (-1 : ℤ) (1 : ℤ⟦X⟧) = 1 := map_one _
lemma rescale_neg_one : rescale (-1 : ℤ) (-1 : ℤ⟦X⟧) = -1 := by rw [map_neg, map_one]

/-- `R_{kj} = q^{j²}(-q;q)_{k+j}/((Q;Q)_k(Q;Q)_j)`, even in `p`. -/
noncomputable def rKJ (x : ℕ × ℕ) : ℤ⟦X⟧ :=
  X ^ (2 * x.2 ^ 2) * fp 1 2 2 (x.1 + x.2) * Ring.inverse (fp (-1) 4 4 x.1 * fp (-1) 4 4 x.2)

lemma rescale_rKJ (x : ℕ × ℕ) : rescale (-1 : ℤ) (rKJ x) = rKJ x := by
  unfold rKJ
  have hu : IsUnit (fp (-1) 4 4 x.1 * fp (-1) 4 4 x.2) :=
    (isUnit_fp _ (by norm_num) _ _).mul (isUnit_fp _ (by norm_num) _ _)
  rw [map_mul, map_mul, rescale_inverse hu, map_mul, rescale_X_pow,
    rescale_fp_even 1 rescale_one 2 2 _ (by decide) (by decide),
    rescale_fp_even (-1) rescale_neg_one 4 4 _ (by decide) (by decide),
    rescale_fp_even (-1) rescale_neg_one 4 4 _ (by decide) (by decide),
    (show Even (2 * x.2 ^ 2) from even_two_mul _).neg_one_pow, one_mul]

lemma wTerm_eq (x : ℕ × ℕ) : wTerm x = X ^ (x.1 ^ 2) * rKJ x := by
  unfold wTerm rKJ; rw [pow_add]; ring

lemma f0G_eq (x : ℕ × ℕ) : f0G x = rKJ x * ∑' m, thT x.1 m := by
  unfold f0G rKJ; ring

/-- `φ(p) = ∑_{n ∈ ℤ} p^{n²}` as two half-sums, and `φ(-p)`. -/
noncomputable def phiS : ℤ⟦X⟧ := (∑' n : ℕ, (X : ℤ⟦X⟧) ^ (n ^ 2)) + ∑' m : ℕ, X ^ ((m + 1) ^ 2)

lemma summable_sq_pow (s : ℕ → ℤ⟦X⟧) : Summable fun n : ℕ ↦ s n * (X : ℤ⟦X⟧) ^ (n ^ 2) := by
  apply summable_of_dvd; intro N
  filter_upwards [eventually_ge_atTop N] with n hn
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (le_trans hn (Nat.le_self_pow (by norm_num) n))) _

lemma summable_sq_pow' (s : ℕ → ℤ⟦X⟧) : Summable fun n : ℕ ↦ s n * (X : ℤ⟦X⟧) ^ ((n + 1) ^ 2) := by
  apply summable_of_dvd; intro N
  filter_upwards [eventually_ge_atTop N] with n hn
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (le_trans (by omega) (Nat.le_self_pow (by norm_num) (n + 1)))) _

lemma rescale_phiS : rescale (-1 : ℤ) phiS =
    (∑' n : ℕ, (-1) ^ n * (X : ℤ⟦X⟧) ^ (n ^ 2)) + ∑' m : ℕ, (-1) ^ (m + 1) * X ^ ((m + 1) ^ 2) := by
  unfold phiS
  have h1 := hasSum_rescale (by simpa using (summable_sq_pow (fun _ ↦ 1)).hasSum) (-1)
  have h2 := hasSum_rescale (by simpa using (summable_sq_pow' (fun _ ↦ 1)).hasSum) (-1)
  rw [map_add, h1.tsum_eq.symm, h2.tsum_eq.symm]
  congr 1
  · congr 1; funext n; rw [rescale_X_pow, neg_one_pow_sq]
  · congr 1; funext n; rw [rescale_X_pow, neg_one_pow_sq]

/-- `2 ∑_{m∈ℤ} p^{k² + (2m+k)²} = p^{k²}(φ(p) + (-1)^k φ(-p))`. -/
lemma two_theta (k : ℕ) :
    2 * ∑' m, thT k m = X ^ (k ^ 2) * (phiS + (-1) ^ k * rescale (-1 : ℤ) phiS) := by
  set g : ℤ → ℤ⟦X⟧ := fun n ↦ (if Even (n + k) then (2 : ℤ⟦X⟧) else 0) * X ^ (k ^ 2 + n.natAbs ^ 2)
    with hg
  have hpar : ∀ j : ℕ, (if Even ((j : ℤ) + k) then (2 : ℤ⟦X⟧) else 0) = 1 + (-1) ^ k * (-1) ^ j := by
    intro j
    rcases Nat.even_or_odd j with hj | hj <;> rcases Nat.even_or_odd k with hk | hk
    · rw [if_pos (by exact_mod_cast hj.add hk), hj.neg_one_pow, hk.neg_one_pow]; norm_num
    · rw [if_neg (by intro h; have := Int.even_add.mp h; simp_all [Int.even_coe_nat, ← Nat.not_odd_iff_even]),
        hj.neg_one_pow, hk.neg_one_pow]; ring
    · rw [if_neg (by intro h; have := Int.even_add.mp h; simp_all [Int.even_coe_nat, ← Nat.not_odd_iff_even]),
        hj.neg_one_pow, hk.neg_one_pow]; ring
    · rw [if_pos (by exact_mod_cast hj.add_odd hk), hj.neg_one_pow, hk.neg_one_pow]; norm_num
  have hA : HasSum g (X ^ (k ^ 2) * (phiS + (-1) ^ k * rescale (-1 : ℤ) phiS)) := by
    rw [rescale_phiS]
    unfold phiS
    have n1 := (summable_sq_pow (fun _ ↦ 1)).hasSum
    have n2 := (summable_sq_pow (fun n ↦ (-1) ^ n)).hasSum
    have m1 := (summable_sq_pow' (fun _ ↦ 1)).hasSum
    have m2 := (summable_sq_pow' (fun n ↦ (-1) ^ (n + 1))).hasSum
    simp only [one_mul] at n1 m1
    have h1' : HasSum (fun j : ℕ ↦ g j) (X ^ (k ^ 2) * ((∑' n : ℕ, (X : ℤ⟦X⟧) ^ (n ^ 2)) +
        (-1) ^ k * ∑' n : ℕ, (-1) ^ n * (X : ℤ⟦X⟧) ^ (n ^ 2))) := by
      have := (n1.add (n2.mul_left ((-1) ^ k))).mul_left (X ^ (k ^ 2))
      refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
      funext j
      simp only [hg]
      rw [hpar j, Int.natAbs_natCast, pow_add]
      ring
    have h2' : HasSum (fun j : ℕ ↦ g (-(j + 1))) (X ^ (k ^ 2) * ((∑' m : ℕ, (X : ℤ⟦X⟧) ^ ((m + 1) ^ 2)) +
        (-1) ^ k * ∑' m : ℕ, (-1) ^ (m + 1) * (X : ℤ⟦X⟧) ^ ((m + 1) ^ 2))) := by
      have := (m1.add (m2.mul_left ((-1) ^ k))).mul_left (X ^ (k ^ 2))
      refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
      funext j
      simp only [hg]
      have e1 : (Even (-((j : ℤ) + 1) + k)) ↔ Even (((j + 1 : ℕ) : ℤ) + k) := by
        rw [show -((j : ℤ) + 1) + k = (((j + 1 : ℕ) : ℤ) + k) - 2 * ((j : ℤ) + 1) by push_cast; ring,
          Int.even_sub]
        simp [even_two_mul]
      have e2 : (-((j : ℤ) + 1)).natAbs = j + 1 := by omega
      rw [if_congr e1 rfl rfl, hpar (j + 1), e2, pow_add]
      ring
    have := HasSum.of_nat_of_neg_add_one (f := g) h1' h2'
    refine (congrArg (fun v ↦ HasSum g v) ?_).mp this
    ring
  have hB : HasSum (fun m : ℤ ↦ 2 * thT k m) (X ^ (k ^ 2) * (phiS + (-1) ^ k * rescale (-1 : ℤ) phiS)) := by
    have hinj : Function.Injective (fun m : ℤ ↦ 2 * m + k) := fun a b h ↦ by simp at h; omega
    have hout : ∀ n ∉ Set.range (fun m : ℤ ↦ 2 * m + k), g n = 0 := by
      intro n hn
      simp only [hg]
      rw [if_neg, zero_mul]
      rintro ⟨r, hr⟩
      exact hn ⟨r - k, by simp only; omega⟩
    have := (hinj.hasSum_iff hout).mpr hA
    refine (congrArg (fun f ↦ HasSum f _) ?_).mp this
    funext m
    simp only [Function.comp, hg, thT, Xz]
    rw [if_pos ⟨m + k, by ring⟩]
    congr 1
    have h := Int.natAbs_sq (2 * m + k)
    have : (2 * (m ^ 2 + ((k : ℤ) + m) ^ 2)).toNat = k ^ 2 + (2 * m + k).natAbs ^ 2 := by
      have : ((k ^ 2 + (2 * m + k).natAbs ^ 2 : ℕ) : ℤ) = 2 * (m ^ 2 + ((k : ℤ) + m) ^ 2) := by
        push_cast; rw [sq_abs]; ring
      omega
    rw [this]
  rw [← hB.tsum_eq, (summable_thT k).tsum_mul_left]

lemma ip_one_eq_tprod' (a d : ℕ) : ip 1 a d = ∏' i, (1 + (X : ℤ⟦X⟧) ^ (a + d * i)) := by
  unfold ip; simp only [one_mul]

lemma ip_neg_one_eq_tprod' (a d : ℕ) : ip (-1) a d = ∏' i, (1 - (X : ℤ⟦X⟧) ^ (a + d * i)) := by
  unfold ip; congr 1; funext i; ring

/-- **(B₃,T₁), `B = 0`** in `ip`-form: `2 (p⁴;p⁴)_∞ f₀(p²) = G(p) + G(-p)`. -/
theorem b3t1_B0_ip :
    2 * (ip (-1) 4 4 * ∑' x, f0C x) =
      ip 1 1 2 ^ 3 * (ip (-1) 4 9 * ip (-1) 5 9 * ip (-1) 9 9) +
        rescale (-1 : ℤ) (ip 1 1 2 ^ 3 * (ip (-1) 4 9 * ip (-1) 5 9 * ip (-1) 9 9)) := by
  set Th := ip (-1) 4 9 * ip (-1) 5 9 * ip (-1) 9 9
  set Wv := ip 1 1 2 * (Th * Ring.inverse (ip (-1) 2 2)) with hWv
  have hW : HasSum wTerm Wv := W00_product
  have hrW := hasSum_rescale hW (-1)
  have H := (hW.mul_right phiS).add (hrW.mul_right (rescale (-1 : ℤ) phiS))
  have hF := (f0_durfee).mul_left 2
  have e : (fun x ↦ wTerm x * phiS + rescale (-1 : ℤ) (wTerm x) * rescale (-1 : ℤ) phiS) =
      fun x ↦ 2 * f0G x := by
    funext x
    rw [wTerm_eq, f0G_eq, map_mul, rescale_rKJ, rescale_X_pow, neg_one_pow_sq]
    linear_combination (-rKJ x) * two_theta x.1
  rw [e] at H
  have hphi : phiS = ip 1 1 2 * ip 1 1 2 * ip (-1) 2 2 := gauss_phi.symm
  have hG : Wv * phiS = ip 1 1 2 ^ 3 * Th := by
    rw [hphi, hWv]
    have hu : ip (-1) 2 2 * Ring.inverse (ip (-1) 2 2) = 1 :=
      Ring.mul_inverse_cancel _ (isUnit_ip _ (by norm_num) (by norm_num))
    linear_combination (ip 1 1 2 ^ 3 * Th) * hu
  rw [hF.unique H, ← map_mul, hG]

/-- **(B₃,T₁), `B = 0`** (G6 Theorem 1; preprint Theorem `thm:B3T1`, case `N₄`), explicit form.
With `p = X`:
`2 (p⁴;p⁴)_∞ ∑_{n∈ℕ³} p^{2(2n₁²+2n₂²+n₃²-2n₁n₂-2n₂n₃)}/((p⁴;p⁴)_{n₁}(p⁴;p⁴)_{n₂}(p²;p²)_{n₃})
  = G(p) + G(-p)`, `G(p) = (-p;p²)_∞³ (p⁴,p⁵,p⁹;p⁹)_∞`; i.e. `f₀(q)` is the even part (in
`p = q^{1/2}`) of `(-p;p²)³_∞(p⁴,p⁵,p⁹;p⁹)_∞/(p⁴;p⁴)_∞`. -/
theorem b3t1_B0 :
    2 * ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (4 + 4 * i))) * ∑' n : ℕ × ℕ × ℕ,
        (X : ℤ⟦X⟧) ^ (2 * (2 * (n.1 : ℤ) ^ 2 + 2 * (n.2.1 : ℤ) ^ 2 + (n.2.2 : ℤ) ^ 2 -
          2 * n.1 * n.2.1 - 2 * n.2.1 * n.2.2)).toNat *
        Ring.inverse ((∏ i ∈ range n.1, (1 - X ^ (4 * (i + 1)))) *
          (∏ i ∈ range n.2.1, (1 - X ^ (4 * (i + 1)))) * (∏ i ∈ range n.2.2, (1 - X ^ (2 * (i + 1))))))
      = (∏' i, (1 + (X : ℤ⟦X⟧) ^ (1 + 2 * i))) ^ 3 * ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (4 + 9 * i))) *
          (∏' i, (1 - (X : ℤ⟦X⟧) ^ (5 + 9 * i))) * (∏' i, (1 - (X : ℤ⟦X⟧) ^ (9 + 9 * i)))) +
        rescale (-1 : ℤ) ((∏' i, (1 + (X : ℤ⟦X⟧) ^ (1 + 2 * i))) ^ 3 *
          ((∏' i, (1 - (X : ℤ⟦X⟧) ^ (4 + 9 * i))) * (∏' i, (1 - (X : ℤ⟦X⟧) ^ (5 + 9 * i))) *
            (∏' i, (1 - (X : ℤ⟦X⟧) ^ (9 + 9 * i))))) := by
  simp only [← ip_one_eq_tprod', ← ip_neg_one_eq_tprod']
  rw [← b3t1_B0_ip]
  congr 2
  let e : ℕ × ℕ × ℕ ≃ ℕ × ℕ × ℕ :=
    { toFun := fun n ↦ (n.2.2, n.1, n.2.1), invFun := fun x ↦ (x.2.1, x.2.2, x.1),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← e.tsum_eq f0C]
  congr 1
  funext n
  obtain ⟨n1, n2, n3⟩ := n
  simp only [e, Equiv.coe_fn_mk, f0C, pF, Xz]
  rw [fp_neg_one_eq 4, fp_neg_one_eq 4, fp_neg_one_eq 2]
  have ex : (2 * (2 * (n1 : ℤ) ^ 2 + 2 * (n2 : ℤ) ^ 2 + (n3 : ℤ) ^ 2 - 2 * n1 * n2 - 2 * n2 * n3)).toNat =
      (2 * ((n1 : ℤ) ^ 2 + ((n1 : ℤ) - n2) ^ 2 + ((n2 : ℤ) - n3) ^ 2)).toNat := by
    congr 1; ring
  rw [ex, Ring.mul_inverse_rev ((∏ i ∈ range n1, (1 - (X : ℤ⟦X⟧) ^ (4 * (i + 1)))) *
    ∏ i ∈ range n2, (1 - (X : ℤ⟦X⟧) ^ (4 * (i + 1))))]
  ring

end QSeries
end Ramanujan
