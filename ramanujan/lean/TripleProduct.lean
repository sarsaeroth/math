import Bailey

/-!
# Jacobi's triple product for monomial arguments

In `ℤ⟦X⟧`, for `ε` with `ε² = 1` (i.e. `ε = ±1`), `q = X^c` with `c = a + a' > 0`:
$$ (-εX^a;q)_\infty (-εX^{a'};q)_\infty (q;q)_\infty
   = \sum_{n \ge 0} ε^n X^{a n + c\binom{n}{2}} + \sum_{m \ge 1} ε^m X^{a' m + c\binom{m}{2}} ,$$
i.e. `∑_{n ∈ ℤ} ε^n q^{n(n-1)/2} z^n = (-εz, -εq/z, q; q)_∞` with `z = X^a` (`jacobiTripleProduct`).

Proof: multiply the two Euler series (`eulerEps`), group the double sum by `n = k - l`, and sum each
fibre with the Cauchy/Durfee identity (`cauchy`).
-/

open PowerSeries Finset Filter
open PowerSeries.WithPiTopology

namespace Ramanujan
namespace QSeries

/-! ### Euler's identity with a sign -/

/-- `ε^n X^{a n + b n(n-1)/2} / (X^b; X^b)_n`. -/
noncomputable def eulerTermE (ε : ℤ⟦X⟧) (a b n : ℕ) : ℤ⟦X⟧ :=
  ε ^ n * X ^ (a * n + b * tri n) * Ring.inverse (fp (-1) b b n)

lemma summable_eulerTermE (ε : ℤ⟦X⟧) (a : ℕ) {b : ℕ} (hb : 0 < b) : Summable (eulerTermE ε a b) := by
  apply summable_of_dvd
  intro N
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  apply X_pow_dvd_of_eq (ε ^ n * X ^ (a * n) * Ring.inverse (fp (-1) b b n)) (e := b * tri n)
    (by unfold eulerTermE; ring)
  have := le_tri hn
  have : tri n ≤ b * tri n := Nat.le_mul_of_pos_left _ hb
  omega

lemma eulerTermE_succ (ε : ℤ⟦X⟧) (a : ℕ) {b : ℕ} (hb : 0 < b) (n : ℕ) :
    eulerTermE ε a b (n + 1) = eulerTermE ε (a + b) b (n + 1) + ε * X ^ a * eulerTermE ε (a + b) b n := by
  unfold eulerTermE
  rw [fp_succ, Ring.mul_inverse_rev, tri_succ]
  have hu : (1 + -1 * X ^ (b + b * n) : ℤ⟦X⟧) * Ring.inverse (1 + -1 * X ^ (b + b * n)) = 1 := by
    apply Ring.mul_inverse_cancel
    rw [isUnit_iff_constantCoeff]
    simp [zero_pow (show b + b * n ≠ 0 by omega)]
  linear_combination (ε ^ (n + 1) * X ^ (a * (n + 1) + b * (tri n + n)) *
    Ring.inverse (fp (-1) b b n)) * hu

lemma eulerTermE_zero (ε : ℤ⟦X⟧) (a b : ℕ) : eulerTermE ε a b 0 = 1 := by
  simp [eulerTermE, Ring.inverse_one]

lemma tsum_eulerTermE_rec (ε : ℤ⟦X⟧) (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ∑' n, eulerTermE ε a b n = (1 + ε * X ^ a) * ∑' n, eulerTermE ε (a + b) b n := by
  have hs1 := summable_eulerTermE ε a hb
  have hs2 := summable_eulerTermE ε (a + b) hb
  have hs2' := (summable_nat_add_iff 1).mpr hs2
  rw [hs1.tsum_eq_zero_add, hs2.tsum_eq_zero_add]
  simp_rw [eulerTermE_succ ε a hb]
  rw [hs2'.tsum_add (hs2.mul_left _), hs2.tsum_mul_left, hs2.tsum_eq_zero_add, eulerTermE_zero,
    eulerTermE_zero]
  ring

/-- **Euler's identity** with a sign:
`∑_n ε^n X^{a n + b n(n-1)/2}/(X^b;X^b)_n = ∏_i (1 + ε X^{a + b i})`. -/
theorem eulerEps (ε : ℤ⟦X⟧) (a : ℕ) {b : ℕ} (hb : 0 < b) : HasSum (eulerTermE ε a b) (ip ε a b) := by
  have hs : ∀ a, Summable (eulerTermE ε a b) := fun a ↦ summable_eulerTermE ε a hb
  suffices h : ∑' n, eulerTermE ε a b n = ip ε a b by
    rw [← h]
    exact (hs a).hasSum
  set D : ℕ → ℤ⟦X⟧ := fun i ↦ ∑' n, eulerTermE ε (a + b * i) b n - ip ε (a + b * i) b with hD
  have hrec : ∀ i, D i = (1 + ε * X ^ (a + b * i)) * D (i + 1) := by
    intro i
    simp only [hD]
    rw [tsum_eulerTermE_rec ε _ hb, ip_eq_mul ε _ hb, show a + b * i + b = a + b * (i + 1) by ring]
    ring
  have hdvd : ∀ i, (X : ℤ⟦X⟧) ^ i ∣ D i := by
    intro i
    have hle : i ≤ a + b * i := by
      have := Nat.le_mul_of_pos_left i hb
      omega
    apply dvd_trans (pow_dvd_pow _ hle)
    have h1 : (X : ℤ⟦X⟧) ^ (a + b * i) ∣ ∑' n, eulerTermE ε (a + b * i) b n - 1 := by
      have := X_pow_dvd_tsum_sub_zero (hs (a + b * i)) (N := a + b * i) (fun n ↦ by
        apply X_pow_dvd_of_eq (ε ^ (n + 1) * X ^ ((a + b * i) * n + b * tri (n + 1)) *
          Ring.inverse (fp (-1) b b (n + 1))) (e := a + b * i) (by unfold eulerTermE; ring) le_rfl)
      rwa [eulerTermE_zero] at this
    have h2 := ip_sub_one_dvd ε (a + b * i) hb
    simp only [hD]
    have := dvd_sub h1 h2
    rwa [sub_sub_sub_cancel_right] at this
  have := eq_zero_of_eq_mul_succ hrec hdvd
  simp only [hD, mul_zero, add_zero, sub_eq_zero] at this
  exact this

/-! ### Splitting `ℕ × ℕ` along the diagonal -/

/-- `(n, l) ↦ (n + l, l)` on the left copy, `(m, k) ↦ (k, k + m + 1)` on the right copy. -/
def dsTo : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℕ × ℕ
  | .inl p => (p.1 + p.2, p.2)
  | .inr p => (p.2, p.2 + p.1 + 1)

def dsInv (q : ℕ × ℕ) : (ℕ × ℕ) ⊕ (ℕ × ℕ) :=
  if q.2 ≤ q.1 then .inl (q.1 - q.2, q.2) else .inr (q.2 - q.1 - 1, q.1)

/-- The splitting of `ℕ × ℕ` along the diagonal. -/
def diagSplit : (ℕ × ℕ) ⊕ (ℕ × ℕ) ≃ ℕ × ℕ where
  toFun := dsTo
  invFun := dsInv
  left_inv := by
    rintro (⟨n, l⟩ | ⟨m, k⟩)
    · show dsInv (n + l, l) = Sum.inl (n, l)
      rw [dsInv, if_pos (show l ≤ n + l by omega), Nat.add_sub_cancel]
    · show dsInv (k, k + m + 1) = Sum.inr (m, k)
      rw [dsInv, if_neg (show ¬ (k + m + 1 ≤ k) by omega), show k + m + 1 - k - 1 = m by omega]
  right_inv := by
    rintro ⟨k, l⟩
    by_cases h : l ≤ k
    · show dsTo (dsInv (k, l)) = (k, l)
      rw [dsInv, if_pos h]
      show (k - l + l, l) = (k, l)
      rw [Nat.sub_add_cancel h]
    · show dsTo (dsInv (k, l)) = (k, l)
      rw [dsInv, if_neg h]
      show (k, k + (l - k - 1) + 1) = (k, l)
      congr 1; omega

/-- Finite support of a family `X^{E i} · y i` once `E` dominates the index. -/
lemma summable_of_exp_bound {ι : Type*} {f : ι → ℤ⟦X⟧} (E : ι → ℕ) (y : ι → ℤ⟦X⟧)
    (hf : ∀ i, f i = X ^ E i * y i) (hfin : ∀ m, {i | E i ≤ m}.Finite) : Summable f := by
  rw [summable_iff_summable_coeff]
  intro m
  apply summable_of_hasFiniteSupport
  apply (hfin m).subset
  intro i hi
  rw [Function.mem_support, hf, coeff_X_pow_mul'] at hi
  by_contra hc
  exact hi (if_neg hc)

lemma le_succ_of_tri_le {k m : ℕ} (h : tri k ≤ m) : k ≤ m + 1 := by
  by_contra hc
  have := le_tri (show m + 1 + 1 ≤ k by omega)
  omega

lemma finite_of_tri_le (c : ℕ) (hc : 0 < c) (E : ℕ × ℕ → ℕ)
    (hE : ∀ p, c * tri p.1 + c * tri p.2 ≤ E p) (m : ℕ) : {p : ℕ × ℕ | E p ≤ m}.Finite := by
  apply (range (m + 2) ×ˢ range (m + 2)).finite_toSet.subset
  intro p hp
  simp only [Set.mem_ofPred_eq] at hp
  have h1 := hE p
  have h2 : tri p.1 ≤ c * tri p.1 := Nat.le_mul_of_pos_left _ hc
  have h3 : tri p.2 ≤ c * tri p.2 := Nat.le_mul_of_pos_left _ hc
  have := le_succ_of_tri_le (show tri p.1 ≤ m by omega)
  have := le_succ_of_tri_le (show tri p.2 ≤ m by omega)
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
  omega

/-! ### The triple product -/

lemma two_tri_add (l : ℕ) : 2 * tri l + l = l ^ 2 := by rw [sq]; exact two_mul_tri_add l

/-- **Jacobi's triple product** for `z = X^a`, `q = X^{a+a'}` and a sign `ε` (`ε² = 1`):
`(-εX^a;q)_∞ (-εX^{a'};q)_∞ (q;q)_∞
  = ∑_{n≥0} ε^n X^{an + q-tri n} + ∑_{m≥0} ε^{m+1} X^{a'(m+1) + q-tri (m+1)}`. -/
theorem jacobiTripleProduct (ε : ℤ⟦X⟧) (hε : ε * ε = 1) (a a' : ℕ) (hc : 0 < a + a') :
    ip ε a (a + a') * ip ε a' (a + a') * ip (-1) (a + a') (a + a') =
      (∑' n, ε ^ n * X ^ (a * n + (a + a') * tri n)) +
        ∑' m, ε ^ (m + 1) * X ^ (a' * (m + 1) + (a + a') * tri (m + 1)) := by
  set c := a + a' with hcdef
  have hA := eulerEps ε a hc
  have hB := eulerEps ε a' hc
  set F : ℕ × ℕ → ℤ⟦X⟧ := fun p ↦ eulerTermE ε a c p.1 * eulerTermE ε a' c p.2 with hF
  have hεp : ∀ k, ε ^ (2 * k) = 1 := fun k ↦ by rw [pow_mul, sq, hε, one_pow]
  have hFs : Summable F := by
    apply summable_of_exp_bound (fun p ↦ a * p.1 + c * tri p.1 + (a' * p.2 + c * tri p.2))
      (fun p ↦ ε ^ p.1 * Ring.inverse (fp (-1) c c p.1) * (ε ^ p.2 * Ring.inverse (fp (-1) c c p.2)))
    · intro p; simp only [hF, eulerTermE]; ring
    · exact finite_of_tri_le c hc _ (fun p ↦ by omega)
  have hmul : HasSum F (ip ε a c * ip ε a' c) := hA.mul hB hFs
  have hU : IsUnit (ip (-1) c c) := isUnit_ip _ hc hc
  -- left part: `k = n + l`
  set P : ℕ × ℕ → ℤ⟦X⟧ := F ∘ diagSplit ∘ Sum.inl with hP
  set g1 : ℕ → ℤ⟦X⟧ := fun n ↦ ε ^ n * X ^ (a * n + c * tri n) * Ring.inverse (ip (-1) c c)
    with hg1def
  have hP1 : ∀ n, HasSum (fun l ↦ P (n, l)) (g1 n) := by
    intro n
    have hcau := (cauchy hc (c * n)).mul_left
      (ε ^ n * X ^ (a * n + c * tri n) * Ring.inverse (fp (-1) c c n))
    have hip : ip (-1) c c = fp (-1) c c n * ip (-1) (c * n + c) c := by
      rw [ip_eq_fp_mul (-1) c hc n, show c + c * n = c * n + c by ring]
    convert hcau using 1
    · funext l
      simp only [hP, hF, Function.comp, diagSplit, Equiv.coe_fn_mk, dsTo, eulerTermE,
        cTerm]
      rw [fp_add, show c + c * n = c * n + c by ring, tri_add, pow_add ε n l]
      have e1 : ε ^ l * ε ^ l = 1 := by rw [← pow_add, ← two_mul, hεp]
      have e2 : (X : ℤ⟦X⟧) ^ (a * (n + l) + c * (tri n + tri l + n * l)) * X ^ (a' * l + c * tri l) =
          X ^ (a * n + c * tri n) * X ^ (c * n * l + c * l ^ 2) := by
        rw [← pow_add, ← pow_add]
        congr 1
        have h := two_tri_add l
        rw [hcdef]
        zify at h ⊢
        linear_combination ((a : ℤ) + a') * h
      simp only [Ring.mul_inverse_rev]
      linear_combination (ε ^ n * Ring.inverse (fp (-1) (c * n + c) c l) *
        Ring.inverse (fp (-1) c c n) * Ring.inverse (fp (-1) c c l) *
        (X ^ (a * (n + l) + c * (tri n + tri l + n * l)) * X ^ (a' * l + c * tri l))) * e1 +
        (ε ^ n * Ring.inverse (fp (-1) c c n) * Ring.inverse (fp (-1) (c * n + c) c l) *
          Ring.inverse (fp (-1) c c l)) * e2
    · simp only [hg1def]; rw [hip, Ring.mul_inverse_rev]; ring
  have hPs : Summable P := by
    apply summable_of_exp_bound (fun p ↦ a * (p.1 + p.2) + c * tri (p.1 + p.2) + (a' * p.2 + c * tri p.2))
      (fun p ↦ ε ^ (p.1 + p.2) * Ring.inverse (fp (-1) c c (p.1 + p.2)) *
        (ε ^ p.2 * Ring.inverse (fp (-1) c c p.2)))
    · intro p
      simp only [hP, hF, Function.comp, diagSplit, Equiv.coe_fn_mk, dsTo, eulerTermE]
      ring
    · apply finite_of_tri_le c hc
      intro p
      have := tri_add p.1 p.2
      have : c * tri (p.1 + p.2) = c * tri p.1 + c * tri p.2 + c * (p.1 * p.2) := by
        rw [this]; ring
      omega
  have hPsum : HasSum P (∑' n, g1 n) := by
    have := hPs.hasSum.prod_fiberwise hP1
    rw [this.tsum_eq]; exact hPs.hasSum
  -- right part: `l = k + m + 1`
  set Q : ℕ × ℕ → ℤ⟦X⟧ := F ∘ diagSplit ∘ Sum.inr with hQ
  set g2 : ℕ → ℤ⟦X⟧ := fun m ↦
    ε ^ (m + 1) * X ^ (a' * (m + 1) + c * tri (m + 1)) * Ring.inverse (ip (-1) c c)
    with hg2def
  have hQ1 : ∀ m, HasSum (fun k ↦ Q (m, k)) (g2 m) := by
    intro m
    have hcau := (cauchy hc (c * (m + 1))).mul_left
      (ε ^ (m + 1) * X ^ (a' * (m + 1) + c * tri (m + 1)) * Ring.inverse (fp (-1) c c (m + 1)))
    have hip : ip (-1) c c = fp (-1) c c (m + 1) * ip (-1) (c * (m + 1) + c) c := by
      rw [ip_eq_fp_mul (-1) c hc (m + 1), show c + c * (m + 1) = c * (m + 1) + c by ring]
    convert hcau using 1
    · funext k
      simp only [hQ, hF, Function.comp, diagSplit, Equiv.coe_fn_mk, dsTo, eulerTermE,
        cTerm]
      rw [show k + m + 1 = (m + 1) + k by ring, fp_add, show c + c * (m + 1) = c * (m + 1) + c by ring,
        tri_add, pow_add ε (m + 1) k]
      have e1 : ε ^ k * ε ^ k = 1 := by rw [← pow_add, ← two_mul, hεp]
      have e2 : (X : ℤ⟦X⟧) ^ (a * k + c * tri k) *
          X ^ (a' * (m + 1 + k) + c * (tri (m + 1) + tri k + (m + 1) * k)) =
          X ^ (a' * (m + 1) + c * tri (m + 1)) * X ^ (c * (m + 1) * k + c * k ^ 2) := by
        rw [← pow_add, ← pow_add]
        congr 1
        have h := two_tri_add k
        rw [hcdef]
        zify at h ⊢
        linear_combination ((a : ℤ) + a') * h
      simp only [Ring.mul_inverse_rev]
      linear_combination (ε ^ (m + 1) * Ring.inverse (fp (-1) (c * (m + 1) + c) c k) *
        Ring.inverse (fp (-1) c c (m + 1)) * Ring.inverse (fp (-1) c c k) *
        (X ^ (a * k + c * tri k) * X ^ (a' * (m + 1 + k) + c * (tri (m + 1) + tri k + (m + 1) * k)))) * e1 +
        (ε ^ (m + 1) * Ring.inverse (fp (-1) c c (m + 1)) * Ring.inverse (fp (-1) (c * (m + 1) + c) c k) *
          Ring.inverse (fp (-1) c c k)) * e2
    · simp only [hg2def]; rw [hip, Ring.mul_inverse_rev]; ring
  have hQs : Summable Q := by
    apply summable_of_exp_bound (fun p ↦ a * p.2 + c * tri p.2 + (a' * (p.2 + p.1 + 1) + c * tri (p.2 + p.1 + 1)))
      (fun p ↦ ε ^ p.2 * Ring.inverse (fp (-1) c c p.2) *
        (ε ^ (p.2 + p.1 + 1) * Ring.inverse (fp (-1) c c (p.2 + p.1 + 1))))
    · intro p
      simp only [hQ, hF, Function.comp, diagSplit, Equiv.coe_fn_mk, dsTo, eulerTermE]
      ring
    · apply finite_of_tri_le c hc
      intro p
      have h1 := tri_add (p.2 + p.1) 1
      have h2 := tri_add p.2 p.1
      have : c * tri (p.2 + p.1 + 1) ≥ c * tri p.1 := by
        apply Nat.mul_le_mul_left
        omega
      omega
  have hQsum : HasSum Q (∑' m, g2 m) := by
    have := hQs.hasSum.prod_fiberwise hQ1
    rw [this.tsum_eq]; exact hQs.hasSum
  have hall : HasSum F (∑' n, g1 n + ∑' m, g2 m) :=
    diagSplit.hasSum_iff.mp (HasSum.sum hPsum hQsum)
  have hval := hmul.unique hall
  -- clear the denominator `(q;q)_∞`
  have hg1 : ∑' n, g1 n = (∑' n, ε ^ n * X ^ (a * n + c * tri n)) * Ring.inverse (ip (-1) c c) := by
    rw [← (summable_of_dvd _).tsum_mul_right]
    intro N
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    apply dvd_mul_of_dvd_right
    apply pow_dvd_pow
    have := le_tri hn
    have : tri n ≤ c * tri n := Nat.le_mul_of_pos_left _ hc
    omega
  have hg2 : ∑' m, g2 m = (∑' m, ε ^ (m + 1) * X ^ (a' * (m + 1) + c * tri (m + 1))) *
      Ring.inverse (ip (-1) c c) := by
    rw [← (summable_of_dvd _).tsum_mul_right]
    intro N
    filter_upwards [eventually_ge_atTop N] with m hm
    apply dvd_mul_of_dvd_right
    apply pow_dvd_pow
    have := le_tri (show N + 1 ≤ m + 1 by omega)
    have : tri (m + 1) ≤ c * tri (m + 1) := Nat.le_mul_of_pos_left _ hc
    omega
  rw [hval, hg1, hg2]
  have hu : Ring.inverse (ip (-1) c c) * ip (-1) c c = 1 := Ring.inverse_mul_cancel _ hU
  linear_combination ((∑' n, ε ^ n * X ^ (a * n + c * tri n)) +
    ∑' m, ε ^ (m + 1) * X ^ (a' * (m + 1) + c * tri (m + 1))) * hu

/-- The mod-9 theta product of `G6_fable_review.md`, Step 5 (`p = X`):
`(p⁴;p⁹)_∞(p⁵;p⁹)_∞(p⁹;p⁹)_∞ = ∑_{n≥0} (-1)^n p^{(9n²-n)/2} + ∑_{m≥1} (-1)^m p^{(9m²+m)/2}`. -/
theorem theta9_four : ip (-1) 4 9 * ip (-1) 5 9 * ip (-1) 9 9 =
    (∑' n, (-1 : ℤ⟦X⟧) ^ n * X ^ (4 * n + 9 * tri n)) +
      ∑' m, (-1 : ℤ⟦X⟧) ^ (m + 1) * X ^ (5 * (m + 1) + 9 * tri (m + 1)) :=
  jacobiTripleProduct (-1) (by ring) 4 5 (by norm_num)

/-- Gauss: `φ(p) = ∑_{n ∈ ℤ} p^{n²} = (-p;p²)_∞² (p²;p²)_∞`. -/
theorem gauss_phi : ip 1 1 2 * ip 1 1 2 * ip (-1) 2 2 =
    (∑' n, X ^ (n ^ 2) : ℤ⟦X⟧) + ∑' m, X ^ ((m + 1) ^ 2) := by
  have h := jacobiTripleProduct 1 (by ring) 1 1 (by norm_num)
  simp only [one_pow, one_mul] at h
  rw [h]
  congr 1
  · congr 1; funext n; congr 1; have := two_tri_add n; omega
  · congr 1; funext m; congr 1; have := two_tri_add (m + 1); omega

end QSeries
end Ramanujan
