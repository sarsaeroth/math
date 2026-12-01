import Mathlib

/-!
# Round 76, Theorem C2: the squarefree case `M_n = 2^n - 1 = p q`

Pasten's lattice `T(1, M_n)` for `M_n = p q` (squarefree, `p ≠ q`) consists of the integer vectors
`ψ = (t, c_p, c_q)` with `q c_p + p c_q = N t`, where `N = n 2^(n-1)`.

* `psiStar_identity`  (C2(b)): `q · n p² + p · n = 2p · N`.
* `psiStar_mem`       (C2(b)): `ψ* = (2p, n p², n) ∈ T(1, M_n)`.
* `kernel_mem`, `det_identity` (C2(c)): `(0, p, -q) ∈ T` and the determinant `p n + q n p² = 2p N`.
* `two_p_smul_mem_span` (C2(c)): every `ψ ∈ T` satisfies `2p ψ = α (0,p,-q) + t ψ*` with
  `α = 2 c_p - t n p`; so `S = ℤ(0,p,-q) ⊕ ℤψ*` contains `2p T` (index divides `(2p)^2`; the paper's
  exact index `2p` additionally needs the image index `N`, not formalized).
* `alpha_zero_multiple` (C2(d)): if `α = 0` and `gcd(n, 2p) = 1`, then `ψ` is an integer multiple of `ψ*`.
* `alpha_bound` (C2(d)): `|α| q ≤ (n + 2p) ‖ψ‖`.
* `C2d_min_norm` (C2(d)): if `gcd(n, 2p) = 1` and `q > n p² (n + 2p)`, every `ψ ∈ T` with `t ≠ 0` has
  `‖ψ‖ ≥ n p²`, and `‖ψ*‖ = n p²`; so `m_n = n p²`.
-/

namespace NonWieferich

/-- `N = n 2^(n-1)` as an integer. -/
def bigN (n : ℕ) : ℤ := n * 2 ^ (n - 1)

/-- Pasten's lattice `T(1, M_n)` for `M_n = p q`. -/
def PastenT (n : ℕ) (p q : ℤ) : Set (ℤ × ℤ × ℤ) :=
  {ψ | q * ψ.2.1 + p * ψ.2.2 = bigN n * ψ.1}

/-- The sup norm of `(t, c_p, c_q)`. -/
def supNorm (ψ : ℤ × ℤ × ℤ) : ℤ := max |ψ.1| (max |ψ.2.1| |ψ.2.2|)

/-- `ψ* = (2p, n p², n)`. -/
def psiStar (n : ℕ) (p : ℤ) : ℤ × ℤ × ℤ := (2 * p, n * p ^ 2, n)

lemma two_pow_eq (n : ℕ) (hn : 1 ≤ n) : (2 : ℤ) ^ n = 2 * 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [pow_succ, mul_comm]

/-- **C2(b), the `ψ*` identity.** If `2^n - 1 = p q` then `q · n p² + p · n = 2p · n 2^(n-1)`. -/
theorem psiStar_identity (n : ℕ) (hn : 1 ≤ n) (p q : ℤ) (h : (2 : ℤ) ^ n - 1 = p * q) :
    q * (n * p ^ 2) + p * n = 2 * p * (n * 2 ^ (n - 1)) := by
  have h2 := two_pow_eq n hn
  linear_combination (-(n : ℤ) * p) * h + (n * p) * h2

/-- **C2(b).** `ψ* ∈ T(1, M_n)`. -/
theorem psiStar_mem (n : ℕ) (hn : 1 ≤ n) (p q : ℤ) (h : (2 : ℤ) ^ n - 1 = p * q) :
    psiStar n p ∈ PastenT n p q := by
  simp only [PastenT, psiStar, bigN, Set.mem_ofPred_eq]
  linear_combination psiStar_identity n hn p q h

/-- `(0, p, -q) ∈ T(1, M_n)`. -/
theorem kernel_mem (n : ℕ) (p q : ℤ) : ((0 : ℤ), p, -q) ∈ PastenT n p q := by
  simp only [PastenT, Set.mem_ofPred_eq]; ring

/-- **C2(c), the determinant.** `p n + q n p² = n p 2^n = 2p N`. -/
theorem det_identity (n : ℕ) (hn : 1 ≤ n) (p q : ℤ) (h : (2 : ℤ) ^ n - 1 = p * q) :
    p * n + q * (n * p ^ 2) = n * p * 2 ^ n ∧ n * p * 2 ^ n = 2 * p * bigN n := by
  refine ⟨by linear_combination (-(n : ℤ) * p) * h, ?_⟩
  rw [bigN, two_pow_eq n hn]; ring

/-- **C2(c).** For `ψ = (t, c_p, c_q) ∈ T`: `2p ψ = α (0, p, -q) + t ψ*` with `α = 2 c_p - t n p`. -/
theorem two_p_smul_mem_span (n : ℕ) (hn : 1 ≤ n) (p q : ℤ) (h : (2 : ℤ) ^ n - 1 = p * q)
    (ψ : ℤ × ℤ × ℤ) (hψ : ψ ∈ PastenT n p q) :
    (2 * p) • ψ = (2 * ψ.2.1 - ψ.1 * n * p) • ((0 : ℤ), p, -q) + ψ.1 • psiStar n p := by
  obtain ⟨t, x, y⟩ := ψ
  simp only [PastenT, bigN, Set.mem_ofPred_eq] at hψ
  have h2 := two_pow_eq n hn
  simp only [psiStar, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, ?_⟩
  linear_combination (2 : ℤ) * hψ + (t * n) * h - (t * n) * h2

/-- The third coordinate relation: `2p c_q = -α q + t n`. -/
lemma third_coord (n : ℕ) (hn : 1 ≤ n) (p q : ℤ) (h : (2 : ℤ) ^ n - 1 = p * q)
    (t x y : ℤ) (hψ : (t, x, y) ∈ PastenT n p q) :
    2 * p * y = -(2 * x - t * n * p) * q + t * n := by
  have := congrArg (fun v : ℤ × ℤ × ℤ => v.2.2) (two_p_smul_mem_span n hn p q h _ hψ)
  simp only [psiStar, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
  linear_combination this

lemma p_ne_zero (n : ℕ) (hn : 1 ≤ n) (p q : ℤ) (h : (2 : ℤ) ^ n - 1 = p * q) : p ≠ 0 := by
  rintro rfl
  have : (2 : ℤ) ^ n = 1 := by linear_combination h
  have h1 : (1 : ℤ) < 2 ^ n := one_lt_pow₀ (by norm_num) (by omega)
  omega

/-- **C2(d).** If `α = 2 c_p - t n p = 0` and `gcd(n, 2p) = 1`, then `ψ = j ψ*` for some integer `j`. -/
theorem alpha_zero_multiple (n : ℕ) (hn : 1 ≤ n) (p q : ℤ) (h : (2 : ℤ) ^ n - 1 = p * q)
    (hcop : IsCoprime (n : ℤ) (2 * p)) (ψ : ℤ × ℤ × ℤ) (hψ : ψ ∈ PastenT n p q)
    (hα : 2 * ψ.2.1 - ψ.1 * n * p = 0) : ∃ j : ℤ, ψ = j • psiStar n p := by
  obtain ⟨t, x, y⟩ := ψ
  have hp0 := p_ne_zero n hn p q h
  have h3 := third_coord n hn p q h t x y hψ
  simp only at hα
  rw [hα] at h3
  have hdvd : 2 * p ∣ (n : ℤ) * t := ⟨y, by linear_combination -h3⟩
  obtain ⟨j, hj⟩ := hcop.symm.dvd_of_dvd_mul_left hdvd
  refine ⟨j, ?_⟩
  simp only [psiStar, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  have h2p : (2 * p) ≠ 0 := mul_ne_zero two_ne_zero hp0
  refine ⟨by rw [hj]; ring, ?_, ?_⟩
  · have : (2 : ℤ) * x = 2 * (j * (n * p ^ 2)) := by rw [hj] at hα; linear_combination hα
    exact mul_left_cancel₀ two_ne_zero this
  · have : 2 * p * y = 2 * p * (j * n) := by rw [hj] at h3; linear_combination h3
    exact mul_left_cancel₀ h2p this

/-- **C2(d).** `|α| q ≤ (n + 2p) ‖ψ‖` for `ψ ∈ T`, `p, q > 0`. -/
theorem alpha_bound (n : ℕ) (hn : 1 ≤ n) (p q : ℤ) (h : (2 : ℤ) ^ n - 1 = p * q)
    (hp : 0 < p) (hq : 0 < q) (ψ : ℤ × ℤ × ℤ) (hψ : ψ ∈ PastenT n p q) :
    |2 * ψ.2.1 - ψ.1 * n * p| * q ≤ (n + 2 * p) * supNorm ψ := by
  obtain ⟨t, x, y⟩ := ψ
  have h3 := third_coord n hn p q h t x y hψ
  simp only [supNorm]
  set α := 2 * x - t * n * p
  have e : α * q = t * n - 2 * p * y := by linear_combination h3
  have ht : |t| ≤ max |t| (max |x| |y|) := le_max_left _ _
  have hy : |y| ≤ max |t| (max |x| |y|) := (le_max_right _ _).trans (le_max_right _ _)
  have hn0 : (0 : ℤ) ≤ n := by positivity
  calc |α| * q = |α * q| := by rw [abs_mul, abs_of_pos hq]
    _ = |t * n - 2 * p * y| := by rw [e]
    _ ≤ |t * n| + |2 * p * y| := abs_sub _ _
    _ = |t| * n + 2 * p * |y| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hn0, abs_of_pos hp]; norm_num
    _ ≤ max |t| (max |x| |y|) * n + 2 * p * max |t| (max |x| |y|) := by
        gcongr
    _ = (n + 2 * p) * max |t| (max |x| |y|) := by ring

/-- **C2(d), the minimum.** If `2^n - 1 = p q` with `p ≥ 2`, `q > 0`, `gcd(n, 2p) = 1` and
`q > n p² (n + 2p)`, then every `ψ ∈ T(1, M_n)` with `t ≠ 0` has `‖ψ‖ ≥ n p²`, and `‖ψ*‖ = n p²`.
Hence `m_n = n p²`. -/
theorem C2d_min_norm (n : ℕ) (hn : 1 ≤ n) (p q : ℤ) (h : (2 : ℤ) ^ n - 1 = p * q)
    (hp2 : 2 ≤ p) (hq : 0 < q) (hcop : IsCoprime (n : ℤ) (2 * p))
    (hbig : n * p ^ 2 * (n + 2 * p) < q) :
    (∀ ψ ∈ PastenT n p q, ψ.1 ≠ 0 → n * p ^ 2 ≤ supNorm ψ) ∧
      psiStar n p ∈ PastenT n p q ∧ supNorm (psiStar n p) = n * p ^ 2 := by
  have hn0 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hp : 0 < p := by linarith
  refine ⟨?_, psiStar_mem n hn p q h, ?_⟩
  · intro ψ hψ ht0
    by_cases hα : 2 * ψ.2.1 - ψ.1 * n * p = 0
    · obtain ⟨j, rfl⟩ := alpha_zero_multiple n hn p q h hcop ψ hψ hα
      simp only [psiStar, Prod.smul_mk, smul_eq_mul, supNorm] at ht0 ⊢
      have hj : j ≠ 0 := by rintro rfl; simp at ht0
      have hj1 : 1 ≤ |j| := Int.one_le_abs hj
      have h0 : (0 : ℤ) ≤ n * p ^ 2 := by positivity
      have : |j * (n * p ^ 2)| = |j| * (n * p ^ 2) := by
        rw [abs_mul, abs_of_nonneg h0]
      calc (n : ℤ) * p ^ 2 ≤ |j| * (n * p ^ 2) := le_mul_of_one_le_left h0 hj1
        _ ≤ _ := by rw [← this]; exact (le_max_left _ _).trans (le_max_right _ _)
    · have hb := alpha_bound n hn p q h hp hq ψ hψ
      have h1 : 1 ≤ |2 * ψ.2.1 - ψ.1 * n * p| := Int.one_le_abs hα
      by_contra hlt
      push Not at hlt
      have hpos : 0 < (n : ℤ) + 2 * p := by linarith
      have : q ≤ (n + 2 * p) * supNorm ψ := by nlinarith
      nlinarith
  · simp only [supNorm, psiStar]
    have hpp : 1 ≤ p ^ 2 := by nlinarith
    have hn2 : (n : ℤ) ≤ n * p ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hpp (by positivity : (0 : ℤ) ≤ n)]
    have hp2 : 2 * p ≤ n * p ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hn0) (sq_nonneg p)]
    have h0 : (0 : ℤ) ≤ n * p ^ 2 := by positivity
    have h0' : (0 : ℤ) ≤ n := by positivity
    rw [abs_of_pos (by linarith), abs_of_nonneg h0, abs_of_nonneg h0']
    exact le_antisymm (max_le hp2 (max_le le_rfl hn2)) ((le_max_left _ _).trans (le_max_right _ _))

lemma supNorm_smul (j : ℤ) (ψ : ℤ × ℤ × ℤ) : supNorm (j • ψ) = |j| * supNorm ψ := by
  simp only [supNorm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul]
  rw [mul_max_of_nonneg _ _ (abs_nonneg j), mul_max_of_nonneg _ _ (abs_nonneg j)]

/-- **C2(d), uniqueness.** Under the hypotheses of `C2d_min_norm`, the minimum `np²` is attained
only by `±ψ*`. -/
theorem C2d_unique (n : ℕ) (hn : 1 ≤ n) (p q : ℤ) (h : (2 : ℤ) ^ n - 1 = p * q)
    (hp2 : 2 ≤ p) (hq : 0 < q) (hcop : IsCoprime (n : ℤ) (2 * p))
    (hbig : n * p ^ 2 * (n + 2 * p) < q) (ψ : ℤ × ℤ × ℤ) (hψ : ψ ∈ PastenT n p q)
    (hnorm : supNorm ψ = n * p ^ 2) : ψ = psiStar n p ∨ ψ = -psiStar n p := by
  have hp : 0 < p := by linarith
  have hn0 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℤ) * p ^ 2 := by positivity
  by_cases hα : 2 * ψ.2.1 - ψ.1 * n * p = 0
  · obtain ⟨j, rfl⟩ := alpha_zero_multiple n hn p q h hcop ψ hψ hα
    have hstar := (C2d_min_norm n hn p q h hp2 hq hcop hbig).2.2
    rw [supNorm_smul, hstar] at hnorm
    have hj : |j| = 1 := by
      have := mul_right_cancel₀ hpos.ne' (hnorm.trans (one_mul _).symm)
      exact this
    rcases abs_eq (zero_le_one) |>.mp hj with rfl | rfl
    · left; simp
    · right; simp
  · exfalso
    have hb := alpha_bound n hn p q h hp hq ψ hψ
    have h1 : 1 ≤ |2 * ψ.2.1 - ψ.1 * n * p| := Int.one_le_abs hα
    rw [hnorm] at hb
    nlinarith

end NonWieferich
