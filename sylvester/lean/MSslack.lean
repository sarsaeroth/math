import Additive

/-!
# Mason–Stothers with slack (nw:thm:MSslack (a), (b)) and the valuations lemma (nw:lem:powerful)

`N' = D_1(N)` is the arithmetic derivative, `G(N) = gcd(N, N')`, `rad N = ∏_{p ∣ N} p`,
`Q(N) = N / rad N`. For a Leibniz map `D = D_c`: `e_n = D(M_n) - n 2^{n-1} c_2` and
`V_n = 2D(M_n) - n c_2 M_n`.

* `gcd_dvd_leibniz` (nw:lem:powerful): `G(N) ∣ D_c(N)` for all integer weights.
* `Q_dvd_gcd` (nw:lem:powerful): `Q(N) ∣ G(N)`.
* `MSslack_a`: `G_n ∣ D(M_n)`, `G_n ∣ V_n` and `V_n = n c_2 + 2e_n`.
* `MSslack_b`: if `V_n ≠ 0`, then `M_n / rad M_n ≤ G_n ≤ |V_n| ≤ n|c_2| + 2|e_n|`.
-/

namespace NonWieferich

/-- The arithmetic derivative `N'`. -/
noncomputable def aderiv (N : ℕ) : ℤ := leibniz (fun _ => 1) N

/-- `G(N) = gcd(N, N')`. -/
noncomputable def Ggcd (N : ℕ) : ℕ := Int.gcd (N : ℤ) (aderiv N)

/-- `rad N`. -/
def rad (N : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p

lemma prime_pow_dvd_Ggcd {N p k : ℕ} (h : p ^ k ∣ Ggcd N) :
    p ^ k ∣ N ∧ ((p : ℤ) ^ k ∣ aderiv N) := by
  have h1 : ((p ^ k : ℕ) : ℤ) ∣ (Ggcd N : ℤ) := by exact_mod_cast h
  have hg1 : ((Ggcd N : ℕ) : ℤ) ∣ (N : ℤ) := Int.gcd_dvd_left _ _
  have hg2 : ((Ggcd N : ℕ) : ℤ) ∣ aderiv N := Int.gcd_dvd_right _ _
  exact ⟨by exact_mod_cast h1.trans hg1, by exact_mod_cast h1.trans hg2⟩

/-- **nw:lem:powerful.** `gcd(N, N') ∣ D_c(N)` for every choice of integer weights. -/
theorem gcd_dvd_leibniz (c : ℕ → ℤ) {N : ℕ} (hN : N ≠ 0) : (Ggcd N : ℤ) ∣ leibniz c N := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  by_cases hD : leibniz c N = 0
  · rw [hD]; simp
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  have := Fact.mk hp
  obtain ⟨hN', hD'⟩ := prime_pow_dvd_Ggcd hpk
  suffices (p : ℤ) ^ k ∣ leibniz c N by
    have := Int.natAbs_dvd_natAbs.mpr this
    simpa using this
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hkv : k ≤ multiplicity p N := (multiplicity_dvd_iff_le hN).mp hN'
  have hpN : p ∣ N := (dvd_pow_self p hk.ne').trans hN'
  rcases Nat.lt_or_ge k (multiplicity p N) with hlt | hge
  · exact (pow_dvd_pow _ (by omega)).trans (pow_dvd_leibniz hp c hN)
  · have hkeq : k = multiplicity p N := by omega
    subst hkeq
    have m1 := leibniz_mod hp c hN hpN
    have m2 := leibniz_mod hp (fun _ => 1) hN hpN
    have h3 : (p : ℤ) ^ multiplicity p N ∣ (multiplicity p N : ℤ) * ((N / p : ℕ) : ℤ) := by
      have := dvd_sub hD' m2
      simp only [aderiv] at this
      simpa using this
    have h4 : (p : ℤ) ^ multiplicity p N ∣ c p * (multiplicity p N : ℤ) * ((N / p : ℕ) : ℤ) := by
      rw [mul_assoc]; exact dvd_mul_of_dvd_right h3 _
    have := dvd_add m1 h4
    simpa using this

/-- **nw:lem:powerful.** `Q(N) = N / rad N` divides `gcd(N, N')`. -/
theorem Q_dvd_gcd {N : ℕ} (hN : N ≠ 0) : N / rad N ∣ Ggcd N := by
  have hrad : rad N ∣ N := Nat.prod_primeFactors_dvd N
  show N / rad N ∣ Nat.gcd ((N : ℤ).natAbs) (aderiv N).natAbs
  apply Nat.dvd_gcd
  · rw [Int.natAbs_natCast]; exact Nat.div_dvd_of_dvd hrad
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    have := Fact.mk hp
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have h1 : p ^ k * rad N ∣ N := by
      rw [mul_comm]; exact (Nat.dvd_div_iff_mul_dvd hrad).mp hpk
    have hpN : p ∣ N := (dvd_pow_self p hk.ne').trans (dvd_of_mul_right_dvd h1)
    have hprad : p ∣ rad N := Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpN, hN⟩)
    have h2 : p ^ (k + 1) ∣ N := by
      rw [pow_succ]; exact (mul_dvd_mul_left _ hprad).trans h1
    have hkv := (multiplicity_dvd_iff_le hN).mp h2
    have := (pow_dvd_pow (p : ℤ) (show k ≤ multiplicity p N - 1 by omega)).trans
      (pow_dvd_leibniz hp (fun _ => 1) hN)
    have := Int.natAbs_dvd_natAbs.mpr this
    simpa [aderiv] using this

/-- The defect `e_n(D) = D(M_n) - n 2^{n-1} c_2`. -/
noncomputable def defect (c : ℕ → ℤ) (n : ℕ) : ℤ :=
  leibniz c (2 ^ n - 1) - (n : ℤ) * 2 ^ (n - 1) * c 2

/-- `V_n(D) = 2D(M_n) - n c_2 M_n`. -/
noncomputable def Vn (c : ℕ → ℤ) (n : ℕ) : ℤ :=
  2 * leibniz c (2 ^ n - 1) - (n : ℤ) * c 2 * (2 ^ n - 1)

/-- **nw:thm:MSslack(a).** `G_n ∣ D(M_n)`, `G_n ∣ V_n`, and `V_n = n c_2 + 2e_n`. -/
theorem MSslack_a (c : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (Ggcd (2 ^ n - 1) : ℤ) ∣ leibniz c (2 ^ n - 1) ∧ (Ggcd (2 ^ n - 1) : ℤ) ∣ Vn c n ∧
      Vn c n = n * c 2 + 2 * defect c n := by
  have hN := two_pow_sub_one_ne_zero hn
  have h1 := gcd_dvd_leibniz c hN
  have hM : (Ggcd (2 ^ n - 1) : ℤ) ∣ (2 : ℤ) ^ n - 1 := by
    have : ((Ggcd (2 ^ n - 1) : ℕ) : ℤ) ∣ ((2 ^ n - 1 : ℕ) : ℤ) := Int.gcd_dvd_left _ _
    rwa [natCast_two_pow_sub_one] at this
  refine ⟨h1, dvd_sub (dvd_mul_of_dvd_right h1 2) (dvd_mul_of_dvd_right hM _), ?_⟩
  have e : (2 : ℤ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  simp only [Vn, defect]
  rw [e]; ring

/-- **nw:thm:MSslack(b).** If `V_n ≠ 0`, then `M_n / rad M_n ≤ G_n ≤ |V_n| ≤ n|c_2| + 2|e_n|`. -/
theorem MSslack_b (c : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) (hV : Vn c n ≠ 0) :
    (((2 ^ n - 1) / rad (2 ^ n - 1) : ℕ) : ℤ) ≤ Ggcd (2 ^ n - 1) ∧
      (Ggcd (2 ^ n - 1) : ℤ) ≤ |Vn c n| ∧ |Vn c n| ≤ n * |c 2| + 2 * |defect c n| := by
  have hN := two_pow_sub_one_ne_zero hn
  obtain ⟨_, h2, h3⟩ := MSslack_a c hn
  have hG0 : 0 < Ggcd (2 ^ n - 1) := Int.gcd_pos_of_ne_zero_left _ (by exact_mod_cast hN)
  refine ⟨?_, Int.le_of_dvd (abs_pos.mpr hV) ((dvd_abs _ _).mpr h2), ?_⟩
  · exact_mod_cast Nat.le_of_dvd hG0 (Q_dvd_gcd hN)
  · rw [h3]
    calc |(n : ℤ) * c 2 + 2 * defect c n| ≤ |(n : ℤ) * c 2| + |2 * defect c n| := abs_add_le _ _
      _ = n * |c 2| + 2 * |defect c n| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ n)]; norm_num

end NonWieferich
