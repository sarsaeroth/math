import Mathlib

/-!
# Paley saturation on F_{q²} ∪ {∞}, explicit cases q = 3, 5

F_{q²} is modelled as `ZMod q × ZMod q` = F_q[√d] with d a non-residue (d = 2 for q = 3, 5).
χ(z) = η(N z), N(a + b√d) = a² − d b², η the quadratic character of F_q (computed by search).
C is the Paley conference matrix on `Option (ZMod q × ZMod q)` (`none` = ∞).
x is constant on additive cosets of F_q (= fixed second coordinate), coset signs summing to 1, x(∞) = 1.
We prove C is symmetric, C² = (n−1) I and C x = q x, hence xᵀ C x = q n = n √(n−1).
-/

namespace Quadratic.Sec56

/-- quadratic character of `ZMod q` by exhaustive search -/
def eta (q : ℕ) [NeZero q] (a : ZMod q) : ℤ :=
  if a = 0 then 0 else if ∃ b : ZMod q, b * b = a then 1 else -1

/-- quadratic character of F_q[√d] via the norm -/
def chi (q : ℕ) [NeZero q] (d : ZMod q) (z : ZMod q × ZMod q) : ℤ :=
  eta q (z.1 * z.1 - d * z.2 * z.2)

/-- Paley conference matrix on F_{q²} ∪ {∞} -/
def C (q : ℕ) [NeZero q] (d : ZMod q) : Option (ZMod q × ZMod q) → Option (ZMod q × ZMod q) → ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some u, some v => chi q d (u - v)

/-- coset-sign vector -/
def xvec (q : ℕ) [NeZero q] (eps : ZMod q → ℤ) : Option (ZMod q × ZMod q) → ℤ
  | none => 1
  | some u => eps u.2

def eps3 : ZMod 3 → ℤ := ![1, 1, -1]
def eps5 : ZMod 5 → ℤ := ![1, 1, 1, -1, -1]

/-- every nonzero element of F_q is a square in F_{q²} (χ ≡ 1 on F_q*), q = 3 -/
theorem chi_base_3 : ∀ c : ZMod 3, c ≠ 0 → chi 3 2 (c, 0) = 1 := by decide
theorem chi_base_5 : ∀ c : ZMod 5, c ≠ 0 → chi 5 2 (c, 0) = 1 := by decide

theorem C3_symm : ∀ i j, C 3 2 i j = C 3 2 j i := by decide
theorem C3_conf : ∀ i j, (∑ k, C 3 2 i k * C 3 2 k j) = if i = j then 9 else 0 := by decide
theorem C3_eig : ∀ i, (∑ j, C 3 2 i j * xvec 3 eps3 j) = 3 * xvec 3 eps3 i := by decide
theorem C3_value : (∑ i, ∑ j, xvec 3 eps3 i * C 3 2 i j * xvec 3 eps3 j) = 30 := by decide

def eps7 : ZMod 7 → ℤ := ![1, 1, 1, 1, -1, -1, -1]

theorem C5_symm : ∀ i j, C 5 2 i j = C 5 2 j i := by decide
theorem C5_conf : ∀ i j, (∑ k, C 5 2 i k * C 5 2 k j) = if i = j then 25 else 0 := by decide
theorem chi_base_7 : ∀ c : ZMod 7, c ≠ 0 → chi 7 3 (c, 0) = 1 := by decide
set_option maxRecDepth 100000 in
theorem C7_eig : ∀ i, (∑ j, C 7 3 i j * xvec 7 eps7 j) = 7 * xvec 7 eps7 i := by decide
set_option maxRecDepth 100000 in
theorem C7_value : (∑ i, ∑ j, xvec 7 eps7 i * C 7 3 i j * xvec 7 eps7 j) = 350 := by decide

theorem C5_eig : ∀ i, (∑ j, C 5 2 i j * xvec 5 eps5 j) = 5 * xvec 5 eps5 i := by decide

end Quadratic.Sec56
