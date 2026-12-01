/-
Formal triangular rings and the bimodule form of Jacobson's conjecture (note 04 Thm 4.1).

`Tri A C M` is the ring of formal matrices `[[a, m], [0, c]]` with `a : A`, `m : M`, `c : Cᵐᵒᵖ`,
where `M` is a left `A`-module and a left `C`-module with commuting actions (so `M` is an
`A`–`Cᵐᵒᵖ` bimodule).  Multiplication:
  `(a, m, c) * (a', m', c') = (a a', a • m' + c'.unop • m, c c')`.
Using `Cᵐᵒᵖ` for the corner makes the opposite ring again triangular: `(Tri A C M)ᵐᵒᵖ ≃+* Tri C A M`.

Main results
* `Tri.isNoetherianRing`, `Tri.isNoetherianRing_op` : two-sided noetherianity of `Tri A C M`
  from two-sided noetherianity of `A`, `C` and finite generation of `M` over `A` and over `C`.
* `Tri.mem_jacobson_of` : `[[J_A, M], [0, J(Cᵐᵒᵖ)]] ⊆ J(Tri A C M)`.
* `Tri.inM_mem_jacobson_pow` : `J(C)ⁿ • M` sits in the `(1,2)` corner of `J(Tri)ⁿ⁺¹`.
* `bimoduleJC_of_jacobsonConjecture`, `jacobsonConjecture_of_bimoduleJC`,
  `jacobsonConjecture_iff_bimoduleJC` : JC ⇔ bimodule JC.
-/
import Reductions

universe u

namespace JacobsonConjecture

open MulOpposite

/-- Formal triangular matrices `[[a, m], [0, c]]`, `a : A`, `m : M`, `c : Cᵐᵒᵖ`. -/
@[ext]
structure Tri (A C M : Type*) where
  a : A
  m : M
  c : Cᵐᵒᵖ

namespace Tri

section Defs

variable {A C M : Type*} [Ring A] [Ring C] [AddCommGroup M] [Module A M] [Module C M]

instance : Zero (Tri A C M) := ⟨⟨0, 0, 0⟩⟩
instance : Add (Tri A C M) := ⟨fun x y => ⟨x.a + y.a, x.m + y.m, x.c + y.c⟩⟩
instance : Neg (Tri A C M) := ⟨fun x => ⟨-x.a, -x.m, -x.c⟩⟩
instance : Sub (Tri A C M) := ⟨fun x y => ⟨x.a - y.a, x.m - y.m, x.c - y.c⟩⟩
instance : SMul ℕ (Tri A C M) := ⟨fun n x => ⟨n • x.a, n • x.m, n • x.c⟩⟩
instance : SMul ℤ (Tri A C M) := ⟨fun n x => ⟨n • x.a, n • x.m, n • x.c⟩⟩
instance : One (Tri A C M) := ⟨⟨1, 0, 1⟩⟩
instance : Mul (Tri A C M) := ⟨fun x y => ⟨x.a * y.a, x.a • y.m + y.c.unop • x.m, x.c * y.c⟩⟩
instance : NatCast (Tri A C M) := ⟨fun n => ⟨n, 0, n⟩⟩
instance : IntCast (Tri A C M) := ⟨fun n => ⟨n, 0, n⟩⟩

@[simp] lemma zero_a : (0 : Tri A C M).a = 0 := rfl
@[simp] lemma zero_m : (0 : Tri A C M).m = 0 := rfl
@[simp] lemma zero_c : (0 : Tri A C M).c = 0 := rfl
@[simp] lemma one_a : (1 : Tri A C M).a = 1 := rfl
@[simp] lemma one_m : (1 : Tri A C M).m = 0 := rfl
@[simp] lemma one_c : (1 : Tri A C M).c = 1 := rfl
@[simp] lemma add_a (x y : Tri A C M) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_m (x y : Tri A C M) : (x + y).m = x.m + y.m := rfl
@[simp] lemma add_c (x y : Tri A C M) : (x + y).c = x.c + y.c := rfl
@[simp] lemma neg_a (x : Tri A C M) : (-x).a = -x.a := rfl
@[simp] lemma neg_m (x : Tri A C M) : (-x).m = -x.m := rfl
@[simp] lemma neg_c (x : Tri A C M) : (-x).c = -x.c := rfl
@[simp] lemma sub_a (x y : Tri A C M) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_m (x y : Tri A C M) : (x - y).m = x.m - y.m := rfl
@[simp] lemma sub_c (x y : Tri A C M) : (x - y).c = x.c - y.c := rfl
@[simp] lemma mul_a (x y : Tri A C M) : (x * y).a = x.a * y.a := rfl
@[simp] lemma mul_m (x y : Tri A C M) : (x * y).m = x.a • y.m + y.c.unop • x.m := rfl
@[simp] lemma mul_c (x y : Tri A C M) : (x * y).c = x.c * y.c := rfl
@[simp] lemma natCast_a (n : ℕ) : (n : Tri A C M).a = n := rfl
@[simp] lemma natCast_m (n : ℕ) : (n : Tri A C M).m = 0 := rfl
@[simp] lemma natCast_c (n : ℕ) : (n : Tri A C M).c = n := rfl
@[simp] lemma intCast_a (n : ℤ) : (n : Tri A C M).a = n := rfl
@[simp] lemma intCast_m (n : ℤ) : (n : Tri A C M).m = 0 := rfl
@[simp] lemma intCast_c (n : ℤ) : (n : Tri A C M).c = n := rfl

/-- The underlying triple. -/
def toProd (x : Tri A C M) : A × M × Cᵐᵒᵖ := (x.a, x.m, x.c)

lemma toProd_injective : Function.Injective (toProd : Tri A C M → A × M × Cᵐᵒᵖ) := by
  intro x y h
  simp only [toProd, Prod.mk.injEq] at h
  exact Tri.ext h.1 h.2.1 h.2.2

instance : AddCommGroup (Tri A C M) :=
  Function.Injective.addCommGroup toProd toProd_injective rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

end Defs

section RingStr

variable {A C M : Type*} [Ring A] [Ring C] [AddCommGroup M] [Module A M] [Module C M]
  [SMulCommClass A C M]

instance : Ring (Tri A C M) :=
  { (inferInstance : AddCommGroup (Tri A C M)) with
    mul := (· * ·)
    one := 1
    natCast := fun n => (n : Tri A C M)
    intCast := fun n => (n : Tri A C M)
    left_distrib := by
      intro x y z
      ext <;> simp [mul_add, smul_add, add_smul] <;> abel
    right_distrib := by
      intro x y z
      ext <;> simp [add_mul, smul_add, add_smul] <;> abel
    zero_mul := by intro x; ext <;> simp
    mul_zero := by intro x; ext <;> simp
    mul_assoc := by
      intro x y z
      ext
      · simp [mul_assoc]
      · simp only [mul_m, mul_a, mul_c, smul_add, mul_smul, MulOpposite.unop_mul]
        rw [smul_comm x.a z.c.unop y.m]
        abel
      · simp [mul_assoc]
    one_mul := by intro x; ext <;> simp
    mul_one := by intro x; ext <;> simp
    natCast_zero := by ext <;> simp
    natCast_succ := by intro n; ext <;> simp
    intCast_ofNat := by intro n; ext <;> simp
    intCast_negSucc := by intro n; ext <;> simp [Int.cast_negSucc] }

/-- The `(1,2)`-corner embedding `m ↦ [[0, m], [0, 0]]`. -/
def inM (m : M) : Tri A C M := ⟨0, m, 0⟩

@[simp] lemma inM_a (m : M) : (inM m : Tri A C M).a = 0 := rfl
@[simp] lemma inM_m (m : M) : (inM m : Tri A C M).m = m := rfl
@[simp] lemma inM_c (m : M) : (inM m : Tri A C M).c = 0 := rfl

lemma inM_zero : (inM 0 : Tri A C M) = 0 := rfl

lemma inM_add (m n : M) : (inM (m + n) : Tri A C M) = inM m + inM n := by
  ext <;> simp

lemma inM_injective : Function.Injective (inM : M → Tri A C M) := by
  intro m n h
  have := congrArg Tri.m h
  simpa using this

/-- The corner element `[[0, 0], [0, op r]]`. -/
def inC (r : C) : Tri A C M := ⟨0, 0, op r⟩

lemma inM_mul_inC (m : M) (r : C) : (inM m : Tri A C M) * inC r = inM (r • m) := by
  ext <;> simp [inM, inC]

/-! ### The Jacobson radical -/

/-- `[[J_A, M], [0, J(Cᵐᵒᵖ)]] ⊆ J(Tri A C M)`. -/
theorem mem_jacobson_of {x : Tri A C M} (ha : x.a ∈ Ring.jacobson A)
    (hc : x.c ∈ Ring.jacobson Cᵐᵒᵖ) : x ∈ Ring.jacobson (Tri A C M) := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  obtain ⟨va, hva, -⟩ := exists_inv_mul_add_one ha y.a
  obtain ⟨vc, hvc, -⟩ := exists_inv_mul_add_one hc y.c
  set u : Tri A C M := y * x + 1 with hu
  have hua : u.a = y.a * x.a + 1 := by simp [hu]
  have huc : u.c = y.c * x.c + 1 := by simp [hu]
  let z : Tri A C M := ⟨va, vc.unop • (-(va • u.m)), vc⟩
  refine ⟨z, ?_⟩
  have key : z * u = 1 := by
    ext
    · simp only [mul_a, one_a, z, hua, hva]
    · simp only [mul_m, one_m, z]
      rw [smul_smul, ← MulOpposite.unop_mul, huc, hvc, MulOpposite.unop_one, one_smul,
        add_neg_cancel]
    · simp only [mul_c, one_c, z, huc, hvc]
  rw [Submodule.mem_bot]
  calc z * y * x + z - 1 = z * (y * x + 1) - 1 := by noncomm_ring
    _ = 0 := by rw [← hu, key, sub_self]

lemma inM_mem_jacobson (m : M) : (inM m : Tri A C M) ∈ Ring.jacobson (Tri A C M) :=
  mem_jacobson_of (by simp [zero_mem]) (by simp [zero_mem])

lemma inC_mem_jacobson {r : C} (hr : r ∈ Ring.jacobson C) :
    (inC r : Tri A C M) ∈ Ring.jacobson (Tri A C M) :=
  mem_jacobson_of (by simp [inC, zero_mem]) (by simpa [inC] using op_mem_jacobson hr)

/-- `J(C)ⁿ • M` lies in the `(1,2)`-corner of `J(Tri)ⁿ⁺¹`. -/
theorem inM_mem_jacobson_pow (n : ℕ) {m : M}
    (hm : m ∈ (Ring.jacobson C) ^ n • (⊤ : Submodule C M)) :
    (inM m : Tri A C M) ∈ (Ring.jacobson (Tri A C M)) ^ (n + 1) := by
  induction n generalizing m with
  | zero =>
    rw [Submodule.pow_one]
    exact inM_mem_jacobson m
  | succ n ih =>
    rw [Ideal.IsTwoSided.pow_succ, Submodule.mul_smul] at hm
    refine Submodule.smul_induction_on (p := fun m =>
      (inM m : Tri A C M) ∈ (Ring.jacobson (Tri A C M)) ^ (n + 1 + 1)) hm ?_ ?_
    · intro r hr n' hn'
      rw [← inM_mul_inC, Submodule.pow_succ (n := n + 1)]
      exact Ideal.mul_mem_mul (ih hn') (inC_mem_jacobson hr)
    · intro x y hx hy
      rw [inM_add]
      exact add_mem hx hy

end RingStr

/-! ### Noetherianity -/

section Noetherian

variable {A C M : Type*} [Ring A] [Ring C] [AddCommGroup M] [Module A M] [Module C M]
  [SMulCommClass A C M]

/-- The diagonal ring map `A × Cᵐᵒᵖ → Tri A C M`. -/
def diag : A × Cᵐᵒᵖ →+* Tri A C M where
  toFun p := ⟨p.1, 0, p.2⟩
  map_one' := rfl
  map_mul' p q := by ext <;> simp
  map_zero' := rfl
  map_add' p q := by ext <;> simp

/-- `Tri A C M` as a left `A × Cᵐᵒᵖ`-module through `diag`. -/
@[reducible] def diagModule : Module (A × Cᵐᵒᵖ) (Tri A C M) := Module.compHom _ (diag (M := M))

lemma diag_smul_eq (p : A × Cᵐᵒᵖ) (x : Tri A C M) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (diagModule (M := M)).toSMul) p x = diag p * x := rfl

/-- Left noetherianity of `Tri A C M`. -/
theorem isNoetherianRing [IsNoetherianRing A] [IsNoetherianRing Cᵐᵒᵖ] [Module.Finite A M] :
    IsNoetherianRing (Tri A C M) := by
  classical
  letI : Module (A × Cᵐᵒᵖ) (Tri A C M) := diagModule
  haveI : IsScalarTower (A × Cᵐᵒᵖ) (Tri A C M) (Tri A C M) :=
    ⟨fun p x y => by
      show diag p * x * y = diag p * (x * y)
      exact mul_assoc _ _ _⟩
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule A M).FG)
  haveI : Module.Finite (A × Cᵐᵒᵖ) (Tri A C M) := by
    let G : Finset (Tri A C M) := insert 1 (S.image (inM (A := A) (C := C)))
    refine ⟨⟨G, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    set N := Submodule.span (A × Cᵐᵒᵖ) (G : Set (Tri A C M))
    have h1 : (1 : Tri A C M) ∈ N := Submodule.subset_span (by simp [G])
    have hM : ∀ m : M, (inM m : Tri A C M) ∈ N := by
      intro m
      have hm : m ∈ Submodule.span A (S : Set M) := by rw [hS]; trivial
      induction hm using Submodule.span_induction with
      | mem m hm =>
        refine Submodule.subset_span ?_
        simp only [G, Finset.coe_insert, Finset.coe_image]
        exact Set.mem_insert_of_mem _ ⟨m, hm, rfl⟩
      | zero => rw [inM_zero]; exact zero_mem _
      | add m n _ _ hm hn => rw [inM_add]; exact add_mem hm hn
      | smul a m _ hm =>
        have : (inM (a • m) : Tri A C M) = ((a, (0 : Cᵐᵒᵖ)) : A × Cᵐᵒᵖ) • inM m := by
          rw [diag_smul_eq]
          ext <;> simp [diag, inM]
        rw [this]
        exact Submodule.smul_mem _ _ hm
    have hx : x = ((x.a, x.c) : A × Cᵐᵒᵖ) • (1 : Tri A C M) + inM x.m := by
      rw [diag_smul_eq]
      ext <;> simp [diag, inM]
    rw [hx]
    exact add_mem (Submodule.smul_mem _ _ h1) (hM _)
  exact IsNoetherianRing.of_finite (A × Cᵐᵒᵖ) (Tri A C M)

variable [SMulCommClass C A M]

/-- `(Tri A C M)ᵐᵒᵖ ≃+* Tri C A M`. -/
def opEquiv : (Tri A C M)ᵐᵒᵖ ≃+* Tri C A M where
  toFun x := ⟨x.unop.c.unop, x.unop.m, op x.unop.a⟩
  invFun y := op ⟨y.c.unop, y.m, op y.a⟩
  left_inv x := rfl
  right_inv y := rfl
  map_mul' x y := by
    ext
    · simp
    · simp only [MulOpposite.unop_mul, mul_m, MulOpposite.unop_op]
      exact add_comm _ _
    · simp
  map_add' x y := by ext <;> simp

/-- Right noetherianity of `Tri A C M`. -/
theorem isNoetherianRing_op [IsNoetherianRing C] [IsNoetherianRing Aᵐᵒᵖ] [Module.Finite C M] :
    IsNoetherianRing (Tri A C M)ᵐᵒᵖ := by
  haveI : IsNoetherianRing (Tri C A M) := isNoetherianRing
  exact isNoetherianRing_of_ringEquiv (Tri C A M) (opEquiv (A := A) (C := C) (M := M)).symm

end Noetherian

end Tri

/-! ### JC ⇔ bimodule JC -/

/-- **Bimodule form of Jacobson's conjecture.** For two-sided noetherian rings `A`, `C` and a
module `M` carrying commuting left actions of `A` and `C` (an `A`–`Cᵐᵒᵖ` bimodule), finitely
generated over each, the powers of `J(C)` acting on `M` intersect to zero. -/
def BimoduleJC : Prop :=
  ∀ (A C M : Type u) [Ring A] [Ring C] [AddCommGroup M] [Module A M] [Module C M]
    [SMulCommClass A C M], IsNoetherianRing A → IsNoetherianRing Aᵐᵒᵖ → IsNoetherianRing C →
    IsNoetherianRing Cᵐᵒᵖ → Module.Finite A M → Module.Finite C M →
    ⨅ n : ℕ, (Ring.jacobson C) ^ n • (⊤ : Submodule C M) = ⊥

theorem bimoduleJC_of_jacobsonConjecture (h : JacobsonConjecture.{u}) : BimoduleJC.{u} := by
  intro A C M _ _ _ _ _ _ hA hAo hC hCo hfA hfC
  haveI : SMulCommClass C A M := SMulCommClass.symm A C M
  haveI := hA; haveI := hAo; haveI := hC; haveI := hCo; haveI := hfA; haveI := hfC
  have hT := h (Tri A C M) Tri.isNoetherianRing Tri.isNoetherianRing_op
  rw [eq_bot_iff]
  intro m hm
  rw [Submodule.mem_iInf] at hm
  have hmem : (Tri.inM m : Tri A C M) ∈ ⨅ n : ℕ, (Ring.jacobson (Tri A C M)) ^ n := by
    rw [Submodule.mem_iInf]
    intro n
    cases n with
    | zero => simp [Submodule.pow_zero]
    | succ n => exact Tri.inM_mem_jacobson_pow n (hm n)
  rw [hT, Submodule.mem_bot] at hmem
  rw [Submodule.mem_bot]
  exact Tri.inM_injective (by rw [hmem]; rfl)

theorem jacobsonConjecture_of_bimoduleJC (h : BimoduleJC.{u}) : JacobsonConjecture.{u} := by
  intro R _ hR hRo
  haveI := hR; haveI := hRo
  haveI : IsNoetherianRing Rᵐᵒᵖᵐᵒᵖ := isNoetherianRing_of_ringEquiv R (RingEquiv.opOp R)
  haveI : Module.Finite Rᵐᵒᵖ R := by
    refine ⟨⟨{1}, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    have : x = op x • (1 : R) := by simp
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have key := h Rᵐᵒᵖ R R hRo inferInstance hR hRo inferInstance inferInstance
  rw [eq_bot_iff, ← key]
  intro x hx
  rw [Submodule.mem_iInf] at hx ⊢
  intro n
  have : x = x • (1 : R) := by simp
  rw [this]
  exact Submodule.smul_mem_smul (hx n) Submodule.mem_top

/-- **Jacobson's conjecture is equivalent to its bimodule form** (note 04 Thm 4.1). -/
theorem jacobsonConjecture_iff_bimoduleJC : JacobsonConjecture.{u} ↔ BimoduleJC.{u} :=
  ⟨bimoduleJC_of_jacobsonConjecture, jacobsonConjecture_of_bimoduleJC⟩


end JacobsonConjecture
