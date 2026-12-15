import Proofs.PolynomialRings.PolynomialRingsNs1080Abs184
import Proofs.CoreArithmetic.CoreArithmeticNs2472MatrixLinear38
set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs1080.CoreArithmeticNs2472
open CoreArithmeticNs1040
section
variable {Γ : List AbsAbsVariant} {a b c d : AbsAbsVariant}
def T (Γ : List AbsAbsVariant) (s : AbsAbsVariant) := {t : ∀ M : MatrixLinearNs1644, ConvexMeasureNs1330 M Γ → M.T s // WittSubspaceNs282 Γ s t}
def F (Γ : List AbsAbsVariant) := {φ : ∀ M : MatrixLinearNs1644, ConvexMeasureNs1330 M Γ → Prop // PolynomialRingsNs1076 Γ φ}
def artin_galois_eq_zero_lem : T (a :: Γ) a := ⟨_, .hd Γ a⟩
def matrix_linear_ne_zero_lem_16 : T (b :: a :: Γ) a := ⟨_, .IsMatrixLinearExistsPred212 b (.hd Γ a)⟩
def matrix_linear_lt_lem_10 : T (c :: b :: a :: Γ) a := ⟨_, .IsMatrixLinearExistsPred212 c (.IsMatrixLinearExistsPred212 b (.hd Γ a))⟩
def matrix_linear_le_lem_368 (a : AbsAbsVariant) (x : MatrixLinearNs2678 a) : T Γ a := ⟨_, .matrix_linear_le_lem_368 Γ a x⟩
def MatrixLinearNs98 (a b c : AbsAbsVariant) (f : MatrixLinearNs2678 a → MatrixLinearNs2678 b → MatrixLinearNs2678 c) (t : T Γ a) (u : T Γ b) : T Γ c := ⟨_, .ap f t.2 u.2⟩
def eq (t u : T Γ a) : F Γ := ⟨_, .eq t.2 u.2⟩
def F.core_arithmetic_eq_lem_174 (φ : F Γ) : F Γ := ⟨_, φ.2.not⟩
def F.core_arithmetic_eq_lem_264 (φ ψ : F Γ) : F Γ := ⟨_, φ.2.and ψ.2⟩
def all (a : AbsAbsVariant) (φ : F (a :: Γ)) : F Γ := ⟨_, φ.2.all⟩
def ad : T Γ .k → T Γ .k → T Γ .k := MatrixLinearNs98 .k .k .k (· + ·)
def artin_galois_le_lem_818 : T Γ .k → T Γ .k → T Γ .k := MatrixLinearNs98 .k .k .k (· * ·)
def matrix_linear_eq_lem_8260 (t : T Γ .k) : T Γ .k := MatrixLinearNs98 .k .k .k (fun x _ => -x) t t
def core_arithmetic_iff_lem_206 (t : T Γ .k) : T Γ .k := MatrixLinearNs98 .k .k .k (fun x _ => x⁻¹) t t
def matrixLinearDef_10 : T Γ .k := matrix_linear_le_lem_368 .k (0 : ℂ)
def matrix_linear_mem_lem_1776 : T Γ .k := matrix_linear_le_lem_368 .k (1 : ℂ)
def polynomial_rings_ne_zero_lem_12 : T Γ .n := matrix_linear_le_lem_368 .n (0 : ℕ)
def matrix_linear_eq_of_mvpoly_poly_lem_4 (t : T Γ .n) : T Γ .n := MatrixLinearNs98 .n .n .n (fun a _ : ℕ => a + 1) t t
def IsAbelianHeightsLePred24 (t : T Γ .n) : T Γ .k := MatrixLinearNs98 .n .n .k (fun a _ : ℕ => (a : ℂ)) t t
def matrix_linear_eq_lem_166 : T Γ .e → T Γ .n → T Γ .k := MatrixLinearNs98 .e .n .k fun e i => e i
def combinatoricsGraphDef_36 : T Γ .k → T Γ .e → T Γ .e := MatrixLinearNs98 .k .e .e fun (x : ℂ) (e : E) (n : ℕ) => (Nat.casesOn n x e : ℂ)
def coreArithmeticDef_10 : T Γ .e → T Γ .k → T Γ .e := MatrixLinearNs98 .e .k .e fun (e : E) (x : ℂ) => matrixLinearDef_38 e x
end
def coreArithmeticDef_732 : F [] := all .k (all .k (all .k ((eq (ad (ad matrix_linear_lt_lem_10 matrix_linear_ne_zero_lem_16) artin_galois_eq_zero_lem) (ad matrix_linear_lt_lem_10 (ad matrix_linear_ne_zero_lem_16 artin_galois_eq_zero_lem))).core_arithmetic_eq_lem_264 ((eq (ad matrixLinearDef_10 artin_galois_eq_zero_lem) artin_galois_eq_zero_lem).core_arithmetic_eq_lem_264 ((eq (ad (matrix_linear_eq_lem_8260 artin_galois_eq_zero_lem) artin_galois_eq_zero_lem) matrixLinearDef_10).core_arithmetic_eq_lem_264
  ((eq (artin_galois_le_lem_818 (artin_galois_le_lem_818 matrix_linear_lt_lem_10 matrix_linear_ne_zero_lem_16) artin_galois_eq_zero_lem) (artin_galois_le_lem_818 matrix_linear_lt_lem_10 (artin_galois_le_lem_818 matrix_linear_ne_zero_lem_16 artin_galois_eq_zero_lem))).core_arithmetic_eq_lem_264 ((eq (artin_galois_le_lem_818 matrix_linear_ne_zero_lem_16 artin_galois_eq_zero_lem) (artin_galois_le_lem_818 artin_galois_eq_zero_lem matrix_linear_ne_zero_lem_16)).core_arithmetic_eq_lem_264 ((eq (artin_galois_le_lem_818 matrix_linear_mem_lem_1776 artin_galois_eq_zero_lem) artin_galois_eq_zero_lem).core_arithmetic_eq_lem_264 (((eq artin_galois_eq_zero_lem matrixLinearDef_10).core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_264 (eq (artin_galois_le_lem_818 artin_galois_eq_zero_lem (core_arithmetic_iff_lem_206 artin_galois_eq_zero_lem)) matrix_linear_mem_lem_1776).core_arithmetic_eq_lem_174).core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_264
    ((eq (core_arithmetic_iff_lem_206 matrixLinearDef_10) matrixLinearDef_10).core_arithmetic_eq_lem_264 ((eq (artin_galois_le_lem_818 matrix_linear_lt_lem_10 (ad matrix_linear_ne_zero_lem_16 artin_galois_eq_zero_lem)) (ad (artin_galois_le_lem_818 matrix_linear_lt_lem_10 matrix_linear_ne_zero_lem_16) (artin_galois_le_lem_818 matrix_linear_lt_lem_10 artin_galois_eq_zero_lem))).core_arithmetic_eq_lem_264 (eq matrixLinearDef_10 matrix_linear_mem_lem_1776).core_arithmetic_eq_lem_174)))))))))))
def coreArithmeticDef_144 : F [] := all .k (all .e (all .n ((eq (IsAbelianHeightsLePred24 polynomial_rings_ne_zero_lem_12) matrixLinearDef_10).core_arithmetic_eq_lem_264 (((eq (IsAbelianHeightsLePred24 (matrix_linear_eq_of_mvpoly_poly_lem_4 artin_galois_eq_zero_lem)) (ad (IsAbelianHeightsLePred24 artin_galois_eq_zero_lem) matrix_linear_mem_lem_1776)).core_arithmetic_eq_lem_264 (eq (IsAbelianHeightsLePred24 (matrix_linear_eq_of_mvpoly_poly_lem_4 artin_galois_eq_zero_lem)) matrixLinearDef_10).core_arithmetic_eq_lem_174).core_arithmetic_eq_lem_264
  ((eq (matrix_linear_eq_lem_166 (combinatoricsGraphDef_36 matrix_linear_lt_lem_10 matrix_linear_ne_zero_lem_16) polynomial_rings_ne_zero_lem_12) matrix_linear_lt_lem_10).core_arithmetic_eq_lem_264 ((eq (matrix_linear_eq_lem_166 (combinatoricsGraphDef_36 matrix_linear_lt_lem_10 matrix_linear_ne_zero_lem_16) (matrix_linear_eq_of_mvpoly_poly_lem_4 artin_galois_eq_zero_lem)) (matrix_linear_eq_lem_166 matrix_linear_ne_zero_lem_16 artin_galois_eq_zero_lem)).core_arithmetic_eq_lem_264 ((eq (matrix_linear_eq_lem_166 (coreArithmeticDef_10 matrix_linear_ne_zero_lem_16 matrix_linear_lt_lem_10) polynomial_rings_ne_zero_lem_12) matrix_linear_mem_lem_1776).core_arithmetic_eq_lem_264
    ((eq (matrix_linear_eq_lem_166 (coreArithmeticDef_10 matrix_linear_ne_zero_lem_16 matrix_linear_lt_lem_10) (matrix_linear_eq_of_mvpoly_poly_lem_4 artin_galois_eq_zero_lem)) (ad (artin_galois_le_lem_818 (matrix_linear_eq_lem_166 (coreArithmeticDef_10 matrix_linear_ne_zero_lem_16 matrix_linear_lt_lem_10) artin_galois_eq_zero_lem) matrix_linear_lt_lem_10) (matrix_linear_eq_lem_166 matrix_linear_ne_zero_lem_16 artin_galois_eq_zero_lem))).core_arithmetic_eq_lem_264 (all .k (eq (matrix_linear_eq_lem_166 (coreArithmeticDef_10 matrix_linear_lt_lem_10 artin_galois_eq_zero_lem) (matrix_linear_eq_of_mvpoly_poly_lem_4 matrix_linear_ne_zero_lem_16)) matrixLinearDef_10).core_arithmetic_eq_lem_174).core_arithmetic_eq_lem_174))))))))
theorem polynomialRingsDef_528 : IsPolyDiscrFinrankExistsPred2 := by
  refine ⟨_, (coreArithmeticDef_732.core_arithmetic_eq_lem_264 coreArithmeticDef_144).2, ⟨fun x y z : ℂ => ⟨add_assoc x y z, zero_add z, neg_add_cancel z, mul_assoc x y z, mul_comm y z, one_mul z,
    fun h => h.2 (mul_inv_cancel₀ (a := z) h.1), inv_zero (G₀ := ℂ), mul_add x y z, zero_ne_one (α := ℂ)⟩, fun (x : ℂ) (e : E) (n : ℕ) => ⟨Nat.cast_zero (R := ℂ),
      ⟨Nat.cast_succ (R := ℂ) n, Nat.cast_ne_zero (R := ℂ).2 n.succ_ne_zero⟩, rfl, rfl, rfl, rfl, fun h => (matrix_linear_exists_of_poly_lem e n).elim h⟩⟩, fun M ⟨h1, h2⟩ => ?_⟩
  let o := M.matrix_linear_le_lem_368 (a := .k) (0 : ℂ)
  let e₀ := M.matrix_linear_le_lem_368 (a := .e) (0 : E)
  have mvpoly_poly_ideal_mem_lem_34 : ∀ a, val_iff_lem_8 M (a + 1) = M.ap (a := .n) (b := .n) (c := .n) (fun a _ : ℕ => a + 1) (val_iff_lem_8 M a) (val_iff_lem_8 M a) := fun a => Function.iterate_succ_apply' _ a _
  have co : ∀ (m : ℕ) (v : ℕ → M.T .k), ∃ e, ∀ i < m, polynomial_rings_eq_lem_1228 M e i = v i := fun m => by
    induction m with
    | zero => exact fun _ => ⟨e₀, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro v
      obtain ⟨e, he⟩ := ih fun i => v (i + 1)
      refine ⟨M.ap (a := .k) (b := .e) (c := .e) (fun (x : ℂ) (e : E) (n : ℕ) => (Nat.casesOn n x e : ℂ)) (v 0) e, fun i l => ?_⟩
      cases i with
      | zero => exact (h2 (v 0) e (val_iff_lem_8 M 0)).2.2.1
      | succ i =>
        rw [polynomial_rings_eq_lem_1228, mvpoly_poly_ideal_mem_lem_34]
        exact Eq.trans (h2 (v 0) e (val_iff_lem_8 M i)).2.2.2.1 (he i (Nat.lt_of_succ_lt_succ l))
  let K : Field (M.T .k) := @Field.ofMinimalAxioms _ ⟨M.ap (a := .k) (b := .k) (c := .k) (· + ·)⟩ ⟨M.ap (a := .k) (b := .k) (c := .k) (· * ·)⟩
    ⟨fun x => M.ap (a := .k) (b := .k) (c := .k) (fun x _ => -x) x x⟩ ⟨fun x => M.ap (a := .k) (b := .k) (c := .k) (fun x _ => x⁻¹) x x⟩ ⟨o⟩ ⟨M.matrix_linear_le_lem_368 (a := .k) (1 : ℂ)⟩
    (fun x y z => (h1 x y z).1) (fun x => (h1 o o x).2.1) (fun x => (h1 o o x).2.2.1) (fun x y z => (h1 x y z).2.2.2.1) (fun x y => (h1 o x y).2.2.2.2.1)
    (fun x => (h1 o o x).2.2.2.2.2.1) (fun x n => by_contra fun q => (h1 o o x).2.2.2.2.2.2.1 ⟨n, q⟩) (h1 o o o).2.2.2.2.2.2.2.1
    (fun x y z => (h1 x y z).2.2.2.2.2.2.2.2.1) ⟨_, _, (h1 o o o).2.2.2.2.2.2.2.2.2⟩
  refine ⟨⟨K, ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩, submodule_mem_lem_6 fun v n => ?_, core_arithmetic_eq_lem_19280 (fun n => M.ap (a := .n) (b := .n) (c := .k) (fun a _ : ℕ => (a : ℂ)) (val_iff_lem_8 M n) (val_iff_lem_8 M n))
    (h2 o e₀ (val_iff_lem_8 M 0)).1 fun n => ?_⟩, fun v m => co m v⟩
  · obtain ⟨e, he⟩ := co (n + 1) v
    obtain ⟨x, hx⟩ := not_forall_not.1 (h2 o e (val_iff_lem_8 M n)).2.2.2.2.2.2
    have : ∀ n, matrixLinearDef_38 (polynomial_rings_eq_lem_1228 M e) x n = polynomial_rings_eq_lem_1228 M (M.ap (a := .e) (b := .k) (c := .e) (fun (e : E) (x : ℂ) => matrixLinearDef_38 e x) e x) n := fun n => by
      induction n with
      | zero => exact Eq.symm (h2 x e (val_iff_lem_8 M 0)).2.2.2.2.1
      | succ n ih =>
        rw [matrixLinearDef_38, ih, polynomial_rings_eq_lem_1228.eq_1 M _ (n + 1), mvpoly_poly_ideal_mem_lem_34]
        exact Eq.symm (h2 x e (val_iff_lem_8 M n)).2.2.2.2.2.1
    refine ⟨polynomial_rings_eq_lem_1228 M e, x, he, ?_⟩
    rw [this, polynomial_rings_eq_lem_1228, mvpoly_poly_ideal_mem_lem_34]
    exact hx
  · simp only [mvpoly_poly_ideal_mem_lem_34]
    exact (h2 o e₀ (val_iff_lem_8 M n)).2.1
end PolynomialRingsNs1080.CoreArithmeticNs2472
