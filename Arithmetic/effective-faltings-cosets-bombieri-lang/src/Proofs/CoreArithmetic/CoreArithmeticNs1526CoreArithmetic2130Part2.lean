import Mathlib.RingTheory.PowerBasis
import Proofs.CoreArithmetic.CoreArithmeticNs2522ArtinGalois112

namespace CoreArithmeticNs2522.CoreArithmeticNs1526

open Polynomial

variable {s : ℕ} {f : Fin (s + 1) → ℤ}

private def coreArithmeticDef_2130 : CoreArithmeticNs2216 f →ₗ[ℚ] Fin (s + 1) → ℚ where
  toFun x i := x.1 i 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem matrix_sum_eq_lem_86 (x y : CoreArithmeticNs2216 f) (i : Fin (s + 1)) :
    coreArithmeticDef_2130 (x * y) i = ∑ k, x.1 i k * coreArithmeticDef_2130 y k :=
  Matrix.mul_apply (M := x.1) (N := y.1)

private theorem core_arithmetic_ne_of_matrix_abs_lem : ∀ (n : ℕ) (h : n < s + 1), coreArithmeticDef_2130 (matrix_linear_exists_of_poly_lem f ^ n) = Pi.single ⟨n, h⟩ 1
  | 0, _ => funext fun i => by
    rw [pow_zero, Pi.single_apply]
    exact Matrix.one_apply
  | n + 1, h => funext fun i => by
    have ne : (⟨n, by omega⟩ : Fin (s + 1)) ≠ Fin.last s := Fin.ne_of_val_ne (by simp; omega)
    rw [pow_succ', matrix_sum_eq_lem_86, core_arithmetic_ne_of_matrix_abs_lem n (by omega)]
    simp [Pi.single_apply, matrix_linear_exists_of_poly_lem, matrixDef_352, ne, Fin.ext_iff (a := i)]

private theorem inj_eq_lem_446 (x : CoreArithmeticNs2216 f) (i j : Fin (s + 1)) :
    coreArithmeticDef_2130 (x * matrix_linear_exists_of_poly_lem f ^ j.1) i = x.1 i j := by
  rw [matrix_sum_eq_lem_86, core_arithmetic_ne_of_matrix_abs_lem _ j.2]
  simp [Pi.single_apply]

private theorem matrix_inj_sum_eq_lem : Function.Injective (coreArithmeticDef_2130 (f := f)) := fun x y h =>
  Subtype.ext (Matrix.ext fun i j => by
    rw [← inj_eq_lem_446, ← inj_eq_lem_446, mul_comm x, mul_comm y, matrix_sum_eq_lem_86, matrix_sum_eq_lem_86, h])

private theorem sum_eq_lem_768 (v : Fin (s + 1) → ℚ) : coreArithmeticDef_2130 (∑ i, v i • matrix_linear_exists_of_poly_lem f ^ i.1) = v := by
  rw [map_sum]
  simp only [map_smul, core_arithmetic_ne_of_matrix_abs_lem _ (Fin.isLt _), ← Pi.single_smul, smul_eq_mul, mul_one, Fin.eta]
  exact Finset.univ_sum_single v

private noncomputable def MatrixLinearStruct10 : Module.Basis (Fin (s + 1)) ℚ (CoreArithmeticNs2216 f) :=
  .ofEquivFun (.ofBijective coreArithmeticDef_2130 ⟨matrix_inj_sum_eq_lem, fun v => ⟨_, sum_eq_lem_768 v⟩⟩)

private theorem core_arithmetic_eq_lem_100 (x : CoreArithmeticNs2216 f) (i : Fin (s + 1)) : MatrixLinearStruct10.repr x i = coreArithmeticDef_2130 x i := rfl

private theorem core_arithmetic_eq_lem_250 (i : Fin (s + 1)) : MatrixLinearStruct10 i = matrix_linear_exists_of_poly_lem f ^ i.1 :=
  matrix_inj_sum_eq_lem (funext fun j => by
    rw [← core_arithmetic_eq_lem_100, Module.Basis.repr_self, core_arithmetic_ne_of_matrix_abs_lem _ i.2, Finsupp.single_eq_pi_single])

private theorem sum_eq_lem_348 (i : Fin (s + 1)) : coreArithmeticDef_2130 (matrix_linear_exists_of_poly_lem f ^ (s + 1)) i = f i := by
  rw [pow_succ']
  exact (inj_eq_lem_446 (matrix_linear_exists_of_poly_lem f) i (Fin.last s)).trans (ite_eq_left rfl)

theorem sum_eq_lem_270 : matrix_linear_exists_of_poly_lem f ^ (s + 1) = ∑ i, f i • matrix_linear_exists_of_poly_lem f ^ i.1 := by
  refine (matrix_inj_sum_eq_lem ((funext sum_eq_lem_348).trans (sum_eq_lem_768 fun i => (f i : ℚ)).symm)).trans
    ?_
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, zsmul_eq_mul, map_intCast]

theorem sum_eq_zero_of_zmod_lem (v : Fin (s + 1) → ℚ) (j : Fin (s + 1)) :
    (∑ i, v i • matrix_linear_exists_of_poly_lem f ^ i.1 : CoreArithmeticNs2216 f).1 j 0 = v j :=
  congrFun (sum_eq_lem_768 v) j

theorem sum_exists_lem_56 (x : CoreArithmeticNs2216 f) : artin_galois_eq_lem_36 (matrix_linear_exists_of_poly_lem f) x = x :=
  matrix_inj_sum_eq_lem (sum_eq_lem_768 _)

theorem matrix_linear_eq_of_mvpoly_poly_lem_40 {A : Type} [CommRing A] [Algebra ℚ A] {r : A} (h : r ^ (s + 1) = ∑ i,
    f i • r ^ i.1) :
    ∃ ψ : CoreArithmeticNs2216 f →ₐ[ℚ] A, ψ (matrix_linear_exists_of_poly_lem f) = r ∧ ∀ x, ψ x = ∑ i, x.1 i 0 • r ^ i.1 := by
  let powers : PowerBasis ℚ (CoreArithmeticNs2216 f) := ⟨matrix_linear_exists_of_poly_lem f, s + 1, MatrixLinearStruct10, core_arithmetic_eq_lem_250⟩
  have zero : aeval r (minpoly ℚ powers.gen) = 0 := by
    rw [← PowerBasis.minpolyGen_eq, PowerBasis.minpolyGen]
    simp only [map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, ← Algebra.smul_def]
    refine sub_eq_zero.2 (h.trans (Finset.sum_congr rfl fun i _ => ?_))
    rw [← Int.cast_smul_eq_zsmul ℚ, ← sum_eq_lem_348]
    rfl
  have gen : powers.lift r zero (matrix_linear_exists_of_poly_lem f) = r := powers.lift_gen r zero
  refine ⟨powers.lift r zero, gen, fun x => ?_⟩
  conv_lhs => rw [← sum_exists_lem_56 x, artin_galois_eq_lem_36]
  simp only [map_sum, map_smul, map_pow, gen]

theorem sum_exists_lem : ∃ b : Module.Basis (Fin (s + 1)) ℚ (CoreArithmeticNs2216 f), (∀ i, b i = matrix_linear_exists_of_poly_lem f ^ i.1) ∧
    ∀ x, Algebra.leftMulMatrix b x = x.1 :=
  ⟨MatrixLinearStruct10, core_arithmetic_eq_lem_250, fun x => Matrix.ext fun i j => by
    rw [Algebra.leftMulMatrix_eq_repr_mul, core_arithmetic_eq_lem_100, core_arithmetic_eq_lem_250, inj_eq_lem_446]⟩

end CoreArithmeticNs2522.CoreArithmeticNs1526
