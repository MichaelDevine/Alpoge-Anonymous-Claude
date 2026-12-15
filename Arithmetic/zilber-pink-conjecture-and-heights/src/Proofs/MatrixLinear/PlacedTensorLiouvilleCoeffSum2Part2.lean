module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
import Proofs.MatrixLinear.PlacedTensorLiouvilleDirectedCoreArithmeticEq
import Proofs.MatrixLinear.ConvexMeasureNs2026ConvexMeasure1094

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666
namespace ConvexMeasureNs2026
namespace MatrixLinearNs2790
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {g g' : Matrix (Fin 2) (Fin 2) K} {X X' : ℕ → M.Sub Unit}

def coeffSumDef_2 (g : Matrix (Fin 2) (Fin 2) K) (X : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (sum_eq_of_has_deriv_lem fun j : Fin e => X j).map (matrixDef_736 g e)

theorem matrix_linear_eq_of_det_lem_10 (hg : g.det ≠ 0) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (matrixDef_736 g e) = A.tensorLiouvilleDef_10 (matrixDef_736 g⁻¹ e) := by
  refine CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 ?_ ?_ A <;> simp [← polynomial_rings_eq_of_matrix_lem_104, hg, matrix_det_coeff_ne_zero_lem]

theorem matrix_eq_zero_of_det_lem_4 (hg : g.det ≠ 0) (hX : ∀ j, X j = ⊤) (e : ℕ) : coeffSumDef_2 g X e = ⊤ := by
  simp only [coeffSumDef_2, hX, convex_measure_eq_lem_6178, matrix_linear_eq_of_det_lem_10 hg, CoreArithmeticNs170.Sub.matrix_mem_lem]

private theorem matrix_linear_eq_zero_of_matrix_lem_84 {u : Matrix (Fin 2) (Fin 2) K} (hu : u 0 1 = 0) {e : ℕ} {i j : Fin e} (h : i < j) :
    matrixDef_736 u e i j = 0 := by
  show (matrixMatrixDef_274 u 0 ^ (j : ℕ) * matrixMatrixDef_274 u 1 ^ (e - 1 - j)).coeff i = 0
  refine Polynomial.X_pow_dvd_iff.1 (dvd_mul_of_dvd_left ?_ _) i h
  simp [matrixMatrixDef_274, hu, mul_pow]

private theorem matrix_linear_le_of_det_mono_lem (hg : g.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    coeffSumDef_2 g' X e ≤ coeffSumDef_2 g X e := by
  have hu := isUnit_iff_ne_zero.2 hg
  have matrix_linear_le_lem_662 : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.mul_apply]
    simp_rw [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply,
      Matrix.mul_nonsing_inv _ hu]
    simp
  rw [coeffSumDef_2, coeffSumDef_2, ← Matrix.nonsing_inv_mul_cancel_right g g' hu, polynomial_rings_eq_of_matrix_lem_104, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (sum_le_of_mono_lem (fun a b hab => hX hab) fun i j hij => matrix_linear_eq_zero_of_matrix_lem_84 matrix_linear_le_lem_662 hij)

theorem matrix_linear_eq_of_det_mono_lem_2 (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    coeffSumDef_2 g' X e = coeffSumDef_2 g X e := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 fun k => by simp [h])
  refine le_antisymm (matrix_linear_le_of_det_mono_lem hg h hX e) (matrix_linear_le_of_det_mono_lem hg' (c := c⁻¹) ?_ hX e)
  rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem matrix_linear_lt_lem_118 {e : ℕ} (y : Fin e → M.W) : arithmeticAction M.W (matrixDef_328 (1 : K) 0 e) y = Fin.cons 0 y := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k <;> simp [matrix_sum_iff_lem_12, matrixDef_328, Fin.val_inj]
  exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp_all

private theorem matrix_linear_eq_lem_10594 {e : ℕ} (y : Fin e → M.W) : arithmeticAction M.W (matrixDef_328 (0 : K) 1 e) y = Fin.snoc y 0 := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k <;>
    simp [matrix_sum_iff_lem_12, matrixDef_328, Fin.val_inj, fun i : Fin e => i.isLt.ne']

private theorem matrix_linear_eq_lem_12678 (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    (sum_eq_of_has_deriv_lem fun j : Fin (e + 1) => X' j) = (sum_eq_of_has_deriv_lem fun j : Fin e => X j).map (matrixDef_328 1 0 e) := by
  ext x
  rw [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6, matrix_linear_iff_lem_502]
  simp_rw [matrix_linear_lt_lem_118]
  constructor
  · intro hx
    have h0 : x 0 = 0 := congrFun (by simpa [h₀] using hx 0) ()
    refine ⟨Fin.tail x, (matrix_linear_iff_lem_502 _ _).2 fun j => by simpa [h, Fin.tail] using hx j.succ, ?_⟩
    rw [← h0, Fin.cons_self_tail]
  · rintro ⟨y, hy, rfl⟩ j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [h₀]
      rfl
    · simpa [h] using (matrix_linear_iff_lem_502 _ _).1 hy j

private theorem matrix_linear_eq_lem_7584 (X : ℕ → M.Sub Unit) (e : ℕ) :
    (sum_eq_of_has_deriv_lem fun j : Fin (e + 1) => X j).tensorLiouvilleDef_10 (matrixDef_328 0 1 e) = sum_eq_of_has_deriv_lem fun j : Fin e => X j := by
  ext y
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, matrix_linear_eq_lem_10594, matrix_linear_iff_lem_502, matrix_linear_iff_lem_502, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, and_iff_left_iff_imp]
  exact fun _ => (X e).1.zero_mem

theorem matrix_linear_eq_lem_2616 (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    coeffSumDef_2 g X' (e + 1) = (coeffSumDef_2 g X e).map (matrixDef_328 (g 0 0) (g 0 1) e) := by
  simp [coeffSumDef_2, matrix_linear_eq_lem_12678 h₀ h, CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticDirectedNs.core_arithmetic_eq_of_matrix_lem_860]

private theorem matrix_linear_eq_of_det_lem_8 (hg : g.det ≠ 0) (e : ℕ) :
    (coeffSumDef_2 g X (e + 1)).tensorLiouvilleDef_10 (matrixDef_328 (g 1 0) (g 1 1) e) = coeffSumDef_2 g X e := by
  have hu := isUnit_iff_ne_zero.2 hg
  have hm : matrixDef_736 g⁻¹ (e + 1) * matrixDef_328 (g 1 0) (g 1 1) e = matrixDef_328 (0 : K) 1 e * matrixDef_736 g⁻¹ e := by
    have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv g hu) 1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h1
    simp [CoreArithmeticDirectedNs.core_arithmetic_eq_of_matrix_lem_860, h1]
  rw [coeffSumDef_2, coeffSumDef_2, matrix_linear_eq_of_det_lem_10 hg, matrix_linear_eq_of_det_lem_10 hg, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, hm, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, matrix_linear_eq_lem_7584]

theorem matrix_linear_eq_of_det_mono_lem_4 (hg : g.det ≠ 0) {α β : K} (h : g 0 0 * β ≠ g 0 1 * α) (hX : Monotone X) (e : ℕ) :
    (coeffSumDef_2 g X (e + 1)).tensorLiouvilleDef_10 (matrixDef_328 α β e) = coeffSumDef_2 g X e := by
  have hg₁ : (!![g 0 0, g 0 1; α, β]).det ≠ 0 := by rw [Matrix.det_fin_two_of]; exact sub_ne_zero.2 h
  have artin_galois_le_lem_3434 : (!![g 0 0, g 0 1; α, β]) 0 = (1 : K) • g 0 := by ext k; fin_cases k <;> simp
  simpa [matrix_linear_eq_of_det_mono_lem_2 hg hg₁ artin_galois_le_lem_3434 hX] using matrix_linear_eq_of_det_lem_8 (X := X) hg₁ e

end MatrixLinearNs2790
end ConvexMeasureNs2026
end PlacedTensorLiouville
