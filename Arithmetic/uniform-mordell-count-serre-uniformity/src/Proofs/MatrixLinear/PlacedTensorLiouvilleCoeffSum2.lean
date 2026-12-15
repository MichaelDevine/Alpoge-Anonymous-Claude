module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4
import Proofs.CoreArithmetic.PlacedTensorLiouvilleDirectedCoreArithmeticEq
import Proofs.MatrixLinear.ConvexMeasureNs2026SumLeMono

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
    A.map (matrixDef_736 g e) = A.tensorLiouvilleDef_10 (matrixDef_736 g⁻¹ e) :=
  matrix_linear_eq_of_matrix_lem_1352 (by rw [← polynomial_rings_eq_of_matrix_lem_104, Matrix.nonsing_inv_mul g hg.isUnit, matrix_det_coeff_ne_zero_lem])
    (by rw [← polynomial_rings_eq_of_matrix_lem_104, Matrix.mul_nonsing_inv g hg.isUnit, matrix_det_coeff_ne_zero_lem]) A

theorem matrix_eq_zero_of_det_lem_4 (hg : g.det ≠ 0) (hX : ∀ j, X j = ⊤) (e : ℕ) : coeffSumDef_2 g X e = ⊤ := by
  simp only [coeffSumDef_2, hX, convex_measure_eq_lem_6178, matrix_linear_eq_of_det_lem_10 hg, matrix_mem_lem]

private theorem matrix_linear_eq_zero_of_matrix_lem_84 {u : Matrix (Fin 2) (Fin 2) K} (hu : u 0 1 = 0) {e : ℕ} {i j : Fin e} (h : i < j) :
    matrixDef_736 u e i j = 0 := by
  rw [matrixDef_736, matrixMatrixDef_274, hu, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    ite_eq_right (not_le.2 (show (i : ℕ) < j from h)), mul_zero]

private theorem matrix_linear_le_of_det_mono_lem (hg : g.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    coeffSumDef_2 g' X e ≤ coeffSumDef_2 g X e := by
  have eq : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 0) 1
    rw [Matrix.mul_apply] at this ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this]
    simp
  rw [coeffSumDef_2, eq, polynomial_rings_eq_of_matrix_lem_104, ← Sub.matrix_eq_lem_46]
  exact Sub.matrix_le_lem_6 _ (sum_le_of_mono_lem (fun _ _ hij => hX hij) fun _ _ => matrix_linear_eq_zero_of_matrix_lem_84 hu)

theorem matrix_linear_eq_of_det_mono_lem_2 (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    coeffSumDef_2 g' X e = coeffSumDef_2 g X e := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 (congrFun (h.trans (zero_smul _ _))))
  exact le_antisymm (matrix_linear_le_of_det_mono_lem hg h hX e) (matrix_linear_le_of_det_mono_lem hg' (c := c⁻¹) (by rw [h, inv_smul_smul₀ hc]) hX e)

private theorem matrix_linear_lt_lem_118 {e : ℕ} (y : Fin e → M.W) : arithmeticAction M.W (matrixDef_328 (1 : K) 0 e) y = Fin.cons 0 y := by
  funext i
  simp only [matrix_sum_iff_lem_12, matrixDef_328, ite_self, add_zero]
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.val_inj]

private theorem matrix_linear_eq_lem_10594 {e : ℕ} (y : Fin e → M.W) : arithmeticAction M.W (matrixDef_328 (0 : K) 1 e) y = Fin.snoc y 0 := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [matrix_sum_iff_lem_12, matrixDef_328, fun j : Fin e => j.2.ne']
  · simp [matrix_sum_iff_lem_12, matrixDef_328, Fin.val_inj]

private theorem matrix_linear_eq_lem_12678 (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    (sum_eq_of_has_deriv_lem fun j : Fin (e + 1) => X' j) = (sum_eq_of_has_deriv_lem fun j : Fin e => X j).map (matrixDef_328 1 0 e) := by
  refine Sub.ext fun x => (matrix_linear_iff_lem_502 _ x).trans (Fin.forall_fin_succ.trans ?_)
  simp only [Sub.polynomial_rings_iff_lem_6, matrix_linear_iff_lem_502, matrix_linear_lt_lem_118, Fin.val_zero, Fin.val_succ, h₀, h]
  constructor
  · rintro ⟨hx₀, hx⟩
    have : x 0 = 0 := congrFun hx₀ ()
    exact ⟨Fin.tail x, hx, this ▸ Fin.cons_self_tail x⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

private theorem matrix_linear_eq_lem_7584 (X : ℕ → M.Sub Unit) (e : ℕ) :
    (sum_eq_of_has_deriv_lem fun j : Fin (e + 1) => X j).tensorLiouvilleDef_10 (matrixDef_328 0 1 e) = sum_eq_of_has_deriv_lem fun j : Fin e => X j := by
  refine Sub.ext fun y => ?_
  simp only [Sub.matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_502, matrix_linear_eq_lem_10594, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc]
  exact and_iff_left (Submodule.zero_mem _)

theorem matrix_linear_eq_lem_2616 (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    coeffSumDef_2 g X' (e + 1) = (coeffSumDef_2 g X e).map (matrixDef_328 (g 0 0) (g 0 1) e) := by
  rw [coeffSumDef_2, coeffSumDef_2, matrix_linear_eq_lem_12678 h₀ h, Sub.matrix_eq_lem_46, Sub.matrix_eq_lem_46, CoreArithmeticDirectedNs.core_arithmetic_eq_of_matrix_lem_860]
  simp

private theorem matrix_linear_eq_of_det_lem_8 (hg : g.det ≠ 0) (e : ℕ) :
    (coeffSumDef_2 g X (e + 1)).tensorLiouvilleDef_10 (matrixDef_328 (g 1 0) (g 1 1) e) = coeffSumDef_2 g X e := by
  have inv := fun j => congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at inv
  rw [coeffSumDef_2, coeffSumDef_2, matrix_linear_eq_of_det_lem_10 hg, matrix_linear_eq_of_det_lem_10 hg, submodule_matrix_abs_lt_lem, CoreArithmeticDirectedNs.core_arithmetic_eq_of_matrix_lem_860, inv, inv,
    ← submodule_matrix_abs_lt_lem, ← matrix_linear_eq_lem_7584 X e]
  simp

theorem matrix_linear_eq_of_det_mono_lem_4 (hg : g.det ≠ 0) {α β : K} (h : g 0 0 * β ≠ g 0 1 * α) (hX : Monotone X) (e : ℕ) :
    (coeffSumDef_2 g X (e + 1)).tensorLiouvilleDef_10 (matrixDef_328 α β e) = coeffSumDef_2 g X e := by
  have det : (!![g 0 0, g 0 1; α, β] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rwa [Matrix.det_fin_two_of, sub_ne_zero]
  have row : (!![g 0 0, g 0 1; α, β] : Matrix (Fin 2) (Fin 2) K) 0 = (1 : K) • g 0 := by
    funext i
    fin_cases i <;> simp
  rw [← matrix_linear_eq_of_det_mono_lem_2 hg det row hX, ← matrix_linear_eq_of_det_mono_lem_2 hg det row hX]
  exact matrix_linear_eq_of_det_lem_8 det e

end MatrixLinearNs2790
end ConvexMeasureNs2026
end PlacedTensorLiouville
