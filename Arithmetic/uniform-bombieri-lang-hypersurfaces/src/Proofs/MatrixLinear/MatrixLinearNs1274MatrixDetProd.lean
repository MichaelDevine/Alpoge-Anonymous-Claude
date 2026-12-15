import Proofs.CoreArithmetic.WittSubspaceNs904PolynomialRingsNs2308

namespace Arithmetic2.WittSubspaceNs904.MatrixLinearNs1274

open Arithmetic2.V.SchemeSetting

theorem matrix_det_prod_eq_lem_32 {k K : Type} [Field k] [Field K] [Algebra k K] {p : ℕ}
    (D : Fin p → Derivation k K K) (w : Fin p → K) :
    matrixDetDerivDef D w = (∏ i, w i)⁻¹ * (Matrix.of fun a i => D a (w i)).det := by
  have hM : (Matrix.of fun a i => D a (w i) / w i) =
      Matrix.of fun a i => (fun j => (w j)⁻¹) i * (Matrix.of fun a i => D a (w i)) a i := by
    ext a i
    simp [div_eq_mul_inv, mul_comm]
  rw [matrixDetDerivDef, hM, Matrix.det_mul_row, Finset.prod_inv_distrib]

theorem matrix_linear_prop_of_matrix_det_lem_58 {k K : Type} [Field k] [Field K] [Algebra k K] {p m t : ℕ} (D : Fin p → Derivation k K K)
    (ev : PluriForm k K p m →ₗ[K] K)
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ z : Fin m → Fin p → K, ev (PiTensorProduct.tprod K fun e => wedgeD k p (z e)) =
      ∏ e, (Matrix.of fun a i => D a (z e i)).det)
    (τ : Fin p → K) (hτ : ∀ a i, D a (τ i) = if a = i then 1 else 0) (f : K) (c : Fin t → K)
    (z : Fin t → Fin m → Fin p → K)
    (h : power_2 k m τ f =
      ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD k p (z a e) : PluriForm k K p m)) :
    f = ∑ a, c a * ∏ e, matrixDetDerivDef D (z a e) := by
  have h1 := congrArg ev h
  have hτ1 : (Matrix.of fun a i => D a (τ i)) = 1 := by
    ext a i
    simp [hτ, Matrix.one_apply]
  simp only [power_2, map_smul, map_sum, matrix_linear_eq_of_mvpoly_poly_lem_12, hτ1, Matrix.det_one, Finset.prod_const_one, smul_eq_mul,
    mul_one] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [matrix_det_prod_eq_lem_32, Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_mul_inv,
    mul_assoc]

end Arithmetic2.WittSubspaceNs904.MatrixLinearNs1274
