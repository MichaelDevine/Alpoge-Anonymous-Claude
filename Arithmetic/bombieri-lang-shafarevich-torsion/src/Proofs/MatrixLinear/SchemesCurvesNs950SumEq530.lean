module
public import Proofs.SchemesCurves.CompleteVarietiesSchemesCurves680

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.SchemesCurvesNs950
open Arithmetic2.CompleteVarieties

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

private theorem sum_eq_lem_530 (c : Fin n → K) (e : Fin n → Derivation ℚ K K) (x : K) :
    (∑ j, c j • e j) x = ∑ j, c j * e j x := by
  change ((∑ j, c j • e j : Derivation ℚ K K) : K →ₗ[ℚ] K) x = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

theorem sum_eq_lem_2550 {τ : Fin n → K} {deriv_sum_eq_of_coeff_lem : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (diff_deriv_eq_lem_12 : ∀ a b, deriv_sum_eq_of_coeff_lem b (τ a) = if a = b then 1 else 0) (D : Derivation ℚ K K) :
    D = ∑ j, D (τ j) • deriv_sum_eq_of_coeff_lem j := by
  have key : ∀ a, deriv_sum_eq_of_coeff_lem.repr D a = D (τ a) := by
    intro a
    conv_rhs => rw [← deriv_sum_eq_of_coeff_lem.sum_repr D]
    rw [sum_eq_lem_530]
    simp [diff_deriv_eq_lem_12]
  conv_lhs => rw [← deriv_sum_eq_of_coeff_lem.sum_repr D]
  simp_rw [key]

theorem matrix_det_eq_lem_306 {τ : Fin n → K} {deriv_sum_eq_of_coeff_lem : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (diff_deriv_eq_lem_12 : ∀ a b, deriv_sum_eq_of_coeff_lem b (τ a) = if a = b then 1 else 0) (d : Fin n → Derivation ℚ K K)
    (u : Fin n → K) :
    matrix_linear_eq_lem_128 d u = matrix_linear_eq_lem_128 (fun j => deriv_sum_eq_of_coeff_lem j) u * (Matrix.of fun j l => d l (τ j)).det := by
  unfold matrix_linear_eq_lem_128
  rw [← Matrix.det_mul]
  congr 1
  ext i l
  rw [Matrix.mul_apply, Matrix.of_apply, sum_eq_lem_2550 diff_deriv_eq_lem_12 (d l), sum_eq_lem_530]
  simp only [Matrix.of_apply, mul_comm]

theorem matrix_det_eq_lem_172 {τ : Fin n → K} {deriv_sum_eq_of_coeff_lem : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (diff_deriv_eq_lem_12 : ∀ a b, deriv_sum_eq_of_coeff_lem b (τ a) = if a = b then 1 else 0) (d : Fin n → Derivation ℚ K K)
    {y : Fin n → K}
    (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) :
    matrix_linear_eq_lem_128 (fun j => deriv_sum_eq_of_coeff_lem j) y * (Matrix.of fun j l => d l (τ j)).det = 1 := by
  rw [← matrix_det_eq_lem_306 diff_deriv_eq_lem_12 d y]
  unfold matrix_linear_eq_lem_128
  have h1 : (Matrix.of fun i l => d l (y i)) = (1 : Matrix (Fin n) (Fin n) K) := by
    ext i l
    rw [Matrix.of_apply, hd, Matrix.one_apply]
  rw [h1, Matrix.det_one]

theorem matrix_det_prod_eq_lem_50 (δ : Fin n → Derivation ℚ K K) (u : Fin n → K) :
    (Matrix.of fun i j => δ j (u i) / u i).det = matrix_linear_eq_lem_128 δ u / ∏ i, u i := by
  have h1 : (Matrix.of fun i j => δ j (u i) / u i) =
      Matrix.diagonal (fun i => (u i)⁻¹) * Matrix.of fun i j => δ j (u i) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, div_eq_inv_mul]
  rw [h1, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib, div_eq_inv_mul]
  rfl

end Arithmetic2.CompleteVarieties.SchemesCurvesNs950
