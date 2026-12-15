import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.PolynomialRingsNs6
open Matrix
open MatrixLinearNs2372 (ConvexMeasureNs1494)

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem matrix_eq_zero_lem_264 (R : Type) [Ring R] : IsAbsPropPred2 R (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [one_apply, h]

theorem matrix_linear_eq_of_matrix_lem_852 (R : Type) [Ring R] (a : Matrix ι ι ℤ) : IsAbsPropPred2 R aᵀ = (IsAbsPropPred2 R a)ᵀ := by
  ext; simp

theorem witt_subspace_prop_lem_2 (R : Type) [Ring R] (γ : GL ι ℤ) : IsAbsPropPred2 R γ.1 * IsAbsPropPred2 R γ⁻¹.1 = 1 := by
  rw [← matrix_eq_lem_372, Units.mul_inv, matrix_eq_zero_lem_264]

theorem matrix_eq_lem_1066 (R : Type) [Ring R] (γ : GL ι ℤ) : IsAbsPropPred2 R γ⁻¹.1 * IsAbsPropPred2 R γ.1 = 1 := by
  rw [← matrix_eq_lem_372, Units.inv_mul, matrix_eq_zero_lem_264]

theorem matrix_eq_lem_2310 (R : Type) [Ring R] (γ : GL ι ℤ) (X : Matrix ι ι R) : IsAbsPropPred2 R γ.1 * (IsAbsPropPred2 R γ⁻¹.1 * X) = X := by
  rw [← Matrix.mul_assoc, witt_subspace_prop_lem_2, Matrix.one_mul]

theorem matrix_linear_eq_of_matrix_lem_1390 (R : Type) [CommRing R] (γ : GL ι ℤ) (X : Matrix ι ι R) :
    (IsAbsPropPred2 R γ⁻¹.1)ᵀ * ((IsAbsPropPred2 R γ.1)ᵀ * X) = X := by
  rw [← Matrix.mul_assoc, ← transpose_mul, witt_subspace_prop_lem_2, transpose_one, Matrix.one_mul]

theorem inj (γ : GL ι ℤ) : Function.Injective (IsAbsPropPred2 ℝ γ.1).mulVec := fun x y h => by
  have := congrArg (IsAbsPropPred2 ℝ γ⁻¹.1).mulVec h
  simpa only [mulVec_mulVec, matrix_eq_lem_1066, one_mulVec] using this

def matrixDef_778 (L : WittSubspaceNs1120 Γ ι) (γ : GL ι ℤ) : Γ →* Matrix ι ι CoreArithmeticNs2548 where
  toFun s := IsAbsPropPred2 CoreArithmeticNs2548 γ⁻¹.1 * L.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 γ.1
  map_one' := by simp only [map_one, Matrix.mul_one]; exact matrix_eq_lem_1066 CoreArithmeticNs2548 γ
  map_mul' s t := by
    simp only [map_mul, Matrix.mul_assoc, matrix_eq_lem_2310]

end TorsionPoints.P.PolynomialRingsNs6

open Matrix TorsionPoints.P.PolynomialRingsNs6 in
theorem TorsionPoints.P.zmodZmodDef (matrix_linear_eq_lem_4016 : TorsionPoints.MatrixStruct50) : TorsionPoints.IsArtinGaloisExistsPred504 := by
  intro Γ ι _ _ _ L χ mvpoly_poly_log_height_exists_lem_14
  obtain ⟨E, hj, ⟨h_step_hyp_35400, hpd⟩, hinv⟩ := mvpoly_poly_log_height_exists_lem_14
  obtain ⟨γ, w, hw⟩ := matrix_linear_eq_lem_4016 ι (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) hpd
  have heq : (TorsionPoints.IsAbsPropPred2 ℝ γ⁻¹.1 * L.j * TorsionPoints.IsAbsPropPred2 ℝ γ.1)ᵀ * TorsionPoints.IsAbsPropPred2 ℝ (γ.1ᵀ * E * γ.1) =
      (TorsionPoints.IsAbsPropPred2 ℝ γ.1)ᵀ * (L.jᵀ * TorsionPoints.IsAbsPropPred2 ℝ E) * TorsionPoints.IsAbsPropPred2 ℝ γ.1 := by
    rw [TorsionPoints.matrix_eq_lem_372, TorsionPoints.matrix_eq_lem_372, matrix_linear_eq_of_matrix_lem_852]
    simp only [transpose_mul, Matrix.mul_assoc, matrix_linear_eq_of_matrix_lem_1390]
  refine ⟨γ, ⟨TorsionPoints.IsAbsPropPred2 ℝ γ⁻¹.1 * L.j * TorsionPoints.IsAbsPropPred2 ℝ γ.1, matrixDef_778 L γ⟩, γ.1ᵀ * E * γ.1, w, ⟨?_, fun s _ => ?_⟩,
    ⟨?_, fun s _ => ?_⟩, ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩, ?_⟩
  · show TorsionPoints.IsAbsPropPred2 ℝ γ.1 * (TorsionPoints.IsAbsPropPred2 ℝ γ⁻¹.1 * L.j * TorsionPoints.IsAbsPropPred2 ℝ γ.1) = L.j * TorsionPoints.IsAbsPropPred2 ℝ γ.1
    simp only [Matrix.mul_assoc, matrix_eq_lem_2310]
  · show TorsionPoints.IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 γ.1 * (TorsionPoints.IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 γ⁻¹.1 * L.ρ s * TorsionPoints.IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 γ.1) = L.ρ s * TorsionPoints.IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 γ.1
    simp only [Matrix.mul_assoc, matrix_eq_lem_2310]
  · show TorsionPoints.IsAbsPropPred2 ℝ γ⁻¹.1 * L.j = TorsionPoints.IsAbsPropPred2 ℝ γ⁻¹.1 * L.j * TorsionPoints.IsAbsPropPred2 ℝ γ.1 * TorsionPoints.IsAbsPropPred2 ℝ γ⁻¹.1
    simp only [Matrix.mul_assoc, witt_subspace_prop_lem_2, Matrix.mul_one]
  · show TorsionPoints.IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 γ⁻¹.1 * L.ρ s = TorsionPoints.IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 γ⁻¹.1 * L.ρ s * TorsionPoints.IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 γ.1 * TorsionPoints.IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 γ⁻¹.1
    simp only [Matrix.mul_assoc, witt_subspace_prop_lem_2, Matrix.mul_one]
  · show TorsionPoints.IsAbsPropPred2 ℝ γ⁻¹.1 * L.j * TorsionPoints.IsAbsPropPred2 ℝ γ.1 * (TorsionPoints.IsAbsPropPred2 ℝ γ⁻¹.1 * L.j * TorsionPoints.IsAbsPropPred2 ℝ γ.1) = -1
    simp only [Matrix.mul_assoc, matrix_eq_lem_2310]
    rw [← Matrix.mul_assoc L.j L.j, hj, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, matrix_eq_lem_1066]
  · simp only [transpose_mul, transpose_transpose, h_step_hyp_35400, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  · show ((TorsionPoints.IsAbsPropPred2 ℝ γ⁻¹.1 * L.j * TorsionPoints.IsAbsPropPred2 ℝ γ.1)ᵀ * TorsionPoints.IsAbsPropPred2 ℝ (γ.1ᵀ * E * γ.1)).PosDef
    rw [heq]
    have h := hpd.conjTranspose_mul_mul_same (inj γ)
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  · show (TorsionPoints.IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 γ⁻¹.1 * L.ρ s * TorsionPoints.IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 γ.1)ᵀ * TorsionPoints.IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 (γ.1ᵀ * E * γ.1) *
        (TorsionPoints.IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 γ⁻¹.1 * L.ρ s * TorsionPoints.IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 γ.1) = χ s • TorsionPoints.IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 (γ.1ᵀ * E * γ.1)
    rw [TorsionPoints.matrix_eq_lem_372, TorsionPoints.matrix_eq_lem_372, matrix_linear_eq_of_matrix_lem_852]
    simp only [transpose_mul, Matrix.mul_assoc, matrix_linear_eq_of_matrix_lem_1390, matrix_eq_lem_2310]
    rw [show (L.ρ s)ᵀ * (TorsionPoints.IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 E * (L.ρ s * TorsionPoints.IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 γ.1)) =
      ((L.ρ s)ᵀ * TorsionPoints.IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 E * L.ρ s) * TorsionPoints.IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 γ.1 by simp only [Matrix.mul_assoc], hinv s]
    simp only [smul_mul_assoc, mul_smul_comm]
  · show MatrixLinearNs2372.ConvexMeasureNs1494 _ ((TorsionPoints.IsAbsPropPred2 ℝ γ⁻¹.1 * L.j * TorsionPoints.IsAbsPropPred2 ℝ γ.1)ᵀ * TorsionPoints.IsAbsPropPred2 ℝ (γ.1ᵀ * E * γ.1)) w
    rw [heq]
    exact hw
