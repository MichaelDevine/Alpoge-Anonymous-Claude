import Proofs.MatrixLinear.BMvpolyPolyCoeff

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs642.MatrixLinearNs1136
open Matrix Complex CoreArithmeticNs192 CoreArithmeticNs192.ConvexMeasureNs1588 MatrixLinearNs642.B
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 IsMultiplicativeSpectrumPoint Lie artinGaloisDef_1040 arithmeticAction den IsSubmoduleEqPred8 IsAbsExistsPred6 absDef_314 artinGaloisDef_132 toR combinatoricsGraphDef_32 ConvexMeasureNs1540 finrankDef_12 matrixLinearDef_666 norm_sum_le_lem PolynomialRingsNs660 coefficientNorm ArtinGaloisNs94 ArtinGaloisNs1838 ConvexMeasureNs386 matrixMatrixDef_250 ArtinGaloisNs1668 submoduleAbsDef)
open PureShimura (MatrixMatrixSumStruct ad matrix_linear_mem_lem_2370 matrix_linear_nonempty_lem_12 matrix_linear_prop_of_mvpoly_poly_lem_2 matrixLinearDef_510 MatrixLinearNs718 IsFrame IsMatrixLinearEqPred634 SchemesCurvesGaloisNs)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : MatrixMatrixSumStruct n} {J₀ : Fin n → ℝ}

theorem matrix_eq_lem_346 (x : Fin n → ℝ) : (ad L ℝ x).map ofReal = ad L ℂ fun i => x i := by
  ext p q; simp [ad, Matrix.sum_apply]

theorem matrix_linear_prop_lem_1724 {γ : GL (Fin n) ℤ} (h : IsMatrixLinearEqPred634 L J₀ γ) {x : Fin n → ℝ} {F : MatrixLinearNs718 L J₀} (f : IsFrame L J₀ x F) :
    IsFrame L J₀ (PureShimura.arithmeticAction γ x) (artinGaloisDef_1108 ℂ γ * of F :) := by
  refine ⟨h.2.subset ⟨x, f.1, rfl⟩, ?_, (rank_mul_eq_right_of_isUnit_det (artinGaloisDef_1108 ℂ γ) (of F)
    (isUnit_det_of_right_inverse (matrix_linear_eq_lem_8980 γ).1)).trans f.2.2⟩
  show (ad L ℝ (PureShimura.arithmeticAction γ x)).map ofReal * (artinGaloisDef_1108 ℂ γ * of F) = I • (artinGaloisDef_1108 ℂ γ * of F)
  rw [matrix_eq_lem_346, show (fun i => ((PureShimura.arithmeticAction γ x i : ℝ) : ℂ)) = artinGaloisDef_1108 ℂ γ *ᵥ fun i => (x i : ℂ) from
    funext fun i => by simp [PureShimura.arithmeticAction, mulVec, dotProduct], ← Matrix.mul_assoc, ← matrix_linear_eq_lem_11240 h, Matrix.mul_assoc, ← matrix_eq_lem_346, f.2.1,
    Matrix.mul_smul]

theorem det_norm_eq_of_matrix_lem_4 {x : Fin n → ℝ} {F : MatrixLinearNs718 L J₀} (f : IsFrame L J₀ x F) {u : Matrix (Fin (matrixLinearDef_510 L J₀)) (Fin (matrixLinearDef_510 L J₀)) ℂ}
    (h : u.det ≠ 0) : IsFrame L J₀ x (of F * u :) := by
  refine ⟨f.1, ?_, (rank_mul_eq_left_of_isUnit_det u (of F) h.isUnit).trans f.2.2⟩
  show (ad L ℝ x).map ofReal * (of F * u) = I • (of F * u)
  rw [← Matrix.mul_assoc, f.2.1, Matrix.smul_mul]

theorem witt_subspace_prop_lem_2 {k : ℕ} {F : Matrix (Fin n) (Fin k) ℂ} (h : F.rank = k) {u v : Matrix (Fin k) (Fin k) ℂ}
    (e : F * u = F * v) : u = v := by
  have a := F.mulVecLin.finrank_range_add_finrank_ker
  rw [show Module.finrank ℂ F.mulVecLin.range = k from h, Module.finrank_fin_fun] at a
  have b := LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (show Module.finrank ℂ F.mulVecLin.ker = 0 by omega))
  exact mvpoly_poly_coeff_eq_lem_76 fun x y => congrArg _ (b (show F *ᵥ u *ᵥ y = F *ᵥ v *ᵥ y by rw [mulVec_mulVec, mulVec_mulVec, e]))

theorem matrixMatrixDef_4 {k : ℕ} (F : Matrix (Fin n) (Fin k) ℂ) (u : Matrix (Fin k) (Fin k) ℂ) :
    ‖((F * u)ᴴ * matrix_linear_mem_lem_2370 L ℂ * (F * u)).det‖ = ‖u.det‖ ^ 2 * ‖(Fᴴ * matrix_linear_mem_lem_2370 L ℂ * F).det‖ := by
  rw [show (F * u)ᴴ * matrix_linear_mem_lem_2370 L ℂ * (F * u) = uᴴ * (Fᴴ * matrix_linear_mem_lem_2370 L ℂ * F) * u by
    simp only [conjTranspose_mul, Matrix.mul_assoc], det_mul, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star]
  ring

theorem matrix_linear_eq_of_matrix_lem_1312 {γ : GL (Fin n) ℤ} (h : IsMatrixLinearEqPred634 L J₀ γ) {k : ℕ} (F : Matrix (Fin n) (Fin k) ℂ) :
    (artinGaloisDef_1108 ℂ γ * F)ᴴ * matrix_linear_mem_lem_2370 L ℂ * (artinGaloisDef_1108 ℂ γ * F) = Fᴴ * matrix_linear_mem_lem_2370 L ℂ * F := by
  conv_rhs => rw [← det_ne_zero_lem_166 h]
  rw [conjTranspose_mul, show (artinGaloisDef_1108 ℂ γ)ᴴ = (artinGaloisDef_1108 ℂ γ)ᵀ from Matrix.ext fun i j => by simp]
  simp only [Matrix.mul_assoc]

end MatrixLinearNs642.MatrixLinearNs1136
