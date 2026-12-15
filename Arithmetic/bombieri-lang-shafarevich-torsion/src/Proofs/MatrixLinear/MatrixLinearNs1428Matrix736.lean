import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428PolynomialRingsNs994
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

open scoped Kronecker

variable {g : ℕ}

private def matrixDef_736 (T : AbelianHeightsNs14 g ℝ) : AbelianHeightsNs14 g ℝ := -(Matrix.J (Fin g) ℝ * T)

private def mvpolyPolyMatrixDef_20 (T : AbelianHeightsNs14 g ℝ) : AbelianHeightsNs14 g ℝ := -(T * Matrix.J (Fin g) ℝ)

private def primeDef_30 (i k : PolynomialRingsNs1822 g) : MvPolynomial (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) ℝ :=
  -∑ m, MvPolynomial.C (Matrix.J (Fin g) ℝ i m) * MvPolynomial.X (m, k)

private def mvpolyPolyMatrixDef_134 (l j : PolynomialRingsNs1822 g) : MvPolynomial (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) ℝ :=
  -∑ m, MvPolynomial.X (l, m) * MvPolynomial.C (Matrix.J (Fin g) ℝ m j)

private def mvpolyPolyDef_844 (a b : PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) : MvPolynomial (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) ℝ :=
  primeDef_30 a.1 b.1 * mvpolyPolyMatrixDef_134 b.2 a.2

private theorem matrix_linear_eq_lem_12580 (T : AbelianHeightsNs14 g ℝ) :
    mvpolyPolyMatrixDef_12 mvpolyPolyDef_844 T = matrixDef_736 T ⊗ₖ (mvpolyPolyMatrixDef_20 T)ᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [mvpolyPolyMatrixDef_12, mvpolyPolyDef_844, primeDef_30, mvpolyPolyMatrixDef_134, of_apply, map_mul, map_neg, map_sum,
    MvPolynomial.eval_C, MvPolynomial.eval_X, kroneckerMap_apply, transpose_apply, matrixDef_736,
    mvpolyPolyMatrixDef_20, Matrix.neg_apply, Matrix.mul_apply]

private def matrixDef_778 (g : ℕ) : IsMultiplicativeSpectrumPoint g →* Matrix (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) ℤ where
  toFun γ := γ.1 ⊗ₖ (γ⁻¹).1ᵀ
  map_one' := by simp
  map_mul' γ δ := by
    rw [_root_.mul_inv_rev, Submonoid.coe_mul, Submonoid.coe_mul, transpose_mul, mul_kronecker_mul]

private def matrixDef_698 (g : ℕ) : AbelianHeightsNs14 g ℝ →ₗ[ℝ] Matrix (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) ℝ where
  toFun a := a ⊗ₖ 1 - 1 ⊗ₖ aᵀ
  map_add' a b := by
    simp only [add_kronecker, transpose_add, kronecker_add]
    abel
  map_smul' r a := by
    simp only [smul_kronecker, transpose_smul, kronecker_smul, RingHom.id_apply, smul_sub]

private theorem matrix_linear_eq_lem_10076 (γ : IsMultiplicativeSpectrumPoint g) (b : AbelianHeightsNs14 g ℤ) :
    matrixDef_778 g γ *ᵥ (fun e => b e.1 e.2) = fun e => (γ.1 * b * (γ⁻¹).1) e.1 e.2 := by
  funext e
  simp only [matrixDef_778, MonoidHom.coe_mk, OneHom.coe_mk, mulVec, dotProduct, kroneckerMap_apply,
    transpose_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem matrix_linear_eq_lem_5010 (a b : AbelianHeightsNs14 g ℝ) :
    matrixDef_698 g a *ᵥ (fun e => b e.1 e.2) = fun e => (a * b - b * a) e.1 e.2 := by
  funext e
  simp only [matrixDef_698, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct, Matrix.sub_apply,
    kroneckerMap_apply, transpose_apply, one_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, mul_ite, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.mem_univ, ite_true, Finset.sum_const_zero]
  simp only [mul_comm]

private theorem matrix_linear_prop_lem_702 (T : AbelianHeightsNs14 g ℝ) (hT : IsSubmoduleMatrixEqPred T) :
    (matrixDef_736 T ⊗ₖ (mvpolyPolyMatrixDef_20 T)ᵀ).PosDef := by
  obtain ⟨hsq, -, hpos⟩ := hT
  have h_lt_hyp_1972 : (matrixDef_736 T).PosDef := hpos
  have hmul : matrixDef_736 T * mvpolyPolyMatrixDef_20 T = 1 := by
    simp only [matrixDef_736, mvpolyPolyMatrixDef_20, neg_mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T, hsq, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, J_squared, neg_neg]
  rw [← Matrix.inv_eq_right_inv hmul]
  exact h_lt_hyp_1972.kronecker h_lt_hyp_1972.inv.transpose

private theorem matrix_linear_eq_lem_7868 (γ : IsMultiplicativeSpectrumPoint g) :
    (matrixDef_778 g γ).map (Int.cast : ℤ → ℝ) = complexAnalyticDef_30 ℝ γ ⊗ₖ (complexAnalyticDef_30 ℝ γ⁻¹)ᵀ := by
  ext a b
  simp [matrixDef_778, complexAnalyticDef_30]

private theorem matrix_mem_lem_60 (γ : IsMultiplicativeSpectrumPoint g) : complexAnalyticDef_30 ℝ γ ∈ symplecticGroup (Fin g) ℝ := by
  have matrix_eq_zero_lem_168 : (Matrix.J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = Matrix.J (Fin g) ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, one_apply]
  rw [SymplecticGroup.mem_iff]
  have h := congrArg (fun M => M.map (Int.cast : ℤ → ℝ)) (SymplecticGroup.mem_iff.mp γ.2)
  simpa [complexAnalyticDef_30, Matrix.map_mul_intCast, transpose_map, matrix_eq_zero_lem_168] using h

private theorem complex_analytic_eq_lem_456 (γ : IsMultiplicativeSpectrumPoint g) : complexAnalyticDef_30 ℝ γ⁻¹ * complexAnalyticDef_30 ℝ γ = 1 := by
  simp only [complexAnalyticDef_30]
  rw [← Matrix.map_mul_intCast, ← Submonoid.coe_mul, inv_mul_cancel]
  simp

private theorem matrix_linear_eq_of_matrix_lem_1286 (A C T : AbelianHeightsNs14 g ℝ) (hCA : C * A = 1)
    (hA : Aᵀ * Matrix.J (Fin g) ℝ * A = Matrix.J (Fin g) ℝ)
    (hC : C * Matrix.J (Fin g) ℝ * Cᵀ = Matrix.J (Fin g) ℝ) :
    (A ⊗ₖ Cᵀ)ᵀ * (matrixDef_736 (A * T * C) ⊗ₖ (mvpolyPolyMatrixDef_20 (A * T * C))ᵀ) * (A ⊗ₖ Cᵀ) =
      matrixDef_736 T ⊗ₖ (mvpolyPolyMatrixDef_20 T)ᵀ := by
  rw [← kroneckerMap_transpose, transpose_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul]
  congr 1
  · simp only [matrixDef_736, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    rw [show Aᵀ * (Matrix.J (Fin g) ℝ * (A * T * C)) * A =
        Aᵀ * Matrix.J (Fin g) ℝ * A * T * (C * A) by simp only [Matrix.mul_assoc], hA, hCA,
      Matrix.mul_one]
  · rw [show C * (mvpolyPolyMatrixDef_20 (A * T * C))ᵀ * Cᵀ = (C * mvpolyPolyMatrixDef_20 (A * T * C) * Cᵀ)ᵀ by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]]
    congr 1
    simp only [mvpolyPolyMatrixDef_20, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    rw [show C * (A * T * C * Matrix.J (Fin g) ℝ) * Cᵀ =
        C * A * T * (C * Matrix.J (Fin g) ℝ * Cᵀ) by simp only [Matrix.mul_assoc], hCA, hC,
      Matrix.one_mul]

private theorem matrix_linear_eq_lem_10832 (γ : IsMultiplicativeSpectrumPoint g) (T : AbelianHeightsNs14 g ℝ) :
    ((matrixDef_778 g γ).map (Int.cast : ℤ → ℝ))ᵀ * mvpolyPolyMatrixDef_12 mvpolyPolyDef_844 (complexAnalyticDef_136 ℝ γ T) *
      (matrixDef_778 g γ).map (Int.cast : ℤ → ℝ) = mvpolyPolyMatrixDef_12 mvpolyPolyDef_844 T := by
  rw [matrix_linear_eq_lem_7868, matrix_linear_eq_lem_12580, matrix_linear_eq_lem_12580]
  exact matrix_linear_eq_of_matrix_lem_1286 _ _ T (complex_analytic_eq_lem_456 γ) (SymplecticGroup.mem_iff'.mp (matrix_mem_lem_60 γ))
    (SymplecticGroup.mem_iff.mp (matrix_mem_lem_60 γ⁻¹))

private theorem matrix_linear_eq_of_diff_lem_12 (F : complexAnalyticDef_90 g → AbelianHeightsNs14 g ℝ) (v w : complexAnalyticDef_90 g)
    (hF : ∀ a b, DifferentiableAt ℝ (fun y => F y a b) v) :
    convexMeasureDef_96 ℝ (fun y => matrixDef_736 (F y) ⊗ₖ (mvpolyPolyMatrixDef_20 (F y))ᵀ) v w =
      matrixDef_736 (convexMeasureDef_96 ℝ F v w) ⊗ₖ (mvpolyPolyMatrixDef_20 (F v))ᵀ + matrixDef_736 (F v) ⊗ₖ (mvpolyPolyMatrixDef_20 (convexMeasureDef_96 ℝ F v w))ᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [convexMeasureDef_96, of_apply, kroneckerMap_apply, transpose_apply, matrixDef_736, mvpolyPolyMatrixDef_20,
    Matrix.neg_apply, Matrix.mul_apply, Matrix.add_apply]
  have h1 : HasFDerivAt (fun y => -∑ m, Matrix.J (Fin g) ℝ i m * F y m k)
      (-∑ m, Matrix.J (Fin g) ℝ i m • fderiv ℝ (fun y => F y m k) v) v :=
    (HasFDerivAt.fun_sum fun m _ => (hF m k).hasFDerivAt.const_mul (Matrix.J (Fin g) ℝ i m)).neg
  have h2 : HasFDerivAt (fun y => -∑ m, F y l m * Matrix.J (Fin g) ℝ m j)
      (-∑ m, Matrix.J (Fin g) ℝ m j • fderiv ℝ (fun y => F y l m) v) v :=
    (HasFDerivAt.fun_sum fun m _ => (hF l m).hasFDerivAt.mul_const (Matrix.J (Fin g) ℝ m j)).neg
  rw [HasFDerivAt.fderiv (f := fun y => (-∑ m, Matrix.J (Fin g) ℝ i m * F y m k) *
    -∑ m, F y l m * Matrix.J (Fin g) ℝ m j) (h1.mul h2)]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_eq_mul]
  simp only [mul_comm]
  ring

private theorem matrix_linear_eq_lem_3920 (T D : AbelianHeightsNs14 g ℝ) (hsq : T * T = -1) (hD : D * T + T * D = 0) :
    matrixDef_736 D ⊗ₖ (mvpolyPolyMatrixDef_20 T)ᵀ + matrixDef_736 T ⊗ₖ (mvpolyPolyMatrixDef_20 D)ᵀ =
      matrixDef_736 T ⊗ₖ (mvpolyPolyMatrixDef_20 T)ᵀ * matrixDef_698 g (-(T * D)) := by
  have h_step_hyp_23864 : matrixDef_736 T * -(T * D) = matrixDef_736 D := by
    simp only [matrixDef_736, neg_mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T D, hsq, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg]
  have h_ne_zero_hyp_1494 : -(T * D) * mvpolyPolyMatrixDef_20 T = -mvpolyPolyMatrixDef_20 D := by
    have h_step_hyp_27566 : D * T = -(T * D) := eq_neg_of_add_eq_zero_left hD
    simp only [mvpolyPolyMatrixDef_20, neg_mul_neg, neg_neg]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D T, h_step_hyp_27566, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc T (T * D), ← Matrix.mul_assoc T T D, hsq, Matrix.neg_mul, Matrix.one_mul,
      Matrix.neg_mul, neg_neg]
  simp only [matrixDef_698, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sub, ← mul_kronecker_mul,
    Matrix.mul_one]
  rw [h_step_hyp_23864, ← transpose_mul, h_ne_zero_hyp_1494]
  ext a b
  simp [kroneckerMap_apply]

theorem matrix_linear_eq_lem_8296 : IsComplexAnalyticEqPred330 := by
  intro _ hJ1 _ val_fld_5744 val_fld_6672 g
  refine ⟨{ ρ := matrixDef_778 g, matrix_fld_24 := matrixDef_698 g, Hp := mvpolyPolyDef_844, pos := ?_, inv := ?_, deriv_sum_eq_of_coeff_lem := ?_ },
    matrix_linear_eq_lem_10076, matrix_linear_eq_lem_5010⟩
  · intro v core_arithmetic_eq_lem_15176
    rw [matrix_linear_eq_lem_12580]
    exact matrix_linear_prop_lem_702 _ (hJ1 g (sym v) core_arithmetic_eq_lem_15176).2.1
  · intro γ v core_arithmetic_eq_lem_15176
    rw [((val_fld_5744 g).2.2 γ).2 v core_arithmetic_eq_lem_15176]
    exact matrix_linear_eq_lem_10832 γ (IsAbsExistsPred380 v)
  · intro v core_arithmetic_eq_lem_15176 w
    obtain ⟨hI, hpp⟩ := val_fld_6672 g v core_arithmetic_eq_lem_15176 w
    have hsq : IsAbsExistsPred380 v * IsAbsExistsPred380 v = -1 := (hJ1 g (sym v) core_arithmetic_eq_lem_15176).2.1.1
    have hD : convexMeasureDef_96 ℝ IsAbsExistsPred380 v w * IsAbsExistsPred380 v + IsAbsExistsPred380 v * convexMeasureDef_96 ℝ IsAbsExistsPred380 v w = 0 := by
      simpa [pp, LinearMap.mem_ker] using hpp
    have hdiff : ∀ a b, DifferentiableAt ℝ (fun y => IsAbsExistsPred380 y a b) v := fun a b =>
      ((val_fld_5744 g).2.1 a b v core_arithmetic_eq_lem_15176).differentiableAt
    simp_rw [matrix_linear_eq_lem_12580]
    rw [matrix_linear_eq_of_diff_lem_12 IsAbsExistsPred380 v w hdiff, hI]
    exact matrix_linear_eq_lem_3920 _ _ hsq hD

end MatrixLinearNs2372.MatrixLinearNs1428
