import Proofs.CoreArithmetic.CoreArithmeticNs192MatrixMatrix34

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs192.ConvexMeasureNs1594
open Matrix Complex
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 IsMultiplicativeSpectrumPoint arithmeticAction den IsSubmoduleEqPred8 absDef_314 artinGaloisDef_132)
variable {g : ℕ}

theorem complexAnalyticDef_6 {l m n : Type} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem prod_eq_lem_6 {n : Type} [DecidableEq n] : (1 : Matrix n n ℝ).map ofReal = 1 := Matrix.map_one _ ofReal_zero ofReal_one
def abelian_heights_le_lem_14 (u : AbelianHeightsNs14 g ℝ) (τ : ArtinGaloisNs1088 g) : ArtinGaloisNs1088 g := (u.map ofReal).toBlocks₁₁ * τ + (u.map ofReal).toBlocks₁₂
theorem polynomial_rings_eq_lem_4394 (u : AbelianHeightsNs14 g ℝ) (τ : ArtinGaloisNs1088 g) : u.map ofReal * fromRows τ (1 : ArtinGaloisNs1088 g) = fromRows (abelian_heights_le_lem_14 u τ) (coreArithmeticDef_2830 u τ) := by
  conv_lhs => rw [← fromBlocks_toBlocks (u.map ofReal)]
  rw [fromBlocks_mul_fromRows, mul_one, mul_one]; rfl
theorem sum_eq_lem_32 (A B : ArtinGaloisNs1088 g) : fromCols A (1 : ArtinGaloisNs1088 g) * J (Fin g) ℂ * fromRows B (1 : ArtinGaloisNs1088 g) = B - A := by
  rw [Matrix.mul_assoc, J, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  simp [neg_add_eq_sub]
theorem mvpolyPolySumDef_28 {τ : ArtinGaloisNs1088 g} (h : τ.IsSymm) : τ - τᴴ = (2 * I) • (τ.map im).map ofReal := by
  ext i j
  simp only [Matrix.sub_apply, conjTranspose_apply, h.apply i j, Matrix.smul_apply, map_apply, smul_eq_mul]
  exact (sub_conj _).trans (by push_cast; ring)
theorem diff_det_eq_of_matrix_lem_12 {E n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype n] [DecidableEq n] {A : E → Matrix n n ℂ}
    (h : ∀ i j, Differentiable ℂ fun x => A x i j) : Differentiable ℂ fun x => (A x).det := by
  simp only [det_apply']
  exact Differentiable.fun_sum fun σ _ x =>
    ((HasFDerivAt.finsetProd fun i _ => (h _ _ x).hasFDerivAt).differentiableAt).const_mul _

theorem matrix_linear_prop_of_matrix_lem (l1 : MatrixLinearNs2372.coefficientNorm) {u : AbelianHeightsNs14 g ℝ} (hu : u ∈ symplecticGroup (Fin g) ℝ) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) :
    IsUnit (coreArithmeticDef_2830 u τ).det ∧ convexMeasureDef_382 u τ ∈ absDef_314 g ∧ artinGaloisDef_132 (convexMeasureDef_382 u τ) = u * artinGaloisDef_132 τ * u⁻¹ ∧
      ‖(coreArithmeticDef_2830 u τ).det‖ ^ 2 * ((convexMeasureDef_382 u τ).map im).det = (τ.map im).det := by
  obtain ⟨-, -, p, -, c⟩ := (l1 g).1 τ h
  have d := SymplecticGroup.symplectic_det hu
  have s := SymplecticGroup.mem_iff'.1 hu
  have core_arithmetic_iff_lem_206 : u⁻¹.map ofReal * (u.map ofReal * fromRows τ (1 : ArtinGaloisNs1088 g)) = fromRows τ (1 : ArtinGaloisNs1088 g) := by
    rw [← Matrix.mul_assoc, ← complexAnalyticDef_6, nonsing_inv_mul _ d, prod_eq_lem_6, Matrix.one_mul]
  have e : (u * artinGaloisDef_132 τ * u⁻¹).map ofReal * fromRows (abelian_heights_le_lem_14 u τ) (coreArithmeticDef_2830 u τ) = I • fromRows (abelian_heights_le_lem_14 u τ) (coreArithmeticDef_2830 u τ) := by
    rw [← polynomial_rings_eq_lem_4394, complexAnalyticDef_6, complexAnalyticDef_6, Matrix.mul_assoc, core_arithmetic_iff_lem_206, Matrix.mul_assoc, (c _).2 rfl, Matrix.mul_smul]
  have p' : (-(J (Fin g) ℝ * (u * artinGaloisDef_132 τ * u⁻¹))).PosDef := by
    convert p.conjTranspose_mul_mul_same (B := u⁻¹)
      (mulVec_injective_iff_isUnit.2 (isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2 d))) using 1
    have : u⁻¹ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * u := by
      nth_rewrite 1 [← s]
      rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_nonsing_inv _ d, transpose_one, one_mul]
    rw [conjTranspose_eq_transpose_of_trivial, MatrixLinearNs2372.matrixMatrixDef_250, mul_neg, neg_mul, ← mul_assoc u⁻¹ᵀ, this]
    simp only [mul_assoc]
  generalize u * artinGaloisDef_132 τ * u⁻¹ = Y at e p'
  have polynomial_rings_eq_of_mvpoly_poly_lem_1356 : Y.toBlocks₂₁.PosDef := by
    convert p'.submatrix Sum.inl_injective using 1
    ext i j; simp [J, mul_apply, toBlocks₂₁, one_apply]
  have e2 : Y.toBlocks₂₁.map ofReal * abelian_heights_le_lem_14 u τ + Y.toBlocks₂₂.map ofReal * coreArithmeticDef_2830 u τ = I • coreArithmeticDef_2830 u τ := by
    rw [← fromBlocks_toBlocks (Y.map ofReal), fromBlocks_mul_fromRows] at e
    exact congrArg toRows₂ e
  obtain ⟨σ, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ : ∃ σ : ArtinGaloisNs1088 g, abelian_heights_le_lem_14 u τ = σ * coreArithmeticDef_2830 u τ ∧ σ.map im = Y.toBlocks₂₁⁻¹ :=
    ⟨I • Y.toBlocks₂₁⁻¹.map ofReal - (Y.toBlocks₂₁⁻¹ * Y.toBlocks₂₂).map ofReal, by
      rw [complexAnalyticDef_6, sub_mul, smul_mul_assoc, ← mul_smul_comm, ← e2, mul_add, mul_assoc, add_sub_cancel_right, ← mul_assoc,
        ← complexAnalyticDef_6, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 polynomial_rings_eq_of_mvpoly_poly_lem_1356.isUnit), prod_eq_lem_6, one_mul], by ext; simp⟩
  have matrix_linear_eq_lem_8308 : u.map ofReal * fromRows τ (1 : ArtinGaloisNs1088 g) = fromRows σ (1 : ArtinGaloisNs1088 g) * coreArithmeticDef_2830 u τ := by
    rw [polynomial_rings_eq_lem_4394, fromRows_mul, one_mul, matrix_linear_eq_lem_9940]
  have q : IsUnit (coreArithmeticDef_2830 u τ).det := by
    rw [matrix_linear_eq_lem_8308, ← Matrix.mul_assoc, polynomial_rings_eq_lem_4394, fromRows_mul] at core_arithmetic_iff_lem_206
    exact isUnit_det_of_left_inverse (congrArg toRows₂ core_arithmetic_iff_lem_206)
  have q' := (isUnit_iff_isUnit_det _).2 q
  rw [show convexMeasureDef_382 u τ = σ from (congrArg (· * _) matrix_linear_eq_lem_9940).trans (mul_nonsing_inv_cancel_right _ _ q)]
  have k : ∀ A B Q : ArtinGaloisNs1088 g, fromCols A (1 : ArtinGaloisNs1088 g) * uᵀ.map ofReal = Q * fromCols B (1 : ArtinGaloisNs1088 g) →
      Q * (σ - B) * coreArithmeticDef_2830 u τ = τ - A := fun A B Q a => by
    rw [← sum_eq_lem_32, ← sum_eq_lem_32, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a, Matrix.mul_assoc, ← matrix_linear_eq_lem_8308]
    nth_rewrite 2 [← map_J _ ofRealHom]
    rw [← s]
    erw [complexAnalyticDef_6, complexAnalyticDef_6, map_J _ ofRealHom]
    simp only [Matrix.mul_assoc]
  have matrix_exists_lem_38 := k τᵀ σᵀ (coreArithmeticDef_2830 u τ)ᵀ (by
    simpa only [transpose_mul, transpose_fromRows, transpose_one, transpose_map] using congrArg transpose matrix_linear_eq_lem_8308)
  have polynomialRingsDef_150 := k τᴴ σᴴ (coreArithmeticDef_2830 u τ)ᴴ (by
    have := congrArg conjTranspose matrix_linear_eq_lem_8308
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_one,
      show (u.map ofReal)ᴴ = uᵀ.map ofReal by ext; simp] at this)
  rw [h.1.eq, sub_self, q'.mul_left_eq_zero, ((isUnit_transpose _).2 q').mul_right_eq_zero, sub_eq_zero] at matrix_exists_lem_38
  have hσ : σ ∈ absDef_314 g := ⟨matrix_exists_lem_38.symm, matrix_linear_eq_lem_662 ▸ polynomial_rings_eq_of_mvpoly_poly_lem_1356.inv⟩
  refine ⟨q, hσ, ((((l1 g).1 σ hσ).2.2.2.2 _).1 ?_).symm, ?_⟩
  · rw [← polynomial_rings_eq_lem_4394, matrix_linear_eq_lem_8308, ← Matrix.mul_assoc, ← Matrix.smul_mul] at e
    exact (mul_nonsing_inv_cancel_right _ _ q).symm.trans (by rw [e, mul_nonsing_inv_cancel_right _ _ q])
  · rw [mvpolyPolySumDef_28 h.1, mvpolyPolySumDef_28 hσ.1, mul_smul_comm, smul_mul_assoc] at polynomialRingsDef_150
    have := congrArg det (smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) polynomialRingsDef_150)
    rw [det_mul, det_mul, det_conjTranspose, mul_right_comm, star_def, conj_mul'] at this
    erw [← ofRealHom.map_det, ← ofRealHom.map_det] at this
    exact ofReal_injective (by push_cast; exact this)

theorem core_arithmetic_eq_lem_24658 (l1 : MatrixLinearNs2372.coefficientNorm) : IsPolynomialRingsExistsPred286 := by
  refine fun g => ⟨fun δ τ => ?_, fun δ => ?_, fun τ => ?_, fun u hu => ?_⟩
  · have : (matrixMatrixDef_34 δ).map ofReal = δ.1.map (Int.cast : ℤ → ℂ) := by ext; simp [matrixMatrixDef_34]
    simp only [convexMeasureDef_382, coreArithmeticDef_2830, this]
    exact ⟨rfl, rfl⟩
  · have := congrArg (·.map (Int.castRingHom ℝ)) (SymplecticGroup.mem_iff'.1 δ.2)
    simp only [Matrix.map_mul, map_J] at this
    exact SymplecticGroup.mem_iff'.2 this
  · have := polynomial_rings_eq_lem_4394 1 τ
    rw [prod_eq_lem_6, Matrix.one_mul, fromRows_ext_iff] at this
    change abelian_heights_le_lem_14 1 τ * _ = _
    rw [← this.1, ← this.2, inv_one, mul_one]
  have a : ∀ A B : ArtinGaloisNs1088 g, ∀ i j, Differentiable ℂ fun x : Fin g → Fin g → ℂ => (A * Matrix.of x + B) i j := fun A B i j => by
    simp only [Matrix.add_apply, mul_apply, of_apply]
    fun_prop
  have b : Differentiable ℂ fun x : Fin g → Fin g → ℂ => (coreArithmeticDef_2830 u (Matrix.of x)).det := diff_det_eq_of_matrix_lem_12 (a _ _)
  refine ⟨b.differentiableOn, fun p q => ?_, fun τ h => ?_⟩
  · simp only [ComplexAnalyticNs154, convexMeasureDef_382, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_apply (N := _ • _), Matrix.smul_apply, adjugate_apply,
      smul_eq_mul]
    refine DifferentiableOn.fun_sum fun k _ => (a _ _ _ _).differentiableOn.mul (.mul
      (b.differentiableOn.inv fun x h => (matrix_linear_prop_of_matrix_lem l1 hu h).1.ne_zero) (Differentiable.differentiableOn ?_))
    refine diff_det_eq_of_matrix_lem_12 fun i j => ?_
    simp only [updateRow_apply]
    split_ifs
    exacts [differentiable_const _, a _ _ _ _]
  · obtain ⟨q, c1, c2, matrix_linear_eq_lem_12938⟩ := matrix_linear_prop_of_matrix_lem l1 hu h
    refine ⟨c1, c2, matrix_linear_eq_lem_12938, fun v _ => ?_⟩
    have := polynomial_rings_eq_lem_4394 (v * u) τ
    rw [complexAnalyticDef_6, Matrix.mul_assoc, polynomial_rings_eq_lem_4394, ← nonsing_inv_mul_cancel_right _ (abelian_heights_le_lem_14 u τ) q] at this
    nth_rewrite 3 [← one_mul (coreArithmeticDef_2830 u τ)] at this
    rw [← fromRows_mul, ← Matrix.mul_assoc, polynomial_rings_eq_lem_4394, fromRows_mul, fromRows_ext_iff] at this
    refine ⟨?_, this.2.symm⟩
    change abelian_heights_le_lem_14 _ _ * _ = abelian_heights_le_lem_14 _ _ * _
    rw [← this.1, ← this.2, Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ q]
    rfl

end CoreArithmeticNs192.ConvexMeasureNs1594
