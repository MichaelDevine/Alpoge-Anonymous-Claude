import Proofs.MatrixLinear.ComplexAnalyticNs108MatrixLinearLe
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
variable {g : ℕ}

theorem matrix_eq_lem_2256 (γ δ : IsMultiplicativeSpectrumPoint g) : complexAnalyticDef_30 ℝ (γ * δ) = complexAnalyticDef_30 ℝ γ * complexAnalyticDef_30 ℝ δ := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem matrix_eq_lem_336 : complexAnalyticDef_30 ℝ (1 : IsMultiplicativeSpectrumPoint g) = 1 := Matrix.map_one _ (by simp) (by simp)
theorem matrix_linear_eq_lem_238 (γ : IsMultiplicativeSpectrumPoint g) : (complexAnalyticDef_30 ℝ γ)ᵀ * J (Fin g) ℝ * complexAnalyticDef_30 ℝ γ = J (Fin g) ℝ := by
  have hm : ∀ a b : AbelianHeightsNs14 g ℤ, (a * b).map (Int.cast : ℤ → ℝ) = a.map Int.cast * b.map Int.cast :=
    fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  have matrix_eq_zero_lem_168 : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
  unfold complexAnalyticDef_30
  rw [← matrix_eq_zero_lem_168, ← transpose_map, ← hm, ← hm, SymplecticGroup.mem_iff'.1 γ.2]

theorem matrix_linear_eq_lem_5132 (sqrtNormIntegralDef : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) (τ : ArtinGaloisNs1088 g) (hτ : τ ∈ absDef_314 g) (x : artinGaloisDef_1040 g → ℝ) :
    complexAnalyticDef (arithmeticAction γ.1 τ) (complexAnalyticDef_30 ℝ γ *ᵥ x) = complexAnalyticDef τ x := by
  have e0 : toR (combinatoricsGraphDef_32 γ.1) = complexAnalyticDef_30 ℝ γ := by ext i j; simp [toR, combinatoricsGraphDef_32, complexAnalyticDef_30]
  have e1 : complexAnalyticDef_30 ℝ γ⁻¹ * complexAnalyticDef_30 ℝ γ = 1 := by rw [← matrix_eq_lem_2256, inv_mul_cancel, matrix_eq_lem_336]
  have e := (((sqrtNormIntegralDef g).2.2.2 _ ((sqrtNormIntegralDef g).2.1 γ).1).2 τ hτ).2.1
  rw [← (sqrtNormIntegralDef g).1, e0, inv_eq_left_inv e1] at e
  have matrix_linear_eq_lem_9940 : (complexAnalyticDef_30 ℝ γ)ᵀ * (matrixMatrixDef_250 (arithmeticAction γ.1 τ) * complexAnalyticDef_30 ℝ γ) = matrixMatrixDef_250 τ := by
    unfold matrixMatrixDef_250
    rw [e]
    calc _ = -((complexAnalyticDef_30 ℝ γ)ᵀ * J (Fin g) ℝ * complexAnalyticDef_30 ℝ γ * artinGaloisDef_132 τ * (complexAnalyticDef_30 ℝ γ⁻¹ * complexAnalyticDef_30 ℝ γ)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = _ := by rw [e1, matrix_linear_eq_lem_238, Matrix.mul_one]
  unfold complexAnalyticDef
  rw [← matrix_linear_eq_lem_9940, mulVec_mulVec, ← mulVec_mulVec x (complexAnalyticDef_30 ℝ γ)ᵀ, dotProduct_mulVec x, vecMul_transpose]

theorem matrix_linear_prop_of_matrix_lem_154 {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (hQ : Q.PosDef) (B : ℝ)
    (h : ∀ i, Q i i ≤ B) : AbelianHeightsNs314 B Q := by
  intro i j
  have hs : Q j i = Q i j := by simpa using hQ.isHermitian.apply i j
  have h1 := hQ.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have h2 := hQ.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct, one_mul,
    mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply, hs] at h1 h2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h i, h j]

theorem matrix_abs_eq_lem_28 (B : ℝ) (A : AbelianHeightsNs14 g ℝ) (h : AbelianHeightsNs314 B A) : AbelianHeightsNs314 B (J (Fin g) ℝ * A) := by
  rintro (i | i) j
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h (.inr i) j
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h (.inl i) j

theorem matrix_abs_eq_lem_50 (B : ℝ) (A : AbelianHeightsNs14 g ℝ) (h : AbelianHeightsNs314 B A) : AbelianHeightsNs314 B (A * J (Fin g) ℝ) := by
  rintro i (j | j)
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h i (.inr j)
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h i (.inl j)

theorem matrix_linear_le_lem_798 (τ : ArtinGaloisNs1088 g) (i : artinGaloisDef_1040 g) : complexAnalyticDef τ (Pi.single i 1) = matrixMatrixDef_250 τ i i := by simp [complexAnalyticDef]

theorem matrix_linear_le_lem_242 (τ : ArtinGaloisNs1088 g) (B : ℝ) (h : AbelianHeightsNs314 B (artinGaloisDef_132 τ)) (i : artinGaloisDef_1040 g) : complexAnalyticDef τ (Pi.single i 1) ≤ B := by
  rw [matrix_linear_le_lem_798]
  exact (neg_le_abs _).trans (matrix_abs_eq_lem_28 B _ h i i)

theorem matrix_linear_le_lem_1754 (l1 : coefficientNorm) (τ : ArtinGaloisNs1088 g) (hτ : τ ∈ absDef_314 g) (B : ℝ) (h : AbelianHeightsNs314 B (artinGaloisDef_132 τ)) (y : artinGaloisDef_1040 g → ℝ) (i : artinGaloisDef_1040 g) :
    0 < B ∧ y i ^ 2 ≤ B * complexAnalyticDef τ y := by
  obtain ⟨h1, -, hP, -⟩ := (l1 g).1 τ hτ
  have hB : 0 < B := lt_of_lt_of_le (by rw [matrix_linear_le_lem_798]; exact hP.diag_pos) (matrix_linear_le_lem_242 τ B h i)
  have e : matrixMatrixDef_250 τ * -(artinGaloisDef_132 τ * J (Fin g) ℝ) = 1 := by
    unfold matrixMatrixDef_250
    rw [neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (artinGaloisDef_132 τ), h1, neg_one_mul, Matrix.mul_neg, J_squared, neg_neg]
  have e0 : matrixMatrixDef_250 τ *ᵥ (-(artinGaloisDef_132 τ * J (Fin g) ℝ) *ᵥ Pi.single i 1) = Pi.single i 1 := by rw [mulVec_mulVec, e, one_mulVec]
  have hz : (-(artinGaloisDef_132 τ * J (Fin g) ℝ) *ᵥ Pi.single i 1) i ≤ B := by
    rw [mulVec_single_one]
    exact (neg_le_abs _).trans (matrix_abs_eq_lem_50 B _ h i i)
  generalize -(artinGaloisDef_132 τ * J (Fin g) ℝ) *ᵥ Pi.single i 1 = z at e0 hz
  have hs : (matrixMatrixDef_250 τ)ᵀ = matrixMatrixDef_250 τ := by simpa using hP.isHermitian.eq
  have e2 : z ⬝ᵥ matrixMatrixDef_250 τ *ᵥ y = y i := by rw [dotProduct_mulVec, ← mulVec_transpose, hs, e0]; simp
  have matrix_linear_eq_lem_9940 := hP.posSemidef.dotProduct_mulVec_nonneg (B • y - y i • z)
  simp only [star_trivial, mulVec_sub, mulVec_smul, e0, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, e2, dotProduct_single, mul_one, Pi.sub_apply, Pi.smul_apply] at matrix_linear_eq_lem_9940
  refine ⟨hB, le_of_mul_le_mul_left ?_ hB⟩
  unfold complexAnalyticDef
  nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg (y i))]

theorem matrix_linear_prop_lem_950 (l1 : coefficientNorm) (τ τ' : ArtinGaloisNs1088 g) (hτ' : τ' ∈ absDef_314 g) (B μ : ℝ) (A : AbelianHeightsNs14 g ℝ) (hμ : 0 ≤ μ) (h : AbelianHeightsNs314 B (artinGaloisDef_132 τ))
    (h' : AbelianHeightsNs314 B (artinGaloisDef_132 τ')) (hA : ∀ x, complexAnalyticDef τ' (A *ᵥ x) ≤ μ ^ 2 * complexAnalyticDef τ x) (C : ℝ) (hC : 1 ≤ C) : AbelianHeightsNs314 (C * B * μ) A := by
  intro i j
  obtain ⟨hB, h1⟩ := matrix_linear_le_lem_1754 l1 τ' hτ' B h' (A *ᵥ Pi.single j 1) i
  have h2 := (hA (Pi.single j 1)).trans (mul_le_mul_of_nonneg_left (matrix_linear_le_lem_242 τ B h j) (sq_nonneg μ))
  have h3 : A i j ^ 2 ≤ (B * μ) ^ 2 := by
    have e : (A *ᵥ Pi.single j 1) i = A i j := by simp
    rw [e] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 hB.le]
  have h4 := abs_le_of_sq_le_sq' h3 (by positivity)
  have h5 : B * μ ≤ C * B * μ := by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hC
  rw [Real.norm_eq_abs]
  exact (abs_le.2 h4).trans h5

theorem matrix_linear_eq_lem_12954 (τ : ArtinGaloisNs1088 g) (hτ : τ ∈ absDef_314 g) (B : ℝ) (hB : 1 ≤ B) (h : AbelianHeightsNs314 B (artinGaloisDef_132 τ)) : AbelianHeightsNs314 ((g + 1) * B ^ 2) τ := by
  have hY : AbelianHeightsNs314 B (τ.map im) := by
    refine matrix_linear_prop_of_matrix_lem_154 _ hτ.2 B fun i => le_trans ?_ (matrix_linear_le_lem_242 τ B h (.inr i))
    have e : (Pi.single (.inr i) 1 : artinGaloisDef_1040 g → ℝ) = Sum.elim (0 : Fin g → ℝ) (Pi.single i 1) := by
      ext (j | j) <;> simp [Pi.single_apply]
    have := hτ.2.inv.posSemidef.dotProduct_mulVec_nonneg (0 - τ.map re *ᵥ Pi.single i 1)
    rw [star_trivial] at this
    rw [e, matrix_linear_eq_lem_1002 τ hτ.1]
    refine le_add_of_nonneg_of_le this (le_of_eq ?_)
    simp
  intro i j
  have e : τ.map re = τ.map re * (τ.map im)⁻¹ * τ.map im := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hτ.2.det_pos.ne'.isUnit, Matrix.mul_one]
  have hX : |(τ i j).re| ≤ g * B ^ 2 := by
    have e1 : (τ i j).re = ∑ k, (τ.map re * (τ.map im)⁻¹) i k * τ.map im k j := congrFun (congrFun e i) j
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (B ^ 2) fun k _ => ?_).trans (by simp))
    rw [abs_mul, sq]
    exact mul_le_mul (h (.inl i) (.inl k)) (hY k j) (abs_nonneg _) (by linarith)
  have hY' : |(τ i j).im| ≤ B := hY i j
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  nlinarith

theorem matrix_linear_le_lem_506 : IsComplexAnalyticEqPred212 := by
  intro l1 sqrtNormIntegralDef g
  have hC : (1 : ℝ) ≤ g + 1 := by simp
  have hn : ∀ τ ∈ absDef_314 g, ∀ x, 0 ≤ complexAnalyticDef τ x := fun τ hτ x =>
    ((l1 g).1 τ hτ).2.2.1.posSemidef.dotProduct_mulVec_nonneg x
  have hx : ∀ (γ : IsMultiplicativeSpectrumPoint g) (x : artinGaloisDef_1040 g → ℝ), complexAnalyticDef_30 ℝ γ *ᵥ (complexAnalyticDef_30 ℝ γ⁻¹ *ᵥ x) = x := fun γ x => by
    rw [mulVec_mulVec, ← matrix_eq_lem_2256, mul_inv_cancel, matrix_eq_lem_336, one_mulVec]
  have IsConvexMeasureExistsPred82 : ∀ (γ : IsMultiplicativeSpectrumPoint g) (B : ℝ), AbelianHeightsNs314 B (complexAnalyticDef_30 ℝ γ) → AbelianHeightsNs314 B γ.1 := fun γ B h i j => by
    rw [← Int.norm_cast_real]
    exact h i j
  refine ⟨g + 1, hC, fun τ hτ => ⟨fun γ x => matrix_linear_eq_lem_5132 sqrtNormIntegralDef γ τ hτ x, matrix_linear_eq_lem_12954 τ hτ, fun x => by simp, fun τ' hτ' =>
    ⟨fun B μ A hμ h h' hA => matrix_linear_prop_lem_950 l1 τ τ' hτ' B μ A hμ h h' hA _ hC, fun κ hκ hE =>
      ⟨fun x => (hE x).symm, fun κ' hκ' x => ⟨?_, ?_⟩, fun κ' τ'' hκ' h_exp_le_hyp_114 x => ⟨?_, ?_⟩, fun γ x => ?_,
        fun B h => ?_, fun B γ e h => ⟨IsConvexMeasureExistsPred82 _ _ ?_, IsConvexMeasureExistsPred82 _ _ ?_⟩⟩⟩⟩⟩
  · exact (hE x).1.trans (mul_le_mul_of_nonneg_right hκ' (hn τ hτ x))
  · exact (hE x).2.trans (mul_le_mul_of_nonneg_right hκ' (hn τ' hτ' x))
  · refine (h_exp_le_hyp_114 x).1.trans ((mul_le_mul_of_nonneg_left (hE x).1 hκ').trans (le_of_eq ?_))
    ring
  · refine (hE x).2.trans ((mul_le_mul_of_nonneg_left (h_exp_le_hyp_114 x).2 (by linarith)).trans (le_of_eq ?_))
    ring
  · change complexAnalyticDef _ _ ≤ κ * complexAnalyticDef _ _ ∧ complexAnalyticDef _ _ ≤ κ * complexAnalyticDef _ _
    rw [← hx γ x, matrix_linear_eq_lem_5132 sqrtNormIntegralDef γ τ hτ, matrix_linear_eq_lem_5132 sqrtNormIntegralDef γ τ' hτ']
    exact hE _
  · have e : artinGaloisDef_132 τ' = J (Fin g) ℝ * matrixMatrixDef_250 τ' := by
      unfold matrixMatrixDef_250
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, neg_one_mul, neg_neg]
    rw [e]
    refine matrix_abs_eq_lem_28 _ _ (matrix_linear_prop_of_matrix_lem_154 _ ((l1 g).1 τ' hτ').2.2.1 _ fun i => ?_)
    rw [← matrix_linear_le_lem_798]
    exact (hE _).1.trans (mul_le_mul_of_nonneg_left (matrix_linear_le_lem_242 τ B h i) (by linarith))
  · refine matrix_linear_prop_lem_950 l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    have h1 : complexAnalyticDef τ _ ≤ κ * complexAnalyticDef τ' _ := (hE (complexAnalyticDef_30 ℝ γ *ᵥ x)).2
    rw [e, matrix_linear_eq_lem_5132 sqrtNormIntegralDef γ τ hτ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
  · refine matrix_linear_prop_lem_950 l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    rw [← matrix_linear_eq_lem_5132 sqrtNormIntegralDef γ τ hτ, hx, ← e]
    exact (hE x).1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))

end MatrixLinearNs2372.ComplexAnalyticNs108
