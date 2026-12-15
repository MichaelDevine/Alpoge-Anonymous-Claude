import Proofs.AbelianHeights.NMatrixAbsExists
import Proofs.MatrixLinear.CoreArithmeticNs822BlockSumIff
import Proofs.CoreArithmetic.CoreArithmeticNs822MatrixEq992
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart64
import Proofs.MatrixLinear.AbelianHeightsMatrixMatrix260
import Proofs.MatrixLinear.PolynomialRingsNs260MatrixMatrix88

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.N
open Arithmetic2.AbelianHeights Matrix Complex

variable {g : ℕ}

theorem IsMatrixCoeffMatrixEqZeroPred {ν : Matrix (Fin g) (Fin g) ℝ} (d : Fin g → ℝ) (h1 : ∀ i, ν i i = 1) (h2 : ∀ i j, j < i → ν i j = 0)
    {i : Fin g} (hi : (i : ℕ) = 0) : (νᵀ * diagonal d * ν) i i = d i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [h1]
  · intro k _ hk
    rw [h2 k i (Fin.lt_def.2 (by have := Fin.val_ne_of_ne hk; omega)), mul_zero]
  · simp

theorem log_sum_ne_zero_lem (B : Matrix (Fin g) (Fin g) ℤ) (hB : B.IsSymm) : ∃ γ ∈ symplecticGroup (Fin g) ℤ,
    ∀ τ : ArtinGaloisNs1088 g, matrixMatrixDef_50 γ τ = τ + B.map (Int.cast : ℤ → ℂ) := by
  refine ⟨fromBlocks 1 B 0 1, ?_, fun τ => ?_⟩
  · rw [SymplecticGroup.mem_iff, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, hB.eq]
    simp
  · simp [matrixMatrixDef_50, matrixMatrixDef_42, matrixMatrixDef_46]

theorem core_arithmetic_eq_lem_16776 (τ : ArtinGaloisNs1088 g) (hτ : τ ∈ absDef_314 g) : ∃ γ : IsMultiplicativeSpectrumPoint g, IsMatrixAbsExistsPred18 (arithmeticAction γ.1 τ) := by
  have hA := matrix_linear_eq_lem_14128 g
  obtain ⟨γ₀, m₀, hmax⟩ := abs_eq_lem_774 g τ hτ
  have s₀ := (hA γ₀ m₀ τ hτ).2.1
  obtain ⟨U, hU, ν, d, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064, h_eq_hyp_8928, h_eq_hyp_8372⟩ := MatrixLinearNs1754.CoreArithmeticNs822.abs_eq_lem_272 g _ s₀.2
  obtain ⟨γ₁, m₁, e₁⟩ := MatrixLinearNs1754.CoreArithmeticNs822.core_arithmetic_eq_lem_21198 g U hU
  have m₁' := mul_mem m₁ m₀
  have s₁ := (hA _ m₁' τ hτ).2.1
  obtain ⟨γ₂, m₂, e₂⟩ := log_sum_ne_zero_lem (Matrix.of fun i j => -round (matrixMatrixDef_50 (γ₁ * γ₀) τ i j).re)
    (Matrix.IsSymm.ext fun i j => by simp only [Matrix.of_apply, s₁.1.apply i j])
  have m₂' := mul_mem m₂ m₁'
  have s₂ := (hA _ m₂' τ hτ).2.1
  have f₂ := ((hA _ m₁' τ hτ).2.2 γ₂ m₂).trans (e₂ _)
  have i₂ : (matrixMatrixDef_50 (γ₂ * (γ₁ * γ₀)) τ).map im = MatrixLinearNs1754.CoreArithmeticNs822.congr U ((matrixMatrixDef_50 γ₀ τ).map im) := by
    have f₁ : matrixMatrixDef_50 (γ₁ * γ₀) τ = _ := ((hA _ m₀ τ hτ).2.2 γ₁ m₁).trans (e₁ _)
    ext i j
    rw [f₂, Matrix.map_apply, Matrix.add_apply, add_im, Matrix.map_apply, intCast_im, add_zero, f₁]
    simp [MatrixLinearNs1754.CoreArithmeticNs822.congr, Matrix.mul_apply, im_sum]
  have r₂ : ∀ i j, |(matrixMatrixDef_50 (γ₂ * (γ₁ * γ₀)) τ i j).re| ≤ 1 / 2 := fun i j => by
    rw [f₂, Matrix.add_apply, add_re, Matrix.map_apply, intCast_re, Matrix.of_apply, Int.cast_neg, ← sub_eq_add_neg]
    exact abs_sub_round _
  refine ⟨⟨_, m₂'⟩, s₂, r₂, ν, d, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064, h_eq_hyp_8928, fun i hi => ?_, i₂.trans h_eq_hyp_8372⟩
  obtain ⟨g, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by have := i.2; omega⟩
  obtain rfl : i = 0 := Fin.ext hi
  obtain ⟨γ₃, m₃, e₃⟩ := MatrixLinearNs1754.CoreArithmeticNs822.det_eq_lem_326 g
  have h1 := det_norm_eq_of_matrix_lem_2 m₃ s₂
  rw [show (matrixMatrixDef_260 γ₃ (matrixMatrixDef_50 (γ₂ * (γ₁ * γ₀)) τ)).det = _ from (e₃ _).1] at h1
  have h2 := hmax _ (mul_mem m₃ m₂')
  rw [(hA _ m₂' τ hτ).2.2 γ₃ m₃] at h2
  have h3 : ((matrixMatrixDef_50 (γ₂ * (γ₁ * γ₀)) τ).map im).det = ((matrixMatrixDef_50 γ₀ τ).map im).det := by
    have hd : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) := (Int.cast_det U).symm
    have hu : (U.det : ℝ) * U.det = 1 := by exact_mod_cast Int.isUnit_mul_self hU
    rw [i₂, MatrixLinearNs1754.CoreArithmeticNs822.congr, det_mul, det_mul, det_transpose, hd, mul_right_comm, hu, one_mul]
  have h4 := s₂.2.det_pos
  have h5 : d 0 = (matrixMatrixDef_50 (γ₂ * (γ₁ * γ₀)) τ 0 0).im :=
    (IsMatrixCoeffMatrixEqZeroPred d mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 rfl).symm.trans (congrFun (congrFun (i₂.trans h_eq_hyp_8372) 0) 0).symm
  have core_arithmetic_eq_lem_23628 := abs_le.1 (r₂ 0 0)
  have h7 := prop_fld_1064 0
  rw [← h3] at h2
  change ((matrixMatrixDef_150 γ₃ _).map im).det ≤ _ at h2
  rw [Complex.sq_norm, normSq_apply, ← h5] at h1
  generalize (matrixMatrixDef_50 (γ₂ * (γ₁ * γ₀)) τ 0 0).re = x at h1 core_arithmetic_eq_lem_23628
  have h_dvd_hyp_98 : 1 ≤ x * x + d 0 * d 0 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_right h2 (add_nonneg (mul_self_nonneg x) (mul_self_nonneg (d 0)))
    nlinarith
  nlinarith

theorem core_arithmetic_eq_lem_8840 {τ : ArtinGaloisNs1088 g} (h : IsMatrixAbsExistsPred18 τ) : CombinatoricsGraphNs10 (1 / zmodZmodDef g) τ := by
  obtain ⟨hs, hr, ν, d, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064, h_eq_hyp_8928, ideal_zmod_eventually_lem, h_eq_hyp_8372⟩ := h
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := Arithmetic2.PolynomialRingsNs260.MatrixLinearNs1880.abs_sum_le_of_matrix_lem_22 ⟨ν, d, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064, h_eq_hyp_8928, h_eq_hyp_8372⟩
  have e : 1 / (zmodZmodDef g : ℝ) = 1 / (Arithmetic2.PolynomialRingsNs260.IsMatrixLinearLtPred12 g : ℝ) / 2 := by
    rw [show zmodZmodDef g = 2 * Arithmetic2.PolynomialRingsNs260.IsMatrixLinearLtPred12 g from rfl]; push_cast; ring
  have hp : (0 : ℝ) ≤ 1 / (Arithmetic2.PolynomialRingsNs260.IsMatrixLinearLtPred12 g : ℝ) := by positivity
  rw [e]
  generalize 1 / (Arithmetic2.PolynomialRingsNs260.IsMatrixLinearLtPred12 g : ℝ) = c at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 hp
  simp only [Matrix.map_apply] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
  refine ⟨hs, fun i => ?_, fun i j => ?_, fun m => ?_, hr⟩
  · have h0 : (τ ⟨0, i.pos⟩ ⟨0, i.pos⟩).im = d ⟨0, i.pos⟩ :=
      (congrFun (congrFun h_eq_hyp_8372 _) _).trans (IsMatrixCoeffMatrixEqZeroPred d mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 rfl)
    have := polynomial_rings_eq_lem_4406 ⟨0, i.pos⟩ i (Nat.zero_le _)
    nlinarith [ideal_zmod_eventually_lem ⟨0, i.pos⟩ rfl]
  · nlinarith [polynomial_rings_eq_lem_3516 i j, mul_nonneg hp (abs_nonneg (τ i j).im)]
  · have h0 : 0 ≤ ∑ i, (τ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hs.2.diag_pos (i := i)).le (sq_nonneg _)
    nlinarith [mvpoly_poly_eq_lem_1986 m, mul_nonneg hp h0]

theorem core_arithmetic_eq_lem_13734 : IsAbelianHeightsExistsPred208 := fun _ => ⟨core_arithmetic_eq_lem_16776, fun _ => core_arithmetic_eq_lem_8840⟩

end MatrixLinearNs2372.N
