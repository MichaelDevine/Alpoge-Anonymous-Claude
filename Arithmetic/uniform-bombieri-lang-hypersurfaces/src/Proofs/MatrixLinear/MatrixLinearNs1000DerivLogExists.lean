import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.PolynomialRings.PolynomialRingsNs1820NormLe182

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.MatrixLinearNs1000

open PolynomialRingsNs1856 PolynomialRingsNs1820

variable {N n : ℕ}

theorem deriv_log_exists_of_mvpoly_poly_lem (h_step_hyp_47220 : IsMvpolyPolyCompactIffPred) (hLog : IsCompactMatrixDerivExistsPred) {C : MatrixLinearClassesNs N n} {δ : ℝ}
    {φ : Space2 N → ℝ} {R e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.IsMvpolyPolyPropPred76 δ φ e σ c) :
    ∃ b ≥ 0, ∀ (X : ℂ → Space2 N) (η : ℂ → Space2 R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z → η z ≠ 0 →
      X z ∈ C.matrix_linear_nonempty_lem_12 → -b * matrixNormDef (X z) (deriv X z) ≤ derivDef_60 (fun t => Real.log (convexMeasureDef_116 (mvpolyPolyMatrixDef_26 c (X t)) (η t))) z 1 := by
  set K : Set (Space2 N) := {y ∈ C.matrix_linear_nonempty_lem_12 | matrixNormSumDef y = 1} with h_step_hyp_26958
  have hK : IsCompact K := (h_step_hyp_47220 N n C.toCone).1
  have h0 : (0 : Space2 N) ∉ K := fun h => h.1.1 rfl
  have h_step_hyp_56208 : ∀ y ∈ K, (Matrix.of ((fun y : Space2 N => fun i j => mvpolyPolyMatrixDef_26 c y i j) y)).PosDef := by
    intro y hy
    have h := (hc.2 y hy.1 hy.2).2.2.1
    have he : Matrix.of ((fun y : Space2 N => fun i j => mvpolyPolyMatrixDef_26 c y i j) y) =
        Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j) := by
      rw [← mvpoly_poly_matrix_eq_lem_20 c hy.2]
      rfl
    rw [he]
    exact h
  have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ (a : ℂ) (y : Space2 N), a ≠ 0 →
      (fun y : Space2 N => fun i j => mvpolyPolyMatrixDef_26 c y i j) (a • y) = (fun y : Space2 N => fun i j => mvpolyPolyMatrixDef_26 c y i j) y := by
    intro a y ha
    simp only [polynomial_rings_eq_of_mvpoly_poly_lem_832 c ha y]
  obtain ⟨b, hb, hB⟩ := hLog N R (fun y => fun i j => mvpolyPolyMatrixDef_26 c y i j) K (polynomial_rings_eq_of_mvpoly_poly_lem_250 c) nat_deg_eq_of_mvpoly_poly_lem_12 hK h0 h_step_hyp_56208
  refine ⟨b, hb, fun X η z hX hη h_ne_zero_hyp_1520 h_eq_hyp_8498 => ?_⟩
  have hpos : 0 < matrixNormSumDef (X z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h_eq_hyp_8498.1
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (f := fun j => ‖X z j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  set a : ℂ := (((Real.sqrt (matrixNormSumDef (X z)))⁻¹ : ℝ) : ℂ) with ha
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact_mod_cast (inv_pos.mpr (Real.sqrt_pos.mpr hpos)).ne'
  have hmem : a • X z ∈ K := by
    refine ⟨((h_step_hyp_47220 N n C.toCone).2.2 (X z) h_eq_hyp_8498).1 a ha0 |>.1, ?_⟩
    simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [← Finset.mul_sum, ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hpos.le]
    exact inv_mul_cancel₀ hpos.ne'
  exact hB X η z hX hη h_ne_zero_hyp_1520 ⟨a, hmem⟩

end Arithmetic2.Hyperbolic.MatrixLinearNs1000
