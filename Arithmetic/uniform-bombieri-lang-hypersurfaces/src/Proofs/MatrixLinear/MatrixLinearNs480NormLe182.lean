import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.PolynomialRings.PolynomialRingsNs1856CombinatoricsGraphEq
import Proofs.PolynomialRings.PolynomialRingsNs1820NormLe182
import Proofs.MatrixLinear.MatrixLinearNs552MvpolyPolyEq

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.MatrixLinearNs480

open PolynomialRingsNs1856

variable {N n R : ℕ}

private theorem norm_le_lem_182 (a : ℂ) (y : Space2 N) : matrixNormSumDef (a • y) = ‖a‖ ^ 2 * matrixNormSumDef y := by
  simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem tensor_liouville_lt_lem_26 {y : Space2 N} (hy : y ≠ 0) : 0 < matrixNormSumDef y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩

private theorem matrix_linear_lt_lem_438 {y : Space2 N} (hy : y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ matrixNormSumDef (((r⁻¹ : ℝ) : ℂ) • y) = 1 := by
  have hp := tensor_liouville_lt_lem_26 hy
  refine ⟨Real.sqrt (matrixNormSumDef y), Real.sqrt_pos.mpr hp, ?_⟩
  rw [norm_le_lem_182, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hp), inv_pow,
    Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

theorem mvpoly_poly_mem_lem_28 {C : MatrixLinearClassesNs N n} {δ : ℝ} {φ : Space2 N → ℝ} {e : ℕ}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ}
    (h_step_hyp_47220 : IsMvpolyPolyCompactIffPred) (hc : C.IsMvpolyPolyPropPred76 δ φ e σ c) :
    ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ i, C.ConvexMeasureConeNs6 y fun l => MvPolynomial.eval y (σ i l) := by
  intro y hy i
  obtain ⟨r, hr, h_eq_hyp_2426⟩ := matrix_linear_lt_lem_438 hy.1
  have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hr).ne'
  have hu : ((r⁻¹ : ℝ) : ℂ) • y ∈ C.matrix_linear_nonempty_lem_12 := (((h_step_hyp_47220 N n C.toCone).2.2 y hy).1 _ hr0).1
  have htu := (hc.2 _ hu h_eq_hyp_2426).1 i
  have h_eq_hyp_2206 : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h_step_hyp_46168 := (((h_step_hyp_47220 N n C.toCone).2.2 _ hu).1 _ h_eq_hyp_2206).2 _ htu
  have h_step_hyp_306 : ((r : ℝ) : ℂ) • ((r⁻¹ : ℝ) : ℂ) • y = y := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
  rw [h_step_hyp_306] at h_step_hyp_46168
  intro j
  have h := h_step_hyp_46168 j
  simp only [MatrixLinearNs552.mvpoly_poly_eq_lem_864 (hc.1 i _)] at h
  have deriv_coeff_nat_deg_le_lem_6 : (((r⁻¹ : ℝ) : ℂ)) ^ e ≠ 0 := pow_ne_zero _ hr0
  have h' : ((r⁻¹ : ℝ) : ℂ) ^ e * (deriv_sum_eq_lem_42 (C.eqn j) y ⬝ᵥ fun l => MvPolynomial.eval y (σ i l)) = 0 := by
    rw [← h]
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact (mul_eq_zero.mp h').resolve_left deriv_coeff_nat_deg_le_lem_6

theorem matrix_prop_of_mvpoly_poly_lem_4 (h_step_hyp_47220 : IsMvpolyPolyCompactIffPred) {C : MatrixLinearClassesNs N n} {δ : ℝ} {φ : Space2 N → ℝ} {e : ℕ}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ}
    (hc : C.IsMvpolyPolyPropPred76 δ φ e σ c) {T : ℝ} {X : ℂ → Space2 N} {B : ℂ → Fin n → Space2 N}
    {L : ℂ → Fin (n + 1) → Space2 N} (hX : C.IsMatrixLinearEqPred736 T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (Matrix.of (mvpolyPolyDef_576 σ c L X z)).PosDef := by
  have hy : X z ∈ C.matrix_linear_nonempty_lem_12 := (hX.1 z hz).1.1
  obtain ⟨r, hr, h_eq_hyp_2426⟩ := matrix_linear_lt_lem_438 hy.1
  have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hr).ne'
  have hu : ((r⁻¹ : ℝ) : ℂ) • X z ∈ C.matrix_linear_nonempty_lem_12 := (((h_step_hyp_47220 N n C.toCone).2.2 _ hy).1 _ hr0).1
  have hpos := (hc.2 _ hu h_eq_hyp_2426).2.2.1
  have h_step_hyp_61688 : mvpolyPolyMatrixDef_26 c (X z) = Matrix.of fun i j =>
      MvPolynomial.eval (fun p => (((r⁻¹ : ℝ) : ℂ) • X z) p.1 * star ((((r⁻¹ : ℝ) : ℂ) • X z) p.2)) (c i j) := by
    rw [← PolynomialRingsNs1820.polynomial_rings_eq_of_mvpoly_poly_lem_832 c hr0 (X z), PolynomialRingsNs1820.mvpoly_poly_matrix_eq_lem_20 c h_eq_hyp_2426]
  have hinj : Function.Injective (combinatorics_graph_eq_of_finrank_lem σ L X z).mulVec := by
    intro w w' h
    by_contra coeff_ne_zero_of_val_lem
    exact MatrixLinearNs552.matrix_linear_ne_zero_of_mvpoly_poly_lem_28 h_step_hyp_47220 hc hX hz (sub_ne_zero.mpr coeff_ne_zero_of_val_lem)
      (by rw [Matrix.mulVec_sub, h, sub_self])
  have hP := Matrix.PosDef.conjTranspose_mul_mul_same (h_step_hyp_61688 ▸ hpos) hinj
  convert hP using 1
  ext a b
  rfl

end Arithmetic2.Hyperbolic.MatrixLinearNs480
