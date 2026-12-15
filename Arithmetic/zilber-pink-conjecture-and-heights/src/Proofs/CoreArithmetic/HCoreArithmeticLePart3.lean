import Proofs.CoreArithmetic.HCoreArithmeticLePart2
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearNs180
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.H
open Matrix Complex Filter Topology
open W (norm_integral_eq_of_measurable_lem artin_galois_iff_lem_86 coreArithmeticDef_224 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs SchemesCurvesNs450)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsAbsPropPred2 IsDiffAbsExistsPred CoreArithmeticNs1730 AbelianHeightsNs314 MatrixLinearNs2538)
open N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open N.CoreArithmeticNs322 (PolynomialRingsRingNs MatrixLinearNs2564 coreArithmeticDef_1116 core_arithmetic_iff_lem_476)
open CombinatoricsGraphNs1064.Y (IsCombinatoricsGraphExistsPred combinatorics_graph_eq_lem_30 polynomial_rings_eq_lem_5700 card_exists_lem_116 core_arithmetic_eq_lem_9512 combinatorics_graph_eq_zero_lem_30 norm_eq_lem_106 core_arithmetic_eq_lem_1408 combinatorics_graph_mem_lem_288 combinatorics_graph_eq_lem_2154 combinatorics_graph_eq_lem_4870 artinGaloisDef_1432)
open CombinatoricsGraphNs1064.P (schemesCurvesDef_654 core_arithmetic_mem_lem_812 mvpoly_poly_coeff_le_lem_62)
open U
open scoped N.CoreArithmeticNs3758
open CombinatoricsGraphNs1064.P (computable_eq_lem_48 matrix_linear_le_lem_12 E core_arithmetic_mem_lem_278 matrix_linear_eq_lem_9996 matrix_linear_eq_lem_11858 matrix_linear_eq_zero_lem_1088)
variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ}
variable (hy : y ∈ D.X)
include hy
variable {a : D.MatrixLinearNs1498} {c : IsPolynomialRingsEqPred490 a.m ℝ}
omit hy
theorem core_arithmetic_le_lem_2142 : MatrixLinearNs432 := fun n => ⟨2048 * (n + 1) ^ 4, by positivity, fun D l a j s y hy s0 h => by
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have n1 : (D.n : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ l
  push_cast at h
  rw [matrix_linear_eq_zero_lem_976] at h
  generalize (n : ℝ) + 1 = ν at h n1
  have h_lt_hyp_206 : 0 < ν := by linarith
  have R : 2 * s ≤ 8 * ν * s := by nlinarith
  have T := core_arithmetic_exists_lem_68 hy (a := a) (c := Pi.single j 1) (convex_halfSpace_im_gt (-(8 * ν * s))).isPreconnected
    (show -(8 * ν * s) < 0 by linarith) fun ζ (m : -(8 * ν * s) < ζ.im) => (le_total 0 ζ.im).elim
      (fun k => (injDef_122 hy (core_arithmetic_le_lem_5316 j) _ (by simpa using k)).elim fun _ t => combinatorics_graph_ne_zero_lem_42 hy t) fun k => by
        rw [← norm_ne_zero_iff, det_norm_exists_lem hy, G, matrix_linear_eq_zero_lem_604, combinatorics_graph_eq_lem_728, show (I * (2 * ζ.im : ℝ)) • mvpoly_poly_eq_lem_10 (card_iff_lem_18 (a.N j)) =
          (2 * I) • mvpoly_poly_eq_lem_10 (ζ.im • card_iff_lem_18 (a.N j)) from funext fun i => by simp only [mvpoly_poly_eq_lem_10, Pi.smul_apply, smul_eq_mul]; push_cast; ring]
        refine mul_ne_zero (combinatorics_graph_le_lem_2564 hy).ne' (norm_ne_zero_iff.2 (det_ne_zero_lem_32 hy n1 ?_))
        have := mul_le_mul_of_nonneg_right (show ζ.im ^ 2 ≤ (8 * ν * s) ^ 2 by nlinarith)
          (mul_nonneg (sq_nonneg ν) ((matrix_linear_le_lem_368 hy).complex_analytic_le_lem_20 (card_iff_lem_18 (a.N j))))
        rw [N.A.matrix_linear_le_lem_2160]
        linarith
  have T' : ∀ z : ℂ, -2 * s < z.im → _ := fun z m => combinatorics_graph_eq_lem_30 (T z (show -(8 * ν * s) < z.im by linarith))
  refine ⟨fun z => IsCombinatoricsGraphExistsPred y (G a (Pi.single j 1) z), fun t => ‖CoreArithmeticNs2170 a (Pi.single j 1) y (I * (2 * t : ℝ))‖ / matrixMatrixDef_4 D y,
    (convex_measure_eq_lem_1766 hy j).atTop_div_const (combinatorics_graph_le_lem_2564 hy), ?_, fun f hf z m => (combinatorics_graph_eq_lem_1546 hy (T' z m) hf).differentiableAt.differentiableWithinAt,
    fun z m => ⟨(matrix_linear_mem_lem_1858 a j z).subst (motive := fun g => IsTensorLiouvilleMemPred2 D g y _) (T' z m), by
      rw [← matrix_linear_mem_lem_1858, matrix_linear_eq_lem_12938 hy (T' z m), div_mul_cancel₀ _ (combinatorics_graph_le_lem_2564 hy).ne']⟩⟩
  obtain ⟨δ, δ0, e⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ν = 1 / 4 := ⟨1 / (4 * ν), by positivity, by field_simp⟩
  have h_step_hyp_59176 : δ ≤ 1 := by nlinarith
  have k := norm_le_lem_1012 hy T (u := 0) (v := I * (2 * -s : ℝ)) (t := 1 + -δ) (by linarith) (by linarith) fun r m => by
    have m : r.im ≤ -(8 * ν * s) := not_lt.1 m
    have linear_recurrence_eq_lem_486 := norm_sub_norm_le r (I * (2 * -s : ℝ))
    have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_left (((le_neg.1 m).trans (neg_le_abs _)).trans (abs_im_le_norm r)) δ0.le
    rw [norm_mul, norm_I, norm_real, Real.norm_of_nonpos (by linarith), norm_sub_rev] at linear_recurrence_eq_lem_486
    rw [zero_sub, norm_neg]
    linarith [congrArg (· * s) e]
  rw [norm_mem_lem_24] at k
  refine (le_div_iff₀ (combinatorics_graph_le_lem_2564 hy)).2 (le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ (one_add_mul_le_pow (by linarith) _))
    (combinatorics_graph_le_lem_2564 hy).le) k)
  push_cast
  nlinarith⟩
end PureShimura.CoreArithmeticNs3740.H
