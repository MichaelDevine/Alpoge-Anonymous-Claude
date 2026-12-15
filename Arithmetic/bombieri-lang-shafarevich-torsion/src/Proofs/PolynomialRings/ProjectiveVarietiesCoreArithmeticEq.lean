import Proofs.ComplexAnalytic.ProjectiveVarietiesMvpolyPolyIdeal
import Proofs.MatrixLinear.MatrixLinearNs988MatrixLinearNs90

set_option autoImplicit false
open Topology Filter
open scoped Matrix
open MvPolynomial Metric Arithmetic2 Arithmetic2.V.SchemeSetting Arithmetic2.Hyperbolic

namespace ProjectiveVarieties

theorem core_arithmetic_eq_lem_4056 : IsMatrixExistsPred148 → AnalyticMatrixDetStruct := by
  intro _ k A _ _ _ _ p δ W U Φ g V _ hW o core_arithmetic_mem_of_det_lem complex_analytic_eq_lem_432 h
  obtain ⟨coreArithmeticDef_1054, hP⟩ := hW.2 U Φ V o core_arithmetic_mem_of_det_lem fun y m => ⟨(h y m).2.1, (h y m).2.2⟩
  have matrix_linear_le_lem_368 : ∀ y ∈ U, ContinuousAt (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) y := fun y m =>
    ((coreArithmeticDef_1054.continuousAt (o.mem_nhds m)).mul ((complex_analytic_eq_lem_432 y m).continuousAt.norm.pow 2)).log
      (mul_ne_zero (hW.1 _).ne' (pow_ne_zero _ (norm_ne_zero_iff.2 (h y m).1)))
  refine ⟨⟨ContinuousOn.upperSemicontinuousOn fun y m => (matrix_linear_le_lem_368 y m).continuousWithinAt,
    fun y m => ⟨_, (matrix_linear_le_lem_368 y m).eventually (eventually_ge_nhds (sub_one_lt _))⟩⟩, fun y m => ?_⟩
  obtain ⟨c, c0, c2⟩ := hP y m
  obtain ⟨c', c1, matrix_linear_eq_lem_12938⟩ := SmoothHypersurfaces.MatrixLinearNs988.matrix_det_le_of_cont_lem (V := fun _ : Space2 p => (1 : Matrix (Fin p) (Fin p) ℂ)) (y := y)
    continuousAt_const (by simp) c0
  obtain ⟨r, abelianHeightsDef_526, hr⟩ := Metric.eventually_nhds_iff_ball.1 (c2.and (matrix_linear_eq_lem_12938.and (o.mem_nhds m)))
  refine ⟨r, abelianHeightsDef_526, c', c1, fun z hz ψ hψ IsMatrixLinearLePred76 M hM => ?_⟩
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := hr z hz
  refine (s2 M hM).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨f, C, a1, a2, a3⟩ := s1 (M j)
  have e : M j ᵥ* (1 : Matrix (Fin p) (Fin p) ℂ) = M j := Matrix.vecMul_one _
  beta_reduce
  rw [e]
  exact SmoothHypersurfaces.MatrixLinearNs988.abs_eq_lem_14 (Ψ := fun y => W (Φ y)) hψ (M j) (fun _ => hW.1 _) (complex_analytic_eq_lem_432 z witt_subspace_eq_lem_2272) (h z witt_subspace_eq_lem_2272).1 a1 a2 a3 IsMatrixLinearLePred76

end ProjectiveVarieties
