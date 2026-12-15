import Proofs.PolynomialRings.SmoothHypersurfacesMvpolyPolyIdeal
import Proofs.MatrixLinear.MatrixLinearNs988MatrixLinearNs90

set_option autoImplicit false
open Topology Filter
open scoped Matrix

namespace SmoothHypersurfaces

theorem core_arithmetic_eq_lem_4056 : Arithmetic2.Hyperbolic.IsMatrixExistsPred148 → AnalyticMatrixDetStruct := by
  intro _ k A _ _ _ _ p δ W U Φ g V _ hW o core_arithmetic_mem_of_det_lem complex_analytic_eq_lem_432 coreArithmeticDef_800 h
  have H := fun y (m : y ∈ U) => hW.2 _ (𝓝 y) Φ (Φ y) fun a => (core_arithmetic_mem_of_det_lem a y m).continuousAt
  have matrix_linear_le_lem_368 : ∀ y ∈ U, ContinuousAt (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) y := fun y m => by
    have c1 : ContinuousAt (fun y => W (Φ y)) y := (H y m).1
    have c2 := (c1.mul ((complex_analytic_eq_lem_432 y m).continuousAt.norm.pow 2)).log
      (mul_ne_zero (hW.1 _).ne' (pow_ne_zero _ (norm_ne_zero_iff.2 (h y m).1)))
    exact c2
  refine ⟨⟨ContinuousOn.upperSemicontinuousOn fun y m => (matrix_linear_le_lem_368 y m).continuousWithinAt,
    fun y m => ⟨_, (matrix_linear_le_lem_368 y m).eventually (eventually_ge_nhds (sub_one_lt _))⟩⟩, fun y m => ?_⟩
  obtain ⟨-, c, c0, c2⟩ := H y m
  obtain ⟨c', c1, matrix_linear_eq_lem_12938⟩ := MatrixLinearNs988.matrix_det_le_of_cont_lem (coreArithmeticDef_800.continuousAt (o.mem_nhds m)) (h y m).2.1 c0
  have combinatoricsGraphDef_634 : ∀ᶠ z in 𝓝 y, z ∈ U := o.mem_nhds m
  obtain ⟨r, abelianHeightsDef_526, hr⟩ := Metric.eventually_nhds_iff_ball.1 (c2.and (matrix_linear_eq_lem_12938.and combinatoricsGraphDef_634))
  refine ⟨r, abelianHeightsDef_526, c', c1, fun z hz ψ hψ IsMatrixLinearLePred76 M hM => ?_⟩
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := hr z hz
  refine (s2 M hM).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨f, C, a1, a2, a3⟩ := s1 (fun s => Φ (z + s • M j)) (M j ᵥ* V z) (by simp) fun a =>
    MatrixLinearNs988.deriv_sum_eq_of_coeff_lem (f := fun y => Φ y a) (b := fun y i => Φ y (δ i a)) (core_arithmetic_mem_of_det_lem a z witt_subspace_eq_lem_2272) ((h z witt_subspace_eq_lem_2272).2.2 a) (M j)
  exact MatrixLinearNs988.abs_eq_lem_14 (Ψ := fun y => W (Φ y)) hψ (M j) (fun _ => hW.1 _) (complex_analytic_eq_lem_432 z witt_subspace_eq_lem_2272) (h z witt_subspace_eq_lem_2272).1 a1 a2 a3 IsMatrixLinearLePred76

end SmoothHypersurfaces
