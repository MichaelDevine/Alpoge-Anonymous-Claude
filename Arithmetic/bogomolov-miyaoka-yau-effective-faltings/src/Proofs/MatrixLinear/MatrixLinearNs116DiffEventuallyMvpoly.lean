import Proofs.ConvexMeasure.MatrixLinearNs116ConvexMeasureMem
import Proofs.PolynomialRings.MatrixLinearNs116MatrixLinearEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace ConvexMeasureNs1866

theorem diff_eventually_of_mvpoly_poly_lem_2 (sl : IsMvpolyPolyMatrixExistsPred160) (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1))
    (hU : U.IsMvpolyPolyAbsNeZeroPred2) : ∀ᶠ L in polynomial_rings_exists_of_prime_lem n,
    (U.poly_eq_lem_2 L).IsMvpolyPolyAbsNeZeroPred2 ∧ (U.poly_eq_lem_2 L).deg_ne_lem = U.deg_ne_lem ∧ (∀ f, U.ComplexAnalyticNs154 f → (U.poly_eq_lem_2 L).ComplexAnalyticNs154 f) ∧
    (∀ f, U.MatrixLinearNs1264 f → (U.poly_eq_lem_2 L).MatrixLinearNs1264 f) ∧ (∀ B, U.MatrixLinearNs220 B → (U.poly_eq_lem_2 L).MatrixLinearNs220 B) ∧
    (∀ φ, U.ConvexMeasureAlgebraNs φ → (U.poly_eq_lem_2 L).ConvexMeasureAlgebraNs φ) ∧ (U.poly_eq_lem_2 L).Le U.α (U.poly_eq_lem_2 L).α ∧ (U.poly_eq_lem_2 L).Le (U.poly_eq_lem_2 L).α U.α := by
  induction n with
  | zero =>
    have h0 : U.Le U.α U.α := ⟨0, fun _ _ => (add_zero _).ge⟩
    simp only [polynomial_rings_exists_of_prime_lem, eventually_pure, sum_eq_lem_1250]
    exact ⟨hU, trivial, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, h0, h0⟩
  | succ n ih =>
    obtain ⟨hae, hs⟩ := sl (n + 1) X U hU
    simp only [polynomial_rings_exists_of_prime_lem, eventually_bind, eventually_map]
    filter_upwards [hae] with a ha
    obtain ⟨s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, ⟨C, core_arithmetic_eq_lem_5898⟩, ⟨C', val_mem_lem_44⟩⟩ := hs a ha
    filter_upwards [ih (U.slice a) s1] with L ⟨l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090, core_arithmetic_le_lem_6338, _, ⟨D, core_arithmetic_le_lem_4034⟩, ⟨D', core_arithmetic_le_lem_1406⟩⟩
    rw [← sum_eq_lem_2290 X U a L]
    refine ⟨l1, sqrtNormIntegralDef.trans s2, fun f h => core_arithmetic_le_lem_1308 f (witt_subspace_eq_lem_2272 f h), fun f h => core_arithmetic_le_lem_2090 f (witt_subspace_eq_lem_3180 f h), fun B h => core_arithmetic_le_lem_6338 B (witt_subspace_le_lem_560 B h),
      fun φ h => Submodule.span_mono (fun B hB => core_arithmetic_le_lem_6338 B (witt_subspace_le_lem_560 B hB)) h, ⟨C + D, fun x hx => ?_⟩,
      ⟨C' + D', fun x hx => ?_⟩⟩
    · linarith [core_arithmetic_eq_lem_5898 x hx.1, core_arithmetic_le_lem_4034 x hx]
    · linarith [val_mem_lem_44 x hx.1, core_arithmetic_le_lem_1406 x hx]

end ConvexMeasureNs1866

open ConvexMeasureNs1866 in
theorem matrix_linear_eq_lem_7034 : IsPolynomialRingsEqPred492 := fun sl n =>
  ⟨abs_eventually_lem_30 n, abs_eventually_lem_14 n, convex_measure_mem_lem_54 n, sum_eq_lem_1250, sum_eq_lem_2290, diff_eventually_of_mvpoly_poly_lem_2 sl n⟩

end Arithmetic2.MilnorWood.MatrixLinearNs116
