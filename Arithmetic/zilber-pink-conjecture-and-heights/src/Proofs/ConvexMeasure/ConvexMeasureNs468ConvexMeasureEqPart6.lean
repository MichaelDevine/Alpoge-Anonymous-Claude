module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart34
import Proofs.MatrixLinear.ConvexMeasureNs1874ActionConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs468
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}
  {a₂ : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
open ConvexMeasureNs34 ConvexMeasureNs1874

theorem convex_measure_eq_zero_of_zmod_lem_20 {n : ℕ} (hn : n ≠ 1) (s : OnePoint (ZMod p)) :
    IsZmodEventuallyPred p 2 ((polynomial_rings_eq_lem_944 p matrixLinearDef_636 (primeDef_232 p 0 n)).1 (absZmodDef_34 s)) = 0 := by
  have h₁ : (polynomial_rings_eq_lem_944 p matrixLinearDef_636 (primeDef_232 p 0 n)).1 (e p 1) = e p (n + 1) := by
    simpa using matrix_linear_eq_lem_5276 matrixLinearDef_636 (primeDef_232 p 0 n) (e p 0)
  induction s using OnePoint.rec <;>
    simp [absZmodDef_34, h₁, matrix_linear_eq_lem_11764 matrixLinearDef_636 _ convex_measure_eq_lem_6188, show (2 : ℕ) ≠ n + 1 by omega]

theorem convex_measure_exists_lem_482 {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) (h : IsZmodEventuallyPred p 2 v = 0) :
    ∃ j, IsZmodEventuallyPred p 2 (e p j) = 0 ∧ zmodDef_334 v (e p j) ≠ 0 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 core_arithmetic_eq_lem_15176
  refine ⟨j, ?_, by rwa [matrix_linear_eq_lem_3474, zmod_eq_lem_1004]⟩
  rw [matrix_linear_eq_lem_896, ite_eq_right_iff]
  rintro rfl
  exact absurd h hj

theorem convex_measure_eq_zero_lem_60 (X : ConvexMeasureNs34 a) {A : M.Sub Unit}
    (hA : ∀ v ψ, IsZmodEventuallyPred p 2 v = 0 → MatrixLinearNs2146 p ψ → ψ v ≠ 0 → FilteredRingGrading.ConvexMeasureShiftNs2 (X.F v) (X.H ψ) A)
    {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) (h : IsZmodEventuallyPred p 2 v = 0) :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator A) (X.F v) = 0 ∧ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator A) (X.H (zmodDef_334 v)) = 0 := by
  obtain ⟨j, hj2, hj⟩ := convex_measure_exists_lem_482 core_arithmetic_eq_lem_15176 h
  have h_ne_hyp_74 : IsZmodEventuallyPred p j v ≠ 0 := by rwa [matrix_linear_eq_lem_3474, zmod_eq_lem_1004] at hj
  exact ⟨(X.matrix_linear_eq_zero_lem_1532 (.inr (convex_measure_eq_lem_5268 2)) hA h (convex_measure_eq_lem_5268 j) h_ne_hyp_74).1,
    (X.matrix_linear_eq_zero_lem_1532 (.inr (convex_measure_eq_lem_5268 2)) hA hj2 (matrix_linear_ne_zero_lem_766 core_arithmetic_eq_lem_15176) hj).2⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : ConvexMeasureNs34 a₂}
  (Φ : TensorLiouvilleUltraNs X 0)
variable {i : ConvexMeasureNs142 a a₂} (hΦ : Φ.CoreArithmeticNs3170 i) {z : M.F} (h₀ : tensorLiouvilleDef_126 (i.convexMeasureDef_370 z) (X.h 0) = 0)
  (hz : ∀ v ≠ 0, IsZmodEventuallyPred p 2 v = 0 → tensorLiouvilleDef_126 (i.convexMeasureDef_370 z) (X.F v) = 0)
include hΦ h₀ hz
theorem convex_measure_le_lem_1892 {n : ℕ} (hn : n ≠ 1) : 0 ≤ tensorLiouvilleDef_126 (i.convexMeasureDef_370 z) (Φ.H (e p n)) := by
  set g := polynomial_rings_eq_lem_944 p matrixLinearDef_636 (primeDef_232 p 0 n)
  have back : a₂.convexMeasureDef_370 g (i.convexMeasureDef_370 (a.convexMeasureDef_370 g⁻¹ z)) = i.convexMeasureDef_370 z := by
    rw [i.convex_measure_eq_lem_6662, ← ConvexMeasureNs1594.convex_measure_eq_lem_3448, mul_inv_cancel, ConvexMeasureNs1594.convex_measure_eq_lem_2502]
  have h_step_hyp_51198 : ∀ v ≠ 0, tensorLiouvilleDef_126 (i.convexMeasureDef_370 (a.convexMeasureDef_370 g⁻¹ z)) (X.F v) = tensorLiouvilleDef_126 (i.convexMeasureDef_370 z) (X.F (g.1 v)) :=
    fun v core_arithmetic_eq_lem_15176 => by rw [← back, ← X.prop_fld_178 _ _ core_arithmetic_eq_lem_15176, convex_measure_eq_lem_7042]
  have hf := h_step_hyp_51198 _ (matrix_linear_ne_zero_lem 0)
  rw [matrix_linear_eq_lem_11764 matrixLinearDef_636 _ convex_measure_eq_lem_6188, hz _ (matrix_linear_ne_zero_lem 0) (by simp)] at hf
  have hh : tensorLiouvilleDef_126 (i.convexMeasureDef_370 (a.convexMeasureDef_370 g⁻¹ z)) (X.h 0) = 0 := by rw [← convex_measure_eq_lem_7042 a₂ g, back, convex_measure_eq_lem_6948, h₀]
  have pos := hΦ.1 _ ((core_arithmetic_eq_lem_16966 X 0).matrix_linear_prop_lem_2440 (by rw [hf, hh, add_zero]))
  rw [Finset.sum_eq_zero fun s _ => by
    rw [convex_measure_eq_lem_500, h_step_hyp_51198 _ (matrix_linear_ne_zero_of_zmod_lem_20 s)]
    exact hz _ ((LinearEquiv.map_ne_zero_iff _).2 (matrix_linear_ne_zero_of_zmod_lem_20 s)) (convex_measure_eq_zero_of_zmod_lem_20 hn s)] at pos
  rw [← Equiv.swap_apply_left 0 n, ← convex_measure_eq_lem_7374, ← Φ.prop_fld_2368 _ _ (matrix_linear_ne_zero_lem 0), ← back, convex_measure_eq_lem_7042, convex_measure_eq_lem_500]
  simpa using pos
theorem convex_measure_le_lem_1042 : 0 ≤ tensorLiouvilleDef_126 (i.convexMeasureDef_370 z) Φ.matrixLinearDef_486 := by
  have hb : 0 ≤ tensorLiouvilleDef_126 Φ.b (i.convexMeasureDef_370 z) := Φ.convex_measure_eq_lem_6174.convex_measure_le_lem_2692 ((eventually_gt_atTop 1).mono fun n hn =>
    convex_measure_eq_lem_500 (i.convexMeasureDef_370 z) _ ▸ convex_measure_le_lem_1892 Φ hΦ h₀ hz hn.ne')
  have := convex_measure_le_lem_3684 (i.convexMeasureDef_370 z) Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  rw [convex_measure_eq_lem_5064, h₀, mul_zero, convex_measure_eq_lem_500 (i.convexMeasureDef_370 z)] at this
  rw [TensorLiouvilleUltraNs.matrixLinearDef_486]
  linarith

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs468
