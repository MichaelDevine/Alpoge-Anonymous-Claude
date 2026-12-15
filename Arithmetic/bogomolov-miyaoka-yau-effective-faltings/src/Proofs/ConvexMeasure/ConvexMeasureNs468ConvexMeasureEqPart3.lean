module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart20
import Proofs.ConvexMeasure.ConvexMeasureNs1874ActionConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs468
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {a₂ : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
open ConvexMeasureNs34 ConvexMeasureNs1874

theorem convex_measure_eq_zero_of_zmod_lem_20 {n : ℕ} (hn : n ≠ 1) (s : OnePoint (ZMod p)) :
    IsZmodEventuallyPred p 2 ((polynomial_rings_eq_lem_944 p matrixLinearDef_636 (primeDef_232 p 0 n)).1 (absZmodDef_34 s)) = 0 := by
  have h₀ : (polynomial_rings_eq_lem_944 p matrixLinearDef_636 (primeDef_232 p 0 n)).1 (e p 0) = e p 0 := matrix_linear_eq_lem_11764 matrixLinearDef_636 _ convex_measure_eq_lem_6188
  have h₁ : (polynomial_rings_eq_lem_944 p matrixLinearDef_636 (primeDef_232 p 0 n)).1 (e p 1) = e p (n + 1) := by
    have := matrix_linear_eq_lem_5276 matrixLinearDef_636 (primeDef_232 p 0 n) (e p 0)
    simpa using this
  have h₂ : IsZmodEventuallyPred p 2 (e p (n + 1)) = 0 := by
    rw [matrix_linear_eq_lem_896, ite_eq_right (by omega)]
  induction s using OnePoint.rec with
  | infty => exact (congrArg _ h₁).trans h₂
  | coe s => simp [absZmodDef_34, h₀, h₁, h₂]

theorem convex_measure_exists_lem_482 {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) (h : IsZmodEventuallyPred p 2 v = 0) :
    ∃ j, IsZmodEventuallyPred p 2 (e p j) = 0 ∧ zmodDef_334 v (e p j) ≠ 0 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 core_arithmetic_eq_lem_15176
  refine ⟨j, ?_, ?_⟩
  · rw [matrix_linear_eq_lem_896, ite_eq_right]
    rintro rfl
    exact hj h
  · rwa [matrix_linear_eq_lem_3474, zmod_eq_lem_1004]

theorem convex_measure_eq_zero_lem_60 (X : ConvexMeasureNs34 a) {A : M.Sub Unit}
    (hA : ∀ v ψ, IsZmodEventuallyPred p 2 v = 0 → MatrixLinearNs2146 p ψ → ψ v ≠ 0 → FilteredRingGrading.ConvexMeasureShiftNs2 (X.F v) (X.H ψ) A) {v : ArtinGaloisStruct14 p}
    (core_arithmetic_eq_lem_15176 : v ≠ 0) (h : IsZmodEventuallyPred p 2 v = 0) : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator A) (X.F v) = 0 ∧ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator A) (X.H (zmodDef_334 v)) = 0 := by
  obtain ⟨ψ, hψ, h₁⟩ := sum_exists_lem_64 core_arithmetic_eq_lem_15176
  obtain ⟨j, hj, h₂⟩ := convex_measure_exists_lem_482 core_arithmetic_eq_lem_15176 h
  exact ⟨(X.matrix_linear_eq_zero_lem_1532 (.inr (convex_measure_eq_lem_5268 2)) hA h hψ (h₁ ▸ one_ne_zero)).1,
    (X.matrix_linear_eq_zero_lem_1532 (.inr (convex_measure_eq_lem_5268 2)) hA hj (matrix_linear_ne_zero_lem_766 core_arithmetic_eq_lem_15176) h₂).2⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : ConvexMeasureNs34 a₂} (Φ : TensorLiouvilleUltraNs X 0)
variable {i : ConvexMeasureNs142 a a₂} (hΦ : Φ.CoreArithmeticNs3170 i) {z : M.F} (h₀ : tensorLiouvilleDef_126 (i.convexMeasureDef_370 z) (X.h 0) = 0)
  (hz : ∀ v ≠ 0, IsZmodEventuallyPred p 2 v = 0 → tensorLiouvilleDef_126 (i.convexMeasureDef_370 z) (X.F v) = 0)
include hΦ h₀ hz
theorem convex_measure_le_lem_1892 {n : ℕ} (hn : n ≠ 1) : 0 ≤ tensorLiouvilleDef_126 (i.convexMeasureDef_370 z) (Φ.H (e p n)) := by
  set g := polynomial_rings_eq_lem_944 p matrixLinearDef_636 (primeDef_232 p 0 n) with hg
  have back : a₂.convexMeasureDef_370 g (i.convexMeasureDef_370 (a.convexMeasureDef_370 g⁻¹ z)) = i.convexMeasureDef_370 z := by
    rw [← i.convex_measure_eq_lem_6662, ← ConvexMeasureNs1594.convex_measure_eq_lem_3448, mul_inv_cancel, ConvexMeasureNs1594.convex_measure_eq_lem_2502]
  have move : ∀ x, tensorLiouvilleDef_126 x (i.convexMeasureDef_370 (a.convexMeasureDef_370 g⁻¹ z)) = tensorLiouvilleDef_126 (i.convexMeasureDef_370 z) (a₂.convexMeasureDef_370 g x) := fun x => by
    rw [← convex_measure_eq_lem_7042 a₂ g, back, convex_measure_eq_lem_500]
  have h := hΦ.1 (a.convexMeasureDef_370 g⁻¹ z) (((core_arithmetic_eq_lem_16966 X 0).polynomial_rings_iff_lem_330 _).2 ?_)
  · rw [move, Φ.prop_fld_2368 _ _ (matrix_linear_ne_zero_lem 0), convex_measure_eq_lem_7374, Equiv.swap_apply_left, Finset.sum_eq_zero] at h
    · simpa using h
    · intro s _
      rw [move, X.prop_fld_178 _ _ (matrix_linear_ne_zero_of_zmod_lem_20 s)]
      exact hz _ (by simpa using matrix_linear_ne_zero_of_zmod_lem_20 s) (convex_measure_eq_zero_of_zmod_lem_20 hn s)
  · rw [convex_measure_eq_lem_500, move, convex_measure_eq_lem_500 _ (X.h 0), move, convex_measure_eq_lem_5736, convex_measure_eq_lem_6948, h₀, hz _ (matrix_linear_ne_zero_lem 0) (by simp), add_zero]
theorem convex_measure_le_lem_1042 : 0 ≤ tensorLiouvilleDef_126 (i.convexMeasureDef_370 z) Φ.matrixLinearDef_486 := by
  have hb : 0 ≤ tensorLiouvilleDef_126 Φ.b (i.convexMeasureDef_370 z) := Φ.convex_measure_eq_lem_6174.convex_measure_le_lem_2692 <| by
    filter_upwards [eventually_ne_atTop 1] with n hn
    exact (convex_measure_le_lem_1892 Φ hΦ h₀ hz hn).trans_eq (convex_measure_eq_lem_500 _ _)
  refine le_trans ?_ (convex_measure_le_lem_3684 _ _ _)
  rwa [convex_measure_eq_lem_5064, h₀, mul_zero, add_zero, convex_measure_eq_lem_500]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs468
