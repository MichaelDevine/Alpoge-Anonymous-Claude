module

public import Proofs.ConvexMeasure.MatrixLinearNs370ApproxPart2
import Proofs.MatrixLinear.ConvexMeasureNs1874ActionConvexMeasureEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs468
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : ConvexMeasureNs826.{0} K}
  {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
open ConvexMeasureNs34 ConvexMeasureNs1874
theorem convex_measure_le_lem_382 {L : Type*} [CoreArithmeticExtendNs4 L] {x y : FilteredRingGrading L} (hx : x.integrable_integral_eq_of_tendsto_lem = 0)
    (h : ∀ t, 0 ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (y.step t)) x) : 0 ≤ tensorLiouvilleDef_126 y x := by
  rw [FilteredRingGrading.integrable_integral_le_lem_6]
  exact integral_nonneg fun t => by simpa [hx] using h t
theorem convex_measure_eq_lem_2646 (Q : MatrixLinearNs2836 a) (i : ConvexMeasureNs142 a b) :
    ∃ Q' : MatrixLinearNs2836 b, ∀ v, Q'.F v = i.convexMeasureDef_370 (Q.F v) :=
  ⟨⟨fun v => i.convexMeasureDef_370 (Q.F v), fun g d hd => by rw [← i.convex_measure_eq_lem_6662, Q.prop_fld_178 g d hd],
    fun c d hc => congrArg i.convexMeasureDef_370 (Q.convex_measure_eq_lem_2454 c d hc), (convex_measure_iff_lem_26 _ _ _).trans Q.mean,
    (convex_measure_eq_lem_2520 _ _ _ _).trans Q.prop_fld_870, by simp only [ConvexMeasureNs142.convexMeasureDef_370, ← convex_measure_eq_lem_1150, Q.convex_measure_eq_of_lin_indep_zmod_lem_2]⟩, fun _ => rfl⟩
theorem convex_measure_eq_lem_314 {v : ArtinGaloisStruct14 p} {ψ : PolynomialRingsNs232 p} (core_arithmetic_eq_lem_15176 : IsZmodEventuallyPred p 1 v = 0) (hψ : MatrixLinearNs2146 p ψ)
    (h : ψ v = 1) :
    ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = v ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0) = ψ ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 1) = IsZmodEventuallyPred p 1 := by
  set u := e p 1 - ψ (e p 1) • v
  have h₁ : IsZmodEventuallyPred p 1 u = 1 := by
    rw [map_sub, map_smul, core_arithmetic_eq_lem_15176, _root_.smul_zero, sub_zero]
    simp [e, IsZmodEventuallyPred]
  have h₀ : ψ u = 0 := by simp [u, h]
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 ![v, u] ![ψ, IsZmodEventuallyPred p 1]
    (Fin.forall_fin_two.2 ⟨hψ, convex_measure_eq_lem_5268 1⟩) (by simp [Fin.forall_fin_two, h, h₀, h₁, core_arithmetic_eq_lem_15176])
  exact ⟨g, (hg 0).1, (hg 0).2, (hg 1).2⟩
theorem convex_measure_prop_lem_1158 (X : ConvexMeasureNs34 a) {z : M.F}
    (hz : ∀ g, IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 1) = IsZmodEventuallyPred p 1 → a.convexMeasureDef_370 g z = z)
    (h : X.IsMatrixLinearEqPred1266 0 z) {v ψ} (core_arithmetic_eq_lem_15176 : IsZmodEventuallyPred p 1 v = 0) (hψ : MatrixLinearNs2146 p ψ) (h' : ψ v ≠ 0) :
    FilteredRingGrading.WittSubspacePointsNs4 (X.F v) (X.H ψ) z := by
  obtain ⟨g, hg₀, hg₁, hg⟩ :=
    convex_measure_eq_lem_314 core_arithmetic_eq_lem_15176 (hψ.smul (inv_ne_zero h')) (inv_mul_cancel₀ h')
  rw [← X.convex_measure_ne_zero_lem_106 _ ψ (inv_ne_zero h'), ← hg₁, ← hg₀, ← X.prop_fld_178 g _ (matrix_linear_ne_zero_lem 0),
    ← X.prop_fld_2368 g _ (convex_measure_eq_lem_5268 0), ← hz g hg]
  exact (convex_measure_prop_lem_716 (a.hom g) (a.matrixLinearDef_900 g Unit)).2 h
theorem convex_measure_eq_lem_4162 (Q : MatrixLinearNs2836 a) (g : MatrixLinearNs2728 p) (hg : IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 1) = IsZmodEventuallyPred p 1) :
    (a.comp (tau_2 p)).convexMeasureDef_370 g (Q.F (e p 1)) = Q.F (e p 1) := by
  rw [ConvexMeasureNs1594.convex_measure_eq_lem_7254, Q.prop_fld_178 _ _ (matrix_linear_ne_zero_lem 1), ← matrix_linear_eq_lem_8736, matrix_linear_eq_lem_8864 g (convex_measure_eq_lem_5268 1), hg]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs468
