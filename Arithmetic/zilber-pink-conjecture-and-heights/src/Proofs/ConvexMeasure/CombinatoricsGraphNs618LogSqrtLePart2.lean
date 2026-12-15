module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic2752
import Proofs.CombinatoricsGraph.ConvexMeasureNs72ShiftZmodLe72Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart24
import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

open CombinatoricsGraphNs104 Heights.ConvexMeasureNs320 in
theorem log_sqrt_le_lem_22 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (coreArithmeticDef_112 Y N'))) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N')) ∧
      (∀ v : ℤ, norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (coreArithmeticDef_2752 Y N' v)) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N'))) ∧
      norm_integral_eq_of_measurable_lem (convexMeasureDef_424 W (coreArithmeticDef_112 Y N')) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N')) := by
  haveI : NeZero Y := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  set V : towerBound → ZMod Y × ZMod N' × ZMod N' := fun o => (artinGaloisDef_50 Y 0 o, artinGaloisDef_50 N' 1 o, artinGaloisDef_50 N' 2 o) with hV
  have h_subset_hyp_150 : Loc V := by
    have h0 := (ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 (q := Y) (by omega) 0).1
    have h1 := (ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 (q := N') (by omega) 1).1
    have h2 := (ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 (q := N') (by omega) 2).1
    exact h0.mvpoly_poly_eq_lem_28 (h1.mvpoly_poly_eq_lem_28 h2)
  have h_le_hyp_11368 : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
  have hN1 : (1 : ℝ) ≤ N' := by exact_mod_cast (by omega : 1 ≤ N')
  have val_fld_5230 : H V ≤ 2 * Real.log ((Y : ℝ) * N') := by
    have h := log_card_le_lem_28 h_subset_hyp_150
    have hc : (Fintype.card (ZMod Y × ZMod N' × ZMod N') : ℝ) = (Y : ℝ) * N' * N' := by
      simp [ZMod.card, mul_assoc]
    rw [hc] at h
    have e1 : Real.log ((Y : ℝ) * N' * N') = Real.log Y + Real.log N' + Real.log N' := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    have e2 : Real.log ((Y : ℝ) * N') = Real.log Y + Real.log N' :=
      Real.log_mul (by positivity) (by positivity)
    rw [e1] at h
    rw [e2]
    nlinarith [Real.log_nonneg h_le_hyp_11368, Real.log_nonneg hN1]
  have h_step_hyp_51326 : IsConvexMeasureEqPred184 (IsPrimeLePred116 (coreArithmeticDef_112 Y N')) V := by
    intro o o' h
    simp only [hV, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    funext ⟨m, hm⟩
    simp only [coreArithmeticDef_112, Finset.mem_insert, Finset.mem_singleton] at hm
    show o m = o' m
    rcases hm with rfl | rfl | rfl
    · rw [ConvexMeasureNs72.combinatorics_graph_le_lem_650 (by omega), ConvexMeasureNs72.combinatorics_graph_le_lem_650 (by omega)] at h0
      exact (ConvexMeasureNs72.coreArithmeticDef_646 _ _).injective h0
    · rw [ConvexMeasureNs72.combinatorics_graph_le_lem_650 (by omega), ConvexMeasureNs72.combinatorics_graph_le_lem_650 (by omega)] at h1
      exact (ConvexMeasureNs72.coreArithmeticDef_646 _ _).injective h1
    · rw [ConvexMeasureNs72.combinatorics_graph_le_lem_650 (by omega), ConvexMeasureNs72.combinatorics_graph_le_lem_650 (by omega)] at h2
      exact (ConvexMeasureNs72.coreArithmeticDef_646 _ _).injective h2
  have hL : ∀ v : ℤ, IsConvexMeasureEqPred184 (coreArithmeticDef_2752 Y N' v) V := by
    intro v o o' h
    simp only [hV, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    simp only [coreArithmeticDef_2752, coreArithmeticDef_852, coreArithmeticDef_2252, core_arithmetic_iff_lem_206, h0, h1, h2]
  have hT : H (IsPrimeLePred116 (coreArithmeticDef_112 Y N')) ≤ 2 * Real.log ((Y : ℝ) * N') := (log_card_sum_le_lem_82 h_subset_hyp_150 h_step_hyp_51326).trans val_fld_5230
  refine ⟨?_, fun v => ?_, ?_⟩
  · have e := convex_measure_eq_lem_5852 (W := W) (convex_measure_eq_lem_7544 (coreArithmeticDef_112 Y N'))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact hT))
  · have e := convex_measure_eq_lem_5852 (W := W) (h_subset_hyp_150.convex_measure_eq_lem_7476 (hL v))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact (log_card_sum_le_lem_82 h_subset_hyp_150 (hL v)).trans val_fld_5230))
  · have e := (convex_measure_eq_lem_1878 (W := W) (coreArithmeticDef_112 Y N')).2
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact hT))

end AnalyticZeroFree
