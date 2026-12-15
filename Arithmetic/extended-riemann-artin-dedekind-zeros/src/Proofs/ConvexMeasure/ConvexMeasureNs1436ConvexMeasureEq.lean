module
public import Proofs.ConvexMeasure.ConvexMeasureNs560Iff8
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.MatrixLinear.MatrixLinearNs2396SuppEq50Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1650CombinatoricsGraphLtPart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370FlatConvexMeasureFlatPart2
public import Proofs.ConvexMeasure.ConeMeasurableEq68
public import Proofs.ConvexMeasure.ConvexMeasureNs2132ArtinGaloisLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560.ConvexMeasureNs1436
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem convex_measure_eq_lem_7552 (t : ℝ≥0) :
    primeIntegralPrimeDef p (t • artinGaloisDef_1432 U) (artinGaloisDef_1432 U) = (t : ℝ) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  unfold primeIntegralPrimeDef
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem convex_measure_eq_of_zmod_lem_632 (hUI : U ⊆ matrix_linear_eq_lem_80 p) (E : towerBound → ZMod (p ^ 1)) :
    AnalyticZeroFree.primeZmodDef_20 S 1 (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U)) E = S.G (artinGaloisDef_1432 U) 1 1 E := by
  have hd := AnalyticZeroFree.Cone.convex_measure_eq_lem_7092 (p := p) (artinGaloisDef_1432 U) 0 0
  have hc : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (artinGaloisDef_1432 U) = artinGaloisDef_1432 U := by
    simpa using AnalyticZeroFree.Cone.ConvexMeasureNs2132.convex_measure_mem_lem_494 hUI (1 : ℝ≥0)
  simp only [if_pos rfl, hc] at hd
  rw [AnalyticZeroFree.Cone.abs_eq_lem_598, Finset.range_one, MatrixLinearNs2036.convex_measure_mem_lem_64, hd]
  simp

theorem convex_measure_eq_lem_3158 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (v : Node2) :
    S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)) = IsAbsZmodPropPred8 S 1 (fun _ => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U)) (val_iff_lem_8 ι r) v := by
  classical
  have hst : AnalyticZeroFree.ConvexMeasureNs1910 1 (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U)) :=
    AnalyticZeroFree.Cone.ConvexMeasureNs2132.convex_measure_prop_of_measurable_lem_18 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  rw [convex_measure_eq_lem_7518 S (fun _ => hst) (fun _ => rfl) (convex_measure_eq_lem_6850 (ι := ι)) v, MatrixLinearNs2396.matrix_linear_eq_lem_3950 S h_step_hyp_7150.pf (r + 1)]
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (n := 1) (E := fun α ω => val_iff_lem_8 ι r ω α) (convex_measure_eq_lem_6850 (ι := ι))
  have hu : ∀ i < r + 1, (fun l : ℕ => S.G (artinGaloisDef_1432 U) (0 + 1) (0 + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p 0))) i ∈ ℒ := by
    intro i hi
    have h := hmem ⟨i, hi⟩ _ (AnalyticZeroFree.Cone.zmod_eq_lem_782 S hst (E := fun ω => val_iff_lem_8 ι r ω ⟨i, hi⟩))
    rw [convex_measure_eq_of_zmod_lem_632 S hUI] at h
    exact h
  refine (CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_3778 h_step_hyp_57356 hu).trans ?_
  unfold AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem
  refine CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun α _ => ?_
  rw [convex_measure_eq_of_zmod_lem_632 S hUI]
  rfl

theorem sum_eq_lem_2442 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (v : Node2) :
    tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (val_iff_lem_8 ι r) v) (S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1))) =
      (∑ i : Fin (r + 1), ((r : ℝ) - i)) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  have hst : AnalyticZeroFree.ConvexMeasureNs1910 1 (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U)) :=
    AnalyticZeroFree.Cone.ConvexMeasureNs2132.convex_measure_prop_of_measurable_lem_18 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have hb := convex_measure_prop_lem_216 (p := p) (r := r) hW hUo hUI
  have hc : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (artinGaloisDef_1432 U) = artinGaloisDef_1432 U := by
    simpa using AnalyticZeroFree.Cone.ConvexMeasureNs2132.convex_measure_mem_lem_494 hUI (1 : ℝ≥0)
  rw [convex_measure_eq_lem_3158 S hW hUo hUI h_step_hyp_7150 v, convex_measure_eq_lem_1360 S hb (fun _ => hst) (convex_measure_eq_lem_6850 (ι := ι)) v, primeSumPrimeDef,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e0 : convexMeasureDef_56 r 1 (artinGaloisDef_1432 U) i 0 = ((r - (i : ℕ) : ℕ) : ℝ≥0) • artinGaloisDef_1432 U := by
    funext μ
    simp [convexMeasureDef_56, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, nsmul_eq_mul]
  have e1 : AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U) 0 = artinGaloisDef_1432 U := by
    simp [AnalyticZeroFree.Cone.IsPrimeZmodLtPred4]
  rw [AnalyticZeroFree.Cone.matrixMatrixDef_4, Finset.sum_range_one, e0, e1, AnalyticZeroFree.Cone.ConvexMeasureNs2132.convex_measure_mem_lem_494 hUI, hc,
    convex_measure_eq_lem_7552]
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  rw [NNReal.coe_natCast, Nat.cast_sub hi]

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560.ConvexMeasureNs1436
