module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureIff
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 CoreArithmeticNs176

variable (A : MatrixLinearNs110) {Γ Θ G : Type} [Fintype Γ] [Fintype Θ] [Fintype G] [AddCommGroup G]

theorem convex_measure_prop_lem_86 {B' : towerBound → Γ} {Z : towerBound → Θ} {D : towerBound → G}
    (hU : MatrixLinearNs1134 fun ω => (B' ω, Z ω, D ω)) (ι : Γ → G) {a a₂ : A.M.F} (ha : a.integrable_integral_eq_of_tendsto_lem = 0)
    (matrix_eq_lem_2288 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B' Z) a) (ha₂ : a₂.integrable_integral_eq_of_tendsto_lem = 0)
    (h_eq_hyp_2346 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (fun ω => D ω + ι (B' ω)) Z) a₂) {e o : ℝ}
    (hd : dist (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) ≤ e)
    (hip : tensorLiouvilleDef_126 a (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ≤ o) :
    dist (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')
        (absDef_484 Z (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω => D ω + ι (B' ω))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ≤
        e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) ∧
      dist (absDef_484 Z (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'))
        (absDef_484 Z (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω => D ω + ι (B' ω)))) ≤
        e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) ∧
      dist (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') (absDef_484 Z (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ≤
        2 * (e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B'))) := by
  classical
  set SchemesCurvesNs650 : towerBound → G := fun ω => D ω + ι (B' ω) with val_fld_2436
  have val_fld_4958 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B' Z) D) := convex_measure_eq_lem_4042 hU (Equiv.prodAssoc Γ Θ G).symm
  let e2 : Γ × Θ × G ≃ Γ × G × Θ :=
    { toFun := fun q => (q.1, q.2.2 + ι q.1, q.2.1)
      invFun := fun q => (q.1, q.2.2, q.2.1 - ι q.1)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have polynomial_rings_le_lem_644 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' (mvpoly_poly_eq_lem_28 SchemesCurvesNs650 Z)) := convex_measure_eq_lem_4042 hU e2
  have hI1 : Indep (mvpoly_poly_eq_lem_28 B' Z) D := (convex_measure_iff_lem_102.1 val_fld_4958).2.2
  have hI2 : Indep B' (mvpoly_poly_eq_lem_28 SchemesCurvesNs650 Z) := (convex_measure_iff_lem_102.1 polynomial_rings_le_lem_644).2.2
  have h_step_hyp_58738 : Indep B' Z := hI2.mono (core_arithmetic_eq_lem_17244 _) (inj_eq_lem_156 _ _)
  have h_step_hyp_12406 : Indep B' SchemesCurvesNs650 := hI2.mono (core_arithmetic_eq_lem_17244 _) (convex_measure_eq_lem_7102 _ _)
  have h_step_hyp_17866 : Indep B' D := hI1.mono (convex_measure_eq_lem_7102 _ _) (core_arithmetic_eq_lem_17244 _)
  have h_log_hyp_276 : Loc B' := h_step_hyp_58738.1
  have h_le_hyp_1704 : Loc D := h_step_hyp_17866.2.1
  have h_step_hyp_20146 : Loc SchemesCurvesNs650 := h_step_hyp_12406.2.1
  have h_step_hyp_1864 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' D) :=
    convex_measure_iff_lem_102.2 ⟨convex_measure_eq_lem_6298 (convex_measure_iff_lem_102.1 val_fld_4958).1, (convex_measure_iff_lem_102.1 val_fld_4958).2.1, h_step_hyp_17866⟩
  have h_step_hyp_25890 : Loc (mvpoly_poly_eq_lem_28 B' D) := h_step_hyp_1864.1
  have hf1 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 B' D) (mvpoly_poly_eq_lem_28 SchemesCurvesNs650 B') := by
    intro ω ω' h
    simp only [val_fld_2436, mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    rw [h2] at h1
    exact ⟨h2, add_right_cancel h1⟩
  have hf2 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 SchemesCurvesNs650 B') (mvpoly_poly_eq_lem_28 B' D) := by
    intro ω ω' h
    simp only [val_fld_2436, mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [h1, h2], h1⟩
  have matrix_linear_le_lem_1332 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') := convex_measure_eq_lem_3042 h_log_hyp_276
  have polynomialRingsDef_480 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) := convex_measure_eq_lem_3042 h_le_hyp_1704
  have polynomial_rings_not_lem_24 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 SchemesCurvesNs650) := convex_measure_eq_lem_3042 h_step_hyp_20146
  have schemesCurvesDef_832 : ConvexMeasureConeNs2 B' (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') := convex_measure_eq_lem_6708 h_log_hyp_276
  have mvpolyPolyDerivDef_68 : ConvexMeasureConeNs2 D (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) := convex_measure_eq_lem_6708 h_le_hyp_1704
  have f2 : ConvexMeasureConeNs2 SchemesCurvesNs650 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 SchemesCurvesNs650) := convex_measure_eq_lem_6708 h_step_hyp_20146
  have h_step_hyp_50190 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B' Z) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') := schemesCurvesDef_832.mono (convex_measure_eq_lem_7102 _ _)
  have h_step_hyp_14634 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 SchemesCurvesNs650 Z) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 SchemesCurvesNs650) := f2.mono (convex_measure_eq_lem_7102 _ _)
  have sum_le_lem_288 : ConvexMeasureConeNs14 a := convex_measure_eq_lem_3976 ha
  have h_step_hyp_48902 : ConvexMeasureConeNs14 a₂ := convex_measure_eq_lem_3976 ha₂
  have IsCombinatoricsGraphLePred60 : ConvexMeasureConeNs14 (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') := convex_measure_eq_lem_3976 (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, ha, matrix_linear_le_lem_1332.integrable_integral_eq_of_tendsto_lem, add_zero])
  have h_step_hyp_24728 : ConvexMeasureConeNs14 (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 SchemesCurvesNs650) := convex_measure_eq_lem_3976 (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, ha₂, polynomial_rings_not_lem_24.integrable_integral_eq_of_tendsto_lem, add_zero])
  have fx : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B' Z) (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') := ConvexMeasureNs506.convex_measure_eq_lem_178 matrix_eq_lem_2288 h_step_hyp_50190
  have h_step_hyp_3430 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 SchemesCurvesNs650 Z) (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 SchemesCurvesNs650) := ConvexMeasureNs506.convex_measure_eq_lem_178 h_eq_hyp_2346 h_step_hyp_14634
  have hu1 : (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B' =
      (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D := by
    have := (convex_measure_eq_lem_7626 hI1 sum_le_lem_288 matrix_linear_le_lem_1332 IsCombinatoricsGraphLePred60 matrix_eq_lem_2288 h_step_hyp_50190 mvpolyPolyDerivDef_68 (Chain2.zmod_eventually_lem_12 D)).2.2
    simpa only [convex_measure_eq_lem_2852] using this
  obtain ⟨h_step_hyp_38824, h_step_hyp_63230⟩ := convex_measure_eq_zero_lem_1022 (W := A.toConvexMeasureNs210) h_step_hyp_17866
  have h_step_hyp_60508 : IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' D) = IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 SchemesCurvesNs650 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B' := by
    rw [convex_measure_eq_lem_5488 hf1 hf2]; exact (convex_measure_eq_zero_lem_1022 h_step_hyp_12406.symm).1
  have matrix_linear_eq_lem_4296 : a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' D) =
      (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 SchemesCurvesNs650) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B' := by
    have := (convex_measure_eq_lem_7626 hI2.symm h_step_hyp_48902 polynomial_rings_not_lem_24 h_step_hyp_24728 h_eq_hyp_2346 h_step_hyp_14634 (Chain2.zmod_eventually_lem_12 B') schemesCurvesDef_832).2.2
    rw [h_step_hyp_60508]; simpa only [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438] using this
  have h_eq_hyp_7806 : tensorLiouvilleDef_126 (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') = tensorLiouvilleDef_126 a (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') := by
    rw [convex_measure_eq_lem_5090]; exact CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 hI1.symm polynomialRingsDef_480 mvpolyPolyDerivDef_68 matrix_eq_lem_2288 h_step_hyp_50190
  have h_step_hyp_49200 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') a₂ = 0 := by
    have := CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 hI2 matrix_linear_le_lem_1332 schemesCurvesDef_832 (Chain2.zmod_eventually_lem_12 (mvpoly_poly_eq_lem_28 SchemesCurvesNs650 Z)) h_eq_hyp_2346
    simpa only [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_578] using this
  have h_le_hyp_11644 : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') := dist_nonneg
  have hnB : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') = Real.sqrt (H B') := by
    rw [← convex_measure_eq_lem_5852 (W := A.toConvexMeasureNs210) h_log_hyp_276, Real.sqrt_sq h_le_hyp_11644]
  have hnp : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' D)) ^ 2 = H B' + H D := by
    rw [h_step_hyp_38824, convex_measure_le_lem_3988, convex_measure_eq_lem_5852 h_log_hyp_276, convex_measure_eq_lem_5852 h_le_hyp_1704, h_step_hyp_63230]; ring
  have h_step_hyp_39236 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' D)) = H D := by
    rw [convex_measure_eq_lem_500]; exact convex_measure_eq_lem_470 h_step_hyp_25890 (inj_eq_lem_156 _ _)
  have h_step_hyp_33728 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' D)) = H B' := by
    rw [convex_measure_eq_lem_500]; exact convex_measure_eq_lem_470 h_step_hyp_25890 (convex_measure_eq_lem_7102 _ _)
  have hd' : dist (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) ≤ e := by rw [dist_comm]; exact hd
  have hlip : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) ≤
      tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) + Real.sqrt (H B') * e := by
    have h3 := (abs_le.1 (abs_le_lem_896 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D)
      (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D))).2
    have h4 := mul_le_mul_of_nonneg_left hd' h_le_hyp_11644
    rw [hnB] at h3 h4
    linarith
  have hk : dist ((a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')
      (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' D)) ^ 2 ≤ 2 * o + 2 * e * Real.sqrt (H B') := by
    have e1 := abs_le_lem_16 ((a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')
      (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' D))
    have e2 := convex_measure_le_lem_3988 (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')
    have matrix_linear_eq_lem_9940 := convex_measure_le_lem_3988 a₂ (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D)
    have matrix_linear_eq_lem_662 := convex_measure_le_lem_3988 a₂ (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' D))
    have core_arithmetic_eq_lem_18972 := convex_measure_eq_lem_5852 (W := A.toConvexMeasureNs210) h_le_hyp_1704
    have h_eq_hyp_5750 := convex_measure_eq_lem_5852 (W := A.toConvexMeasureNs210) h_log_hyp_276
    have core_arithmetic_le_lem_4728 := convex_measure_le_lem_3684 (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' D)) (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')
    have core_arithmetic_le_lem_2850 := convex_measure_le_lem_3684 (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' D)) a₂ (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D)
    have core_arithmetic_le_lem_3670 := convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) a₂ (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' D))
    have core_arithmetic_le_lem_3792 := convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') a₂ (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' D))
    have core_arithmetic_le_lem_5312 := PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318.convex_measure_eq_lem_2582 a₂ (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' D))
    have c1 := convex_measure_eq_lem_500 ((a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' D))
    have c2 := convex_measure_eq_lem_500 (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' D)) a₂
    have matrix_linear_eq_lem_12938 := convex_measure_eq_lem_500 (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' D)) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D)
    have combinatoricsGraphDef_634 := convex_measure_eq_lem_500 (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' D)) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')
    have combinatoricsGraphDef_290 := convex_measure_eq_lem_500 (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')
    have polynomial_rings_prop_lem_1164 := convex_measure_eq_lem_500 (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')
    have matrix_linear_prop_lem_1382 := convex_measure_eq_lem_500 a₂ (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D)
    nlinarith
  have has_deriv_eq_lem_62 : dist ((a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')
      (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' D)) ≤ Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt hk)
  have core_arithmetic_eq_lem_3242 : dist ((a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')
      ((a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ≤ e := by
    have := convex_measure_eq_lem_7224 (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D)
      (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')
    rw [dist_self, add_zero] at this
    exact this.trans hd
  have huv : dist ((a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D)
      (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' D)) ≤ e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    rw [← hu1]; exact (dist_triangle _ _ _).trans (add_le_add core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62)
  have hP1 : absDef_484 (mvpoly_poly_eq_lem_28 B' Z) ((a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) =
      a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B' := by
    rw [convex_measure_eq_lem_5090, convex_measure_eq_lem_982 hI1.symm (core_arithmetic_eq_lem_17244 _) polynomialRingsDef_480 mvpolyPolyDerivDef_68 fx, ConvexMeasureNs506.convex_measure_le_lem_3762 fx]
  have hP2 : absDef_484 (mvpoly_poly_eq_lem_28 B' Z) (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' D)) =
      IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B' ⊞₂ absDef_484 Z (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 SchemesCurvesNs650) := by
    rw [matrix_linear_eq_lem_4296, convex_measure_eq_lem_5090, convex_measure_eq_lem_5218 hI2 (inj_eq_lem_156 _ _) matrix_linear_le_lem_1332 schemesCurvesDef_832 h_step_hyp_3430]
  have g1 : dist (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')
      (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B' ⊞₂ absDef_484 Z (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 SchemesCurvesNs650)) ≤
      e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    have := ConvexMeasureNs506.convex_measure_le_lem_992 (mvpoly_poly_eq_lem_28 B' Z) ((a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D)
      (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' D))
    rw [hP1, hP2] at this
    exact this.trans huv
  have h_step_hyp_9294 : absDef_484 Z (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B' ⊞₂ absDef_484 Z (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 SchemesCurvesNs650)) =
      absDef_484 Z (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 SchemesCurvesNs650) := by
    rw [convex_measure_eq_lem_982 h_step_hyp_58738 (core_arithmetic_eq_lem_17244 Z) matrix_linear_le_lem_1332 schemesCurvesDef_832 (ConvexMeasureNs506.convex_measure_le_lem_1530 Z _),
      ConvexMeasureNs506.convex_measure_le_lem_3762 (ConvexMeasureNs506.convex_measure_le_lem_1530 Z _)]
  have g2 : dist (absDef_484 Z (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')) (absDef_484 Z (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 SchemesCurvesNs650)) ≤
      e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    have := ConvexMeasureNs506.convex_measure_le_lem_992 Z (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')
      (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B' ⊞₂ absDef_484 Z (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 SchemesCurvesNs650))
    rw [h_step_hyp_9294] at this
    exact this.trans g1
  rw [convex_measure_eq_lem_5090 (absDef_484 Z (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 SchemesCurvesNs650)) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')]
  refine ⟨g1, g2, ?_⟩
  have h5 : dist (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B' ⊞₂ absDef_484 Z (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 SchemesCurvesNs650))
      (absDef_484 Z (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ≤
      e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    rw [convex_measure_eq_lem_5090 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')]
    have := convex_measure_eq_lem_7224 (absDef_484 Z (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 SchemesCurvesNs650)) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')
      (absDef_484 Z (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')
    rw [dist_self, add_zero] at this
    exact this.trans (by rw [dist_comm]; exact g2)
  have core_arithmetic_eq_lem_23628 := dist_triangle (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')
    (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B' ⊞₂ absDef_484 Z (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 SchemesCurvesNs650))
    (absDef_484 Z (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs50
