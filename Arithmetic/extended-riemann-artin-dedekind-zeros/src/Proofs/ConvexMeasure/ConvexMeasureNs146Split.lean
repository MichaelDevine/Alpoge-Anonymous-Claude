module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs146SumExists286
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem split {Q₂ Q artinGaloisDef_686 : ℕ} [NeZero Q₂] [NeZero Q] [NeZero artinGaloisDef_686]
    (y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂)) (y₀ : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686))
    (y₁ : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q)) (A : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂)
    (B' : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q) (Z : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686)
    (hU : MatrixLinearNs1134 fun o => (A o, (B' o, Z o))) :
    tensorLiouvilleDef_126 (y.Y A ⊞₂ (y₀.Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')) (y.Y A ⊞₂ y₁.Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) = norm_integral_eq_of_measurable_lem (y.Y A) ^ 2 + tensorLiouvilleDef_126 (y₀.Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') (y₁.Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) ∧
      tensorLiouvilleDef_126 (y.Y A ⊞₂ (y₀.Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')) (y.Y A) = norm_integral_eq_of_measurable_lem (y.Y A) ^ 2 ∧
      tensorLiouvilleDef_126 (y.Y (fun o => IsZmodZmodEqPred20 (A o) (IsZmodZmodEqPred20 (B' o) (Z o))) ⊞₂ (y₀.Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')) (y.Y (fun o => IsZmodZmodEqPred20 (A o) (IsZmodZmodEqPred20 (B' o) (Z o)))) = norm_integral_eq_of_measurable_lem (y.Y (fun o => IsZmodZmodEqPred20 (A o) (IsZmodZmodEqPred20 (B' o) (Z o)))) ^ 2 ∧
      norm_integral_eq_of_measurable_lem (y.Y (fun o => IsZmodZmodEqPred20 (A o) (IsZmodZmodEqPred20 (B' o) (Z o)))) = norm_integral_eq_of_measurable_lem (y.Y A) := by
  obtain ⟨hA, hV, hI⟩ := convex_measure_iff_lem_102.1 hU
  obtain ⟨hB, IsConvexMeasureExistsPred82, -⟩ := convex_measure_iff_lem_102.1 hV
  have h_step_hyp_11636 : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (B' o) (Z o) :=
    convex_measure_eq_of_zmod_lem_468 (A := B') (V := Z) hV fun z α => ((z α).val : ZMod Q)
  have hU' : MatrixLinearNs1134 fun o => (IsZmodZmodEqPred20 (A o) (IsZmodZmodEqPred20 (B' o) (Z o)), (B' o, Z o)) := by
    refine MatrixLinearNs1134.convex_measure_eq_lem_3554 hU fun ω ω' => ?_
    constructor
    · intro h
      simp only [Prod.mk.injEq] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨by rw [h1, h2, h3], h2, h3⟩
    · intro h
      simp only [Prod.mk.injEq] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨?_, h2, h3⟩
      funext α
      have := congrFun h1 α
      simp only [IsZmodZmodEqPred20] at this
      rw [h2, h3] at this
      exact add_right_cancel this
  obtain ⟨hA', -, hI'⟩ := convex_measure_iff_lem_102.1 hU'
  have h_step_hyp_7534 : IsConvexMeasureEqPred184 Z (fun o => (B' o, Z o)) := fun ω ω' h => congrArg Prod.snd h
  have schemesCurvesDef_832 : IsConvexMeasureEqPred184 B' (fun o => (B' o, Z o)) := fun ω ω' h => congrArg Prod.fst h
  have h_step_hyp_50190 : IsConvexMeasureEqPred184 (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) (fun o => (B' o, Z o)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [h.1, h.2]
  have hs : ConvexMeasureConeNs2 (fun o => (B' o, Z o)) (y₀.Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') :=
    (closed_abs_eq_lem_2 _).1.box _ (_root_.ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1524.convex_measure_prop_lem_1572 h_step_hyp_7534 (y₀.fix Z IsConvexMeasureExistsPred82)) _ (_root_.ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1524.convex_measure_prop_lem_1572 schemesCurvesDef_832 (convex_measure_eq_lem_6708 hB.1))
  have ht : ConvexMeasureConeNs2 (fun o => (B' o, Z o)) (y₁.Y fun o => IsZmodZmodEqPred20 (B' o) (Z o)) :=
    _root_.ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1524.convex_measure_prop_lem_1572 h_step_hyp_50190 (y₁.fix _ h_step_hyp_11636)
  have h0 : ConvexMeasureConeNs2 (fun o => (B' o, Z o)) (0 : w.A.M.F) := (closed_abs_eq_lem_2 _).1.zero
  have norm_le_lem : ConvexMeasureConeNs14 (y.Y A) := convex_measure_mem_lem_406 w.A.prod (y.mean A hA)
  have h_step_hyp_41768 : ConvexMeasureConeNs14 (y.Y A ⊞₂ y.Y A) := convex_measure_mem_lem_406 w.A.prod (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, y.mean A hA, add_zero])
  have h_norm_hyp_4 : ConvexMeasureConeNs14 (y.Y fun o => IsZmodZmodEqPred20 (A o) (IsZmodZmodEqPred20 (B' o) (Z o))) := convex_measure_mem_lem_406 w.A.prod (y.mean _ hA')
  have h_step_hyp_11680 : ConvexMeasureConeNs14 ((y.Y fun o => IsZmodZmodEqPred20 (A o) (IsZmodZmodEqPred20 (B' o) (Z o))) ⊞₂
      (y.Y fun o => IsZmodZmodEqPred20 (A o) (IsZmodZmodEqPred20 (B' o) (Z o)))) :=
    convex_measure_mem_lem_406 w.A.prod (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, y.mean _ hA', add_zero])
  have coreArithmeticDef_1330 := y.fix A hA
  have h_step_hyp_39374 := y.fix _ hA'
  refine ⟨?_, ?_, ?_, matrix_linear_eq_lem_6050 y _ _ hA' hA⟩
  · rw [(convex_measure_eq_lem_7626 hI norm_le_lem norm_le_lem h_step_hyp_41768 coreArithmeticDef_1330 coreArithmeticDef_1330 hs ht).2.1, convex_measure_eq_zero_lem_266]
  · have := (convex_measure_eq_lem_7626 hI norm_le_lem norm_le_lem h_step_hyp_41768 coreArithmeticDef_1330 coreArithmeticDef_1330 hs h0).2.1
    rwa [convex_measure_eq_lem_2852, convex_measure_eq_lem_500 _ (0 : w.A.M.F), convex_measure_eq_zero_lem_578, add_zero, convex_measure_eq_zero_lem_266] at this
  · have := (convex_measure_eq_lem_7626 hI' h_norm_hyp_4 h_norm_hyp_4 h_step_hyp_11680 h_step_hyp_39374 h_step_hyp_39374 hs h0).2.1
    rwa [convex_measure_eq_lem_2852, convex_measure_eq_lem_500 _ (0 : w.A.M.F), convex_measure_eq_zero_lem_578, add_zero, convex_measure_eq_zero_lem_266] at this

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146
