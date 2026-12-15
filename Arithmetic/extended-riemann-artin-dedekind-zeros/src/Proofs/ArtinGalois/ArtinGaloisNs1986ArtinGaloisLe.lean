module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois76
public import Proofs.ArtinGalois.ArtinGaloisNs816ArtinGalois2154
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq
public import Proofs.ArtinGalois.QuantitativeConvexMeasureEqPart7
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1986
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_3660 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
      E.S.b F.IsCoreArithmeticPropPred2 (E.S.nu_2 F.polyMatrixProdDef) ≤ E.S.b F.IsCoreArithmeticPropPred2 (E.S.nu_2 (E.prodDef_2 F.σ F.r F.X.IsAbsLePred26)) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨0, 0, ?_⟩
  intro E _ F _
  haveI : E.w.W.IsDense := E.w.artin_galois_eq_lem_1964
  have hU := F.X.deriv_norm_eventually_lem
  have h_le_hyp_14208 : MatrixLinearNs1134 F.X.IsAbsLePred26 :=
    PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := F.X.IsAbsLePred26) (E' := fun ω => (F.X.V ω, F.X.A ω, F.X.U ω)) hU
  have hR : MatrixLinearNs1134 fun ω => (F.X.V ω, F.X.A ω, F.X.U ω) :=
    PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := F.X.IsAbsLePred26) (E' := fun ω => (F.X.V ω, F.X.A ω, F.X.U ω)) hU
  have hV : MatrixLinearNs1134 F.X.V :=
    PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := F.X.V) (E' := fun ω => (F.X.A ω, F.X.U ω)) hR
  have hIR : PlacedTensorLiouville.MatrixLinearNs370.Indep F.X.IsAbsLePred26 fun ω => (F.X.V ω, F.X.A ω, F.X.U ω) :=
    (convex_measure_iff_lem_102.mp hU).2.2
  have hI : PlacedTensorLiouville.MatrixLinearNs370.Indep F.X.IsAbsLePred26 F.X.V :=
    hIR.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have h_step_hyp_8684 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F.X.V F.X.IsAbsLePred26) :=
    convex_measure_iff_lem_102.mpr ⟨hV, h_le_hyp_14208, hI.symm⟩
  have h_step_hyp_36928 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m (E.convex_measure_ne_zero_lem_166 F.v) :=
    ⟨F.val_fld_4708.1, F.val_fld_4708.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, F.val_fld_4708.2.2.2.1⟩
  have h_step_hyp_34296 : ConvexMeasureConeNs14 F.IsCoreArithmeticPropPred2 := E.ℛ.coreArithmeticDef_824 F.X.IsAbsLePred26 h_step_hyp_36928 F.val_fld_4708.2.2.2.2 h_le_hyp_14208
  have h_step_hyp_32350 : ConvexMeasureConeNs2 F.X.IsAbsLePred26 F.IsCoreArithmeticPropPred2 := E.ℛ.fix F.X.IsAbsLePred26 h_step_hyp_36928 F.val_fld_4708.2.2.2.2 h_le_hyp_14208
  have hres : ∀ j : ℕ, IsConvexMeasureEqPred184 (E.tensor_liouville_le_lem_2 (j + 1) F.X.IsAbsLePred26) F.X.IsAbsLePred26 := by
    intro j o o' h
    exact congrArg (fun x : convexMeasureDef_696 E.w.D F.S.Ω =>
      zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ (j + 1)) (E.w.artinGaloisDef_1058 1 (fun _ => x) o)) h
  have h_step_hyp_51672 : ∀ j : ℕ, Loc (E.tensor_liouville_le_lem_2 (j + 1) F.X.IsAbsLePred26) := fun j => h_le_hyp_14208.1.convex_measure_eq_lem_7476 (hres j)
  have h_step_hyp_45772 : ConvexMeasureConeNs14 (E.prodDef_2 F.σ F.r F.X.IsAbsLePred26) :=
    AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_2154 E.w _ fun j _ =>
      ((AnalyticZeroFree.Field.Quantitative.core_arithmetic_eq_lem_18084 (h := E.w.toConvexMeasureReductionNs) (h_step_hyp_51672 j)).smul _).coreArithmeticDef_824
  have h_step_hyp_59330 : ConvexMeasureConeNs2 F.X.IsAbsLePred26 (E.prodDef_2 F.σ F.r F.X.IsAbsLePred26) :=
    AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_1974 E.w _ fun j _ =>
      PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506.convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 (h_step_hyp_51672 j)).mono (hres j)) _
  set t : ℝ≥0 := (F.σ 0).toNNReal with ht
  have hu : AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs (t • IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) :=
    (AnalyticZeroFree.Field.Quantitative.core_arithmetic_eq_lem_18084 (h := E.w.toConvexMeasureReductionNs) hV.1).smul t
  obtain ⟨u', hu', h_eq_hyp_3362, -, h_le_hyp_13218⟩ := ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_eq_lem_19906 (h := E.w.toConvexMeasureReductionNs) h_step_hyp_8684 t
  have key := E.S.core_arithmetic_le_lem_2494 hu hu' h_eq_hyp_3362 (h_le_hyp_13218 _ h_step_hyp_45772 h_step_hyp_59330) (h_le_hyp_13218 _ h_step_hyp_34296 h_step_hyp_32350) h_step_hyp_45772.integrable_integral_eq_of_tendsto_lem h_step_hyp_34296.integrable_integral_eq_of_tendsto_lem
  have hip : tensorLiouvilleDef_126 F.IsCoreArithmeticPropPred2 (t • IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) = 0 := by
    rw [convex_measure_eq_lem_5064, (convex_measure_eq_zero_lem_106 hI h_step_hyp_32350).2, mul_zero]
  have hpos : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.prop_fld_1142
    exact mul_nonneg E.g.val_fld_5168.le (inv_nonneg.mpr (pow_pos h_diff_hyp k).le)
  show E.S.b F.IsCoreArithmeticPropPred2 (E.S.nu_2 (E.prodDef_2 F.σ F.r F.X.IsAbsLePred26 ⊞₂ t • IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V)) ≤ _
  rw [key, hip]
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1986

end
