module

public import Proofs.ArtinGalois.ArtinGaloisNs2948ArtinGalois568
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq
public import Proofs.CombinatoricsGraph.FrameCombinatoricsGraphCard
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphEqPart2
public import Proofs.ArtinGalois.FieldArtinGaloisEqPart15
public import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318MetricConvexMeasureEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.Local2.CoreArithmeticNs3248 CombinatoricsGraphNs104

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_zero_lem_798 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] (x : X) : (0 : ℝ≥0) • x = 0 :=
  CoreArithmeticNs2318.convex_measure_eq_lem_4748 (by rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, CoreArithmeticNs2318.convex_measure_eq_zero_lem_128, CoreArithmeticNs2318.convex_measure_iff_lem_362]; simp)

theorem artin_galois_prop_lem_2276 {S : CoreArithmeticNs3722} {D : Type} [Fintype D] [DecidableEq D] (X : CoreArithmeticNs2822 S D) :
    IsConvexMeasureEqPred184 (X.X 0) (mvpoly_poly_eq_lem_28 X.IsAbsLePred26 X.V) := by
  intro ω ω' h
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
  funext c
  simp [CoreArithmeticNs2822.X, CoreArithmeticNs2822.IsAbsEqZeroPred22, CoreArithmeticNs2822.T, h.1, h.2]

theorem poly_eq_of_mvpoly_lem_94 (E : SchemesCurvesNs564 L) (F : E.ArtinGaloisNs662) :
    E.S.b F.B (E.S.nu_2 (artinGaloisDef_274 F)) = E.S.b F.B (E.S.nu_2 F.polyMatrixProdDef) := by
  have hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F.X.IsAbsLePred26 (mvpoly_poly_eq_lem_28 F.X.V (mvpoly_poly_eq_lem_28 F.X.A F.X.U))) := F.X.deriv_norm_eventually_lem
  obtain ⟨h_le_hyp_14208, h_step_hyp_7532, h_step_hyp_33824⟩ := convex_measure_iff_lem_102.1 hU
  obtain ⟨hV, hAU, h_step_hyp_50482⟩ := convex_measure_iff_lem_102.1 h_step_hyp_7532
  obtain ⟨hA, -, -⟩ := convex_measure_iff_lem_102.1 hAU
  have h_step_hyp_23772 : PlacedTensorLiouville.MatrixLinearNs370.Indep (mvpoly_poly_eq_lem_28 F.X.IsAbsLePred26 F.X.V) (mvpoly_poly_eq_lem_28 F.X.A F.X.U) := (Indep.convex_measure_eq_lem_18 h_step_hyp_33824 h_step_hyp_50482).1
  have h_step_hyp_17632 : PlacedTensorLiouville.MatrixLinearNs370.Indep (mvpoly_poly_eq_lem_28 F.X.IsAbsLePred26 F.X.V) F.X.A := h_step_hyp_23772.mono (core_arithmetic_eq_lem_17244 _) (convex_measure_eq_lem_7102 _ _)
  have h_step_hyp_1534 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F.X.IsAbsLePred26 F.X.V) :=
    convex_measure_iff_lem_102.2 ⟨h_le_hyp_14208, hV, h_step_hyp_33824.mono (core_arithmetic_eq_lem_17244 _) (convex_measure_eq_lem_7102 _ _)⟩
  have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F.X.A (mvpoly_poly_eq_lem_28 F.X.IsAbsLePred26 F.X.V)) := convex_measure_iff_lem_102.2 ⟨hA, h_step_hyp_1534, h_step_hyp_17632.symm⟩
  obtain ⟨u', hu', h_eq_hyp_3362, -, h_le_hyp_13218⟩ :=
    ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_eq_lem_19906 (h := E.w.toConvexMeasureReductionNs) h_step_hyp_18170 (F.σ 0).toNNReal
  by_cases ht : (F.σ 0).toNNReal = 0
  · have h0 : (F.σ 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.A = 0 := by rw [ht]; exact artin_galois_eq_zero_lem_798 _
    rw [show artinGaloisDef_274 F = F.polyMatrixProdDef ⊞₂ (F.σ 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.A from rfl, h0, convex_measure_eq_lem_2852]
  have hu : Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs ((F.σ 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.A) :=
    ⟨(ConvexMeasureNs406.F (Setoid.ker F.X.A)).tensorLiouvilleDef_6 (F.σ 0).toNNReal,
      convex_measure_eq_lem_7592.scale (convex_measure_eq_lem_3392 hA.1) (lt_of_le_of_ne (F.σ 0).toNNReal.2 (Ne.symm (by exact_mod_cast ht))),
      E.w.W.scale _ _ ht (convex_measure_eq_lem_3392 hA.1)⟩
  have h_step_hyp_61424 : MatrixLinearNs1134 (F.X.X 0) := by
    have h0 := F.X.matrix_linear_eq_of_zmod_lem_106 0 (Nat.zero_le _)
    have h1 := (convex_measure_iff_lem_102.1 (convex_measure_iff_lem_102.1 h0).2.1).1
    exact (convex_measure_iff_lem_316.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have h_eq_hyp_1204 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m (E.convex_measure_ne_zero_lem_166 F.v) :=
    ⟨F.artin_galois_le_lem_3760.1, F.artin_galois_le_lem_3760.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, F.artin_galois_le_lem_3760.2.2.2.1⟩
  have hBN : ConvexMeasureConeNs14 F.B := E.ℛ.coreArithmeticDef_824 (F.X.X 0) h_eq_hyp_1204 F.artin_galois_le_lem_3760.2.2.2.2 h_step_hyp_61424
  have core_arithmetic_eq_lem_21894 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 F.X.IsAbsLePred26 F.X.V) F.B :=
    ConvexMeasureConeNs2.mono (E.ℛ.fix (F.X.X 0) h_eq_hyp_1204 F.artin_galois_le_lem_3760.2.2.2.2 h_step_hyp_61424) (artin_galois_prop_lem_2276 F.X)
  have h_step_hyp_46316 : Loc F.X.IsAbsLePred26 := h_le_hyp_14208.1
  have hres : ∀ j : ℕ, IsConvexMeasureEqPred184 (E.tensor_liouville_le_lem_2 (j + 1) F.X.IsAbsLePred26) (mvpoly_poly_eq_lem_28 F.X.IsAbsLePred26 F.X.V) := by
    intro j ω ω' h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    exact congrArg (fun x => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ (j + 1)) (E.w.artinGaloisDef_1058 1 (fun _ => x) ω)) h.1
  have h_eq_hyp_2192 := (closed_abs_eq_lem_2 (X := E.w.W.M.F) (mvpoly_poly_eq_lem_28 F.X.IsAbsLePred26 F.X.V)).1
  have h_step_hyp_59330 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 F.X.IsAbsLePred26 F.X.V) (E.prodDef_2 F.σ F.r F.X.IsAbsLePred26) := by
    refine h_eq_hyp_2192.core_arithmetic_prop_lem_1546 fun j _ => h_eq_hyp_2192.smul _ _ ?_
    exact ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (h_step_hyp_1534.1.convex_measure_eq_lem_7476 (hres j))) (hres j)
  have h_ne_zero_hyp_324 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 F.X.IsAbsLePred26 F.X.V) ((F.σ 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) :=
    h_eq_hyp_2192.smul _ _ (ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 hV.1) (inj_eq_lem_156 _ _))
  have h_step_hyp_36016 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 F.X.IsAbsLePred26 F.X.V) F.polyMatrixProdDef := h_eq_hyp_2192.box _ h_step_hyp_59330 _ h_ne_zero_hyp_324
  have h_le_hyp_2026 := Ext.convex_measure_prop_lem_88 E.w.toExt
  have h_step_hyp_2094 : ConvexMeasureConeNs22 {x : E.w.W.M.F | ConvexMeasureConeNs14 x} := ⟨by
      have h0 := convex_measure_eq_lem_3042 (W := E.w.W) (Loc.convex_measure_eq_lem_7476 hA.1 (Z' := fun _ : towerBound => ()) (fun _ _ _ => rfl))
      rwa [convex_measure_eq_zero_lem_312] at h0, fun c x hx => h_le_hyp_2026.2.2 c x hx, fun x hx y hy => h_le_hyp_2026.2.1 x y hx hy⟩
  have h_step_hyp_45772 : ConvexMeasureConeNs14 (E.prodDef_2 F.σ F.r F.X.IsAbsLePred26) :=
    h_step_hyp_2094.core_arithmetic_prop_lem_1546 fun j _ => h_step_hyp_2094.smul _ _ (convex_measure_eq_lem_3042 (h_step_hyp_1534.1.convex_measure_eq_lem_7476 (hres j)))
  have h_step_hyp_18706 : ConvexMeasureConeNs14 F.polyMatrixProdDef := h_step_hyp_2094.box _ h_step_hyp_45772 _ (h_step_hyp_2094.smul _ _ (convex_measure_eq_lem_3042 hV.1))
  have h_mem_hyp_3566 := ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_le_lem_2494 E.S hu hu' h_eq_hyp_3362 (h_le_hyp_13218 _ h_step_hyp_18706 h_step_hyp_36016) (h_le_hyp_13218 _ hBN core_arithmetic_eq_lem_21894) h_step_hyp_18706.integrable_integral_eq_of_tendsto_lem hBN.integrable_integral_eq_of_tendsto_lem
  have hip : tensorLiouvilleDef_126 F.B ((F.σ 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.A) = 0 := by
    have : E.w.W.IsDense := Ext.artin_galois_eq_lem_1964 E.w.toExt
    rw [CoreArithmeticNs2318.convex_measure_eq_lem_5064, (convex_measure_eq_zero_lem_106 h_step_hyp_17632 core_arithmetic_eq_lem_21894).2, mul_zero]
  rw [show artinGaloisDef_274 F = F.polyMatrixProdDef ⊞₂ (F.σ 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.A from rfl, h_mem_hyp_3566, hip, add_zero]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948

end
