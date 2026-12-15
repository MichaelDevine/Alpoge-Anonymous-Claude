module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois76
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs318AbsMem8
public import Proofs.ArtinGalois.QuantitativeHostArtinGaloisEq
public import Proofs.ArtinGalois.QuantitativeConvexMeasureEqPart7
public import Proofs.ArtinGalois.FieldArtinGaloisEqPart15
public import Proofs.CoreArithmetic.AnalyticZeroFreeDefect
public import Proofs.CombinatoricsGraph.CoreArithmeticNs962CombinatoricsGraphIff
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1986.ArtinGaloisNs2904
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs268

theorem artin_galois_prop_lem_2670 (E : SchemesCurvesNs564 L) {Γ σ : Type} (Z : towerBound → Γ) (s : Finset σ) (u : σ → E.w.W.M.F)
    (hu : ∀ i, PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 Z (u i) ∧ ConvexMeasureConeNs14 (u i)) :
    PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_1546 s u) ∧ ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 s u) := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [PlacedTensorLiouville.MatrixLinearNs370.abs_eq_lem_178]
    exact congrArg (core_arithmetic_prop_lem_1546 s) (funext fun i => (hu i).1 g hg)
  · unfold core_arithmetic_prop_lem_1546
    generalize s.toList = l
    induction l with
    | nil => exact (AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs318.abs_mem_lem_8 E.w.toConvexMeasureReductionNs Z).2
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact (AnalyticZeroFree.Field.Ext.convex_measure_prop_lem_88 E.w.toConvexMeasureReductionNs.toExt).2.1 _ _ (hu i).2 ih

theorem artin_galois_eq_zero_lem_504 (E : SchemesCurvesNs564 L) (σ : ℕ → ℝ) (r : ℕ) {q : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q)
    (hres : ∀ j, Loc (E.tensor_liouville_le_lem_2 (j + 1) X) ∧ IsConvexMeasureEqPred184 (E.tensor_liouville_le_lem_2 (j + 1) X) X) :
    (E.prodDef_2 σ r X).integrable_integral_eq_of_tendsto_lem = 0 ∧ PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 X (E.prodDef_2 σ r X) ∧ ConvexMeasureConeNs14 (E.prodDef_2 σ r X) := by
  have hpp : ∀ j, AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs ((σ j - σ (j + 1)).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) X)) :=
    fun j => (AnalyticZeroFree.Field.Quantitative.core_arithmetic_eq_lem_18084 (hres j).1).smul _
  refine ⟨?_, artin_galois_prop_lem_2670 E X _ _ fun j => ⟨?_, (hpp j).coreArithmeticDef_824⟩⟩
  · unfold SchemesCurvesNs564.prodDef_2
    rw [AnalyticZeroFree.Field.Quantitative.artin_galois_eq_zero_lem_582]
    exact Finset.sum_eq_zero fun j _ => (hpp j).convex_measure_eq_zero_lem_854
  · intro g hg
    rw [smul_comm g, ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_6708 (hres j).1).mono (hres j).2) g hg]

theorem artin_galois_prop_lem_1658 (E : SchemesCurvesNs564 L) {q : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) (hX : Loc X) (k : ℕ) :
    Loc (E.tensor_liouville_le_lem_2 k X) ∧ IsConvexMeasureEqPred184 (E.tensor_liouville_le_lem_2 k X) X := by
  refine ⟨hX.comp fun x => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ k) (core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) x), fun ω ω' h => ?_⟩
  show zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ k) (core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X ω)) = zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ k) (core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X ω'))
  rw [h]

theorem artin_galois_le_lem_2062 (E : SchemesCurvesNs564 L) (F : E.ArtinGaloisNs662)
    (hres : ∀ j, Loc (E.tensor_liouville_le_lem_2 (j + 1) F.X.IsAbsLePred26) ∧ IsConvexMeasureEqPred184 (E.tensor_liouville_le_lem_2 (j + 1) F.X.IsAbsLePred26) F.X.IsAbsLePred26)
    (u' : E.w.W.M.F) (hu' : Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs u') (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) u')
    (h_le_hyp_13218 : ∀ y : E.w.W.M.F, ConvexMeasureConeNs14 y → ConvexMeasureConeNs2 F.X.IsAbsLePred26 y → FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) u' y) :
    -(F.σ 0 * H F.X.V) ≤ E.S.b u' (E.S.nu_2 F.polyMatrixProdDef) := by
  have hU := F.X.deriv_norm_eventually_lem
  have h_le_hyp_14208 : MatrixLinearNs1134 F.X.IsAbsLePred26 := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hU
  have hV : MatrixLinearNs1134 F.X.V := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hU)
  have h_step_hyp_26658 : PlacedTensorLiouville.MatrixLinearNs370.Indep F.X.IsAbsLePred26 F.X.V :=
    (PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.mvpoly_poly_val_le_lem hU).mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have h_step_hyp_12344 : Loc F.X.V := hV.1
  have h_le_hyp_11494 : 0 ≤ F.σ 0 := by
    have := F.val_fld_1466 (Nat.zero_le F.r)
    rw [F.prop_fld_2094 F.r le_rfl] at this
    exact this
  set t : ℝ≥0 := (F.σ 0).toNNReal with ht
  set y := IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V with hy
  set x := E.prodDef_2 F.σ F.r F.X.IsAbsLePred26 with hx
  obtain ⟨hxm, h_step_hyp_59894, h_step_hyp_16150⟩ := artin_galois_eq_zero_lem_504 E F.σ F.r F.X.IsAbsLePred26 hres
  have h_step_hyp_23042 : AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs y := AnalyticZeroFree.Field.Quantitative.core_arithmetic_eq_lem_18084 h_step_hyp_12344
  have h_step_hyp_2858 : PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 F.X.V y := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_6708 h_step_hyp_12344
  have h_step_hyp_10208 : FilteredRingGrading.WittSubspacePointsNs4 y u' x := h_le_hyp_13218 x h_step_hyp_16150 h_step_hyp_59894
  have h_step_hyp_9268 : FilteredRingGrading.WittSubspacePointsNs4 y u' y := FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_3640 h_eq_hyp_3362
  have h_step_hyp_60310 : FilteredRingGrading.WittSubspacePointsNs4 y u' u' := FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_1652 h_eq_hyp_3362
  have h_step_hyp_928 : FilteredRingGrading.ConvexMeasureShiftNs (t • y) (t • u') := h_eq_hyp_3362.smul t
  have hkx : FilteredRingGrading.WittSubspacePointsNs4 (t • y) (t • u') x := FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_2440 h_eq_hyp_3362 h_step_hyp_10208 t
  have hku : FilteredRingGrading.WittSubspacePointsNs4 (t • y) (t • u') u' := FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_2440 h_eq_hyp_3362 h_step_hyp_60310 t
  have h_mem_hyp_3566 := ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_le_lem_2494 E.S (h_step_hyp_23042.smul t) (hu'.smul t) h_step_hyp_928 hkx hku hxm hu'.convex_measure_eq_zero_lem_854
  have h_le_hyp_9238 : F.polyMatrixProdDef = x ⊞₂ t • y := rfl
  rw [h_le_hyp_9238, h_mem_hyp_3566]
  have hbase : tensorLiouvilleDef_126 u' x ≤ E.S.b u' (E.S.nu_2 x) := by
    have := (E.S.norm_iff_lem.convex_measure_eq_zero_lem_526 u' x).1
    rwa [AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 hu'.convex_measure_eq_zero_lem_854, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 hxm] at this
  have hyx : tensorLiouvilleDef_126 y x = 0 := by
    have h2 := AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs318.artin_galois_eq_lem_8884 E.w.toConvexMeasureReductionNs h_step_hyp_26658 (a := x) (a' := 0) (b := 0) (b' := y)
      ⟨h_step_hyp_59894, h_step_hyp_16150⟩ (AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs318.abs_mem_lem_8 E.w.toConvexMeasureReductionNs F.X.IsAbsLePred26)
      (AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs318.abs_mem_lem_8 E.w.toConvexMeasureReductionNs F.X.V) ⟨h_step_hyp_2858, h_step_hyp_23042.coreArithmeticDef_824⟩
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]
    simpa using h2
  have h_step_hyp_61118 : tensorLiouvilleDef_126 u' x = 0 := by
    have h1 := (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 h_eq_hyp_3362 x).1 h_step_hyp_10208
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 x y, hyx] at h1
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]
    linarith
  have h_step_hyp_19990 : tensorLiouvilleDef_126 y y = H F.X.V := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, hy, PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_5852 h_step_hyp_12344]
  have huy : tensorLiouvilleDef_126 u' (t • y) = -(F.σ 0 * H F.X.V) := by
    have h1 := (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 h_eq_hyp_3362 y).1 h_step_hyp_9268
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5064, CoreArithmeticNs3666.convex_measure_eq_lem_500 u' y, ht, Real.coe_toNNReal _ h_le_hyp_11494]
    rw [h_step_hyp_19990] at h1
    have : tensorLiouvilleDef_126 y u' = -H F.X.V := by linarith
    rw [this]
    ring
  linarith

end ArtinGaloisNs268

theorem matrix_linear_mem_lem (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
    ∀ u' : E.w.W.M.F, Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs u' → FilteredRingGrading.ConvexMeasureShiftNs (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) u' →
      (∀ y : E.w.W.M.F, ConvexMeasureConeNs2 F.X.V y → FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) u' y) →
      (∀ y : E.w.W.M.F, ConvexMeasureConeNs14 y → ConvexMeasureConeNs2 F.X.IsAbsLePred26 y → FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) u' y) →
      -(F.σ 0 * H F.X.V) - E.g.β * (E.Z ^ k)⁻¹ / 2 ≤ E.S.b u' (E.S.nu_2 F.polyMatrixProdDef) := by
  intro k
  refine ⟨0, 0, fun E _ F _ u' hu' h_eq_hyp_3362 _ h_le_hyp_13218 => ?_⟩
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.prop_fld_1142
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.val_fld_5168.le (inv_nonneg.2 (pow_pos h_diff_hyp k).le)
  have := ArtinGaloisNs268.artin_galois_le_lem_2062 E F (fun j =>
    ArtinGaloisNs268.artin_galois_prop_lem_1658 E F.X.IsAbsLePred26 (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 F.X.deriv_norm_eventually_lem).1 (j + 1)) u' hu' h_eq_hyp_3362 h_le_hyp_13218
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1986.ArtinGaloisNs2904

end
