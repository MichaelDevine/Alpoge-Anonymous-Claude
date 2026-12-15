module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.QuantitativeSumMem1366
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart61
public import Proofs.CoreArithmetic.AnalyticZeroFreeDefect

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs948

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_246 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ v : R.supp → Fin ArtinGaloisNs846.I → SchemesCurvesNs564.ConvexMeasureNs1294 L, (∀ p b, (R.L' p).IsArtinGaloisExistsPred552 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (ArtinGaloisNs846.card_le_lem_296 p.1) (v p b)) →
    ∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 →
      ∀ p ∈ R.artinGaloisDef_78, ArtinGaloisNs846.matrix_linear_mem_lem_514 * R.logCardDef - ArtinGaloisNs846.matrix_linear_mem_lem_514 * ArtinGaloisNs846.x ^ (-8 : ℝ) ≤
        (R.prop_fld_288 p.1).b (R.CoreArithmeticNs1604 X artinGaloisDef_1172) ((R.prop_fld_288 p.1).nu_2 (R.artinGaloisDef_656 X artinGaloisDef_1172)) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_le_hyp_6298 _ convexMeasureDef_830 primitiveElementConstant c B => ⟨1, fun ArtinGaloisNs846 R hx v _ X artinGaloisDef_1172 hU p _ => ?_⟩⟩
  haveI := ArtinGaloisNs846.val_fld_724
  have h_diff_hyp : (0 : ℝ) < R.Z := by linarith [R.prop_fld_1142]
  have hh : 0 < ArtinGaloisNs846.h := lt_of_lt_of_le (by positivity) R.prop_fld_1728
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  have ht : 0 ≤ ArtinGaloisNs846.matrix_linear_mem_lem_514 := by unfold ArtinGaloisNs692.matrix_linear_mem_lem_514 ArtinGaloisNs692.a₀; positivity
  let e : (R.ArtinGaloisNs1844 → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) × (Fin ArtinGaloisNs846.I → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q') ≃
      (R.ArtinGaloisNs1844 → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) × (Fin ArtinGaloisNs846.I → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q') :=
    { toFun := fun z => (fun k => z.1 k + zmodDef_370 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) ArtinGaloisNs846.q (-core_arithmetic_iff_lem_206 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z.2 (R.absDef_362 k))), z.2)
      invFun := fun z => (fun k => z.1 k - zmodDef_370 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) ArtinGaloisNs846.q (-core_arithmetic_iff_lem_206 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z.2 (R.absDef_362 k))), z.2)
      left_inv := fun z => Prod.ext (funext fun k => add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (funext fun k => sub_add_cancel _ _) rfl }
  have hU' : MatrixLinearNs1134 fun o => ((fun k => X k o), fun b => artinGaloisDef_1172 b o) := hU
  have h_mem_hyp_2146 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o k => R.artinGaloisDef_902 X artinGaloisDef_1172 k o) (fun o b => artinGaloisDef_1172 b o)) := convex_measure_eq_lem_4042 hU' e
  have h_mem_hyp_3324 : MatrixLinearNs1134 (fun o k => R.artinGaloisDef_902 X artinGaloisDef_1172 k o) := convex_measure_eq_lem_6298 h_mem_hyp_2146
  have hL2 : Loc (fun o => ((fun b => zmodDef_370 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Q ^ R.r') (ArtinGaloisNs846.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b) o)),
      fun k => R.artinGaloisDef_902 X artinGaloisDef_1172 k o)) := by
    obtain ⟨I, hI⟩ := hU'.1
    refine ⟨I, fun ω ω' hω => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hI hω)
    have hX : ∀ k, X k ω = X k ω' := fun k => congrFun h1 k
    have h_le_hyp_11880 : ∀ b, artinGaloisDef_1172 b ω = artinGaloisDef_1172 b ω' := fun b => congrFun h2 b
    simp only [ArtinGaloisNs1672.artinGaloisDef_902, AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.zmodDef_188, AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, hX, h_le_hyp_11880]
  have h_eq_zero_hyp_138 : (R.CoreArithmeticNs1604 X artinGaloisDef_1172).integrable_integral_eq_of_tendsto_lem = 0 := (convex_measure_eq_lem_3042 h_mem_hyp_3324.1).integrable_integral_eq_of_tendsto_lem
  have h_eq_zero_hyp_38 : (ArtinGaloisNs846.matrix_linear_mem_lem_514.toNNReal • R.MatrixLinearNs1124 X artinGaloisDef_1172).integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [FilteredRingGrading.integral_le_lem_12]
    unfold ArtinGaloisNs1672.MatrixLinearNs1124
    rw [(convex_measure_eq_lem_3042 hL2).integrable_integral_eq_of_tendsto_lem, mul_zero]
  have hb := ((R.prop_fld_288 p.1).norm_iff_lem.convex_measure_eq_zero_lem_526 (R.CoreArithmeticNs1604 X artinGaloisDef_1172) (ArtinGaloisNs846.matrix_linear_mem_lem_514.toNNReal • R.MatrixLinearNs1124 X artinGaloisDef_1172)).1
  have hip : tensorLiouvilleDef_126 (R.CoreArithmeticNs1604 X artinGaloisDef_1172) (R.MatrixLinearNs1124 X artinGaloisDef_1172) = R.logCardDef := by
    rw [convex_measure_eq_lem_500]
    unfold ArtinGaloisNs1672.MatrixLinearNs1124 ArtinGaloisNs1672.CoreArithmeticNs1604
    rw [convex_measure_eq_lem_470 hL2 (inj_eq_lem_156 (fun o b => zmodDef_370 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Q ^ R.r') (ArtinGaloisNs846.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b) o))
      (fun o k => R.artinGaloisDef_902 X artinGaloisDef_1172 k o)), log_card_eq_lem_12 h_mem_hyp_3324]
    unfold ArtinGaloisNs1672.logCardDef
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    ring
  rw [AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 h_eq_zero_hyp_138, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 h_eq_zero_hyp_38, convex_measure_eq_lem_5064, hip, Real.coe_toNNReal _ ht] at hb
  have h_le_hyp_6580 : 0 ≤ ArtinGaloisNs846.matrix_linear_mem_lem_514 * ArtinGaloisNs846.x ^ (-8 : ℝ) := mul_nonneg ht (Real.rpow_nonneg hx0.le _)
  show ArtinGaloisNs846.matrix_linear_mem_lem_514 * R.logCardDef - ArtinGaloisNs846.matrix_linear_mem_lem_514 * ArtinGaloisNs846.x ^ (-8 : ℝ) ≤
    (R.prop_fld_288 p.1).norm_iff_lem.b (R.CoreArithmeticNs1604 X artinGaloisDef_1172) ((R.prop_fld_288 p.1).norm_iff_lem.nu_2 (ArtinGaloisNs846.matrix_linear_mem_lem_514.toNNReal • R.MatrixLinearNs1124 X artinGaloisDef_1172))
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs948
