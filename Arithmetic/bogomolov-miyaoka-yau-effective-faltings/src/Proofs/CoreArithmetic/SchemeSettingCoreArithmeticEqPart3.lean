module
public import Proofs.SchemesCurves.SchemeSettingDefsSchemesCurves458
public import Proofs.ArtinGalois.SchemeSettingMvpolyPoly1370
public import Proofs.CoreArithmetic.EffectiveFormNext
public import Proofs.CoreArithmetic.MatrixLinearNs768CoreArithmeticStruct370

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SchemeSetting
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 SchemesCurvesNs610

theorem core_arithmetic_eq_lem_8410 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) : Lift G (jump G) :=
  ⟨hG, fun b => by simpa using hG.core_arithmetic_le_lem_926 (i := 1) (by norm_num) b⟩

theorem core_arithmetic_prop_lem_3038 (generator : IsSchemesCurvesEqPred164)
    (comparison : IsSchemesCurvesEqPred142) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) :
    IsLogHeightDiscrFinrankExistsPred32 (jump G) ∧ IsMvpolyPolyIdealExistsPred186 (jump G) := by
  have gb := hG.core_arithmetic_eq_lem_22326 0 fun _ h => generator _ _ h
  have mvpolyPolyDef_574 := hG.core_arithmetic_eq_lem_22326 1 fun _ h => comparison _ _ h (gb.at hG 1)
  have top : ∀ b, (jump G)^[99 ^ 0] b ≤ jump G b := fun b => by
    rw [pow_zero, Function.iterate_one]
  exact ⟨(gb.next hG) _ top, (mvpolyPolyDef_574.next hG) _ top⟩

theorem core_arithmetic_prop_lem_1144 (generator : IsSchemesCurvesEqPred164) (comparison : IsSchemesCurvesEqPred142)
    (val_fld_4574 : IsSchemesCurvesEqPred76) (bound : IsSchemesCurvesEqPred36) (artin_galois_iff_of_mvpoly_poly_lem_72 : IdealPrimeStruct60)
    (wedge : IsSumExistsPred68) (forms : InjStruct16) (points : SchemesCurvesStruct66)
    (value : MvpolyPolyIdealStruct194) (linear_recurrence_eq_lem_118 : IsComputableEqPred2) (core_arithmetic_eq_lem_18332 : IsComputableEqPred30)
    (core_arithmetic_eq_lem_10502 : IsComputableEqPred54) (weak : PolynomialRingsNs264.IsWittSubspaceEqPred4) (core_arithmetic_eq_lem_20108 : PolynomialRingsNs264.MatrixLinearNs1664) :
    IsComputableEqPred8 := by
  obtain ⟨convexMeasureDef_860, -, absDef_436⟩ := core_arithmetic_eq_lem_18332
  obtain ⟨subsetLogPrice, -, core_arithmetic_eq_lem_17954⟩ := core_arithmetic_eq_lem_10502
  have hw := convexMeasureDef_860.jump
  have hs := subsetLogPrice.jump
  obtain ⟨h_step_hyp_22724, h_step_hyp_61648⟩ := core_arithmetic_prop_lem_3038 generator comparison convexMeasureDef_860
  obtain ⟨h_step_hyp_41622, h_step_hyp_870⟩ := core_arithmetic_prop_lem_3038 generator comparison subsetLogPrice
  have lw : PolynomialRingsNs10.CoreArithmeticNs134 PolynomialRingsNs264.coreArithmeticDef_2072 := (absDef_436 _ fun b => by
    simpa [PolynomialRingsNs264.coreArithmeticDef_2072] using convexMeasureDef_860.core_arithmetic_le_lem_926 (i := 0) (by norm_num) b).core_arithmetic_eq_lem_13418.1
  have artin_galois_le_lem_820 : PolynomialRingsNs10.CoreArithmeticNs134 PolynomialRingsNs264.mvpolyPolyDef_176 := (core_arithmetic_eq_lem_17954 _ fun b => by
    simpa [PolynomialRingsNs264.mvpolyPolyDef_176] using subsetLogPrice.core_arithmetic_le_lem_926 (i := 0) (by norm_num) b).weak.core_arithmetic_eq_lem_13418.1
  have f := val_fld_4574 artin_galois_iff_of_mvpoly_poly_lem_72 wedge
  exact ⟨⟨linear_recurrence_eq_lem_118 _ core_arithmetic_eq_lem_20108.1,
      (bound forms points value f _ _ (core_arithmetic_eq_lem_8410 hs) artin_galois_le_lem_820 h_step_hyp_41622 h_step_hyp_870).1 core_arithmetic_eq_lem_20108.2.1⟩,
    linear_recurrence_eq_lem_118 _ weak.1,
    (bound forms points value f _ _ (core_arithmetic_eq_lem_8410 hw) lw h_step_hyp_22724 h_step_hyp_61648).2 weak.2.1⟩

theorem core_arithmetic_prop_of_val_lem_2 (model : IsArtinGaloisEqPred494)
    (trdeg : SchemesCurvesStruct278) (val_fld_500 : SchemesCurvesStruct112)
    (evaluation : MatrixDetInjStruct2) (sumDef_378 : IsMatrixDetSumExistsPred8) (linear_recurrence_eq_lem_118 : IsComputableEqPred2)
    (core_arithmetic_eq_lem_18332 : IsComputableEqPred30) (weak : PolynomialRingsNs264.IsWittSubspaceEqPred4) : IsComputableEqPred66 := by
  obtain ⟨convexMeasureDef_860, -, absDef_436⟩ := core_arithmetic_eq_lem_18332
  have hw := convexMeasureDef_860.jump
  have core_arithmetic_eq_lem_13418 := (absDef_436 _ fun b => by simpa using convexMeasureDef_860.core_arithmetic_le_lem_926 (i := 0) (by norm_num) b).core_arithmetic_eq_lem_13418
  exact ⟨linear_recurrence_eq_lem_118 _ weak.1, model trdeg val_fld_500 evaluation sumDef_378 _ _ (core_arithmetic_eq_lem_8410 hw)
    core_arithmetic_eq_lem_13418.1 core_arithmetic_eq_lem_13418.2.2.2.2.2.2.2.1 core_arithmetic_eq_lem_13418.2.2.1 weak.2.2.2.1⟩

theorem core_arithmetic_prop_lem_3722 (sized : IsSchemesCurvesEqPred42) (absDef_100 : IdealStruct32)
    (rank : SchemesCurvesStruct244) (h_step_hyp_55428 : IdealPrimeStruct46) (dense : ClosedStruct2)
    (parameters : ClosedSumStruct) (core_arithmetic_eq_lem_22130 : IsSchemesCurvesEqPred180)
    (h : IsComputableEqPred8) : IdealFinrankSuppStruct :=
  core_arithmetic_eq_lem_22130 (sized absDef_100 rank h_step_hyp_55428 dense parameters) _ h.1.2

theorem core_arithmetic_prop_lem_844 (core_arithmetic_eq_lem_22130 : IsArtinGaloisEqPred556)
    (h : IsComputableEqPred66) : SchemesCurvesStruct96 :=
  core_arithmetic_eq_lem_22130 _ h.2

end Arithmetic2.V.SchemeSetting
