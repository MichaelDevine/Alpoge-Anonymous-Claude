module
public import Proofs.CoreArithmetic.SchemeSettingCoreArithmeticEqPart3
public import Proofs.WittSubspace.SchemeSettingExpNormLe
public import Proofs.WittSubspace.SchemeSettingCombinatoricsGraphLe
public import Proofs.SchemesCurves.SchemeSettingWittSubspaceMvpoly
public import Proofs.CoreArithmetic.SchemeSettingCoreArithmetic1516
public import Proofs.ArtinGalois.SchemeSettingArtinGaloisEqPart2
public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesMem
public import Proofs.SchemesCurves.SchemeSettingMatrixDetSum
public import Proofs.MatrixLinear.SchemeSettingSchemesCurvesEq
public import Proofs.SchemesCurves.SchemeSettingMatrixLinearEq
public import Proofs.SchemesCurves.SchemeSettingMvpolyPolyMvpoly
public import Proofs.SchemesCurves.SchemeSettingMatrixLinearEqPart2
public import Proofs.ArtinGalois.SchemeSettingArtinGaloisEq
public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesEqPart10
public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesEqPart9
public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesEq
public import Proofs.ArtinGalois.SchemeSettingArtinGaloisMem
public import Proofs.MatrixLinear.SchemeSettingIdealSubset4
public import Proofs.SchemesCurves.SchemeSettingSchemesCurves196
public import Proofs.SchemesCurves.SchemeSettingIdealEq2
public import Proofs.CoreArithmetic.EffectiveFormComputableEq994
public import Proofs.SchemesCurves.SchemeSettingPolynomialRingsEq
public import Proofs.AbelianHeights.SchemeSettingWittSubspaceMvpoly
public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesScheme
public import Proofs.SchemesCurves.SchemeSettingIdealEq380
public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesEqPart2
public import Proofs.SchemesCurves.SchemeSettingSumEq2276

@[expose] public section

namespace Arithmetic2.V.SchemeSetting
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

theorem core_arithmetic_prop_lem_1382 {G : ℕ → ℕ} (h₀ : CoreArithmeticNs3170 G) (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs3494 G PolynomialRingsNs10.CoreArithmeticNs134) :
    (PolynomialRingsNs858.IsPolynomialRingsEqPred1520 (jump^[3] G) → IsSchemesCurvesEqPred344 (jump (jump^[3] G))) ∧
      (PolynomialRingsNs858.IsPolynomialRingsEqPred308 (jump^[3] G) → IsSchemesCurvesEqPred120 (jump (jump^[3] G))) := by
  have top := witt_subspace_eq_of_mvpoly_poly_lem_350 _ (h₀.core_arithmetic_le_lem_2706 0 3)
  have three : jump^[0 + 3] G = jump (jump^[2] G) := Function.iterate_succ_apply' jump 2 G
  have both := core_arithmetic_prop_lem_3038 witt_subspace_eq_lem_220 witt_subspace_eq_lem_130 (h₀.abs_le_lem_2052 2)
  rw [← three] at both
  exact schemes_curves_eq_lem_3770 matrix_linear_eq_lem_948 (schemes_curves_eq_lem_1810 schemes_curves_eq_lem_50)
    (schemes_curves_eq_lem_800 (core_arithmetic_eq_lem_2256 artin_galois_ne_zero_lem_884 schemes_curves_eq_lem_4010) schemes_curves_eq_lem_3082
      (schemes_curves_eq_lem_960 (schemes_curves_eq_lem_802 schemes_curves_eq_lem_2868
        schemes_curves_eq_lem_362 matrix_det_sum_eq_lem_20)))
    _ _ (core_arithmetic_eq_lem_8410 (h₀.abs_le_lem_2052 3)) top both.1 both.2

theorem core_arithmetic_eq_lem_24568 (w : IsComputableEqPred30) (e : IsComputableEqPred54) (h : PolynomialRingsNs858.ExplicitInequalities) : IsComputableEqPred112 := by
  have a := core_arithmetic_prop_lem_1382 w.1 fun _ h => (w.2.2 _ h).core_arithmetic_eq_lem_13418.1
  have b := core_arithmetic_prop_lem_1382 e.1 fun _ h => (e.2.2 _ h).weak.core_arithmetic_eq_lem_13418.1
  unfold PolynomialRingsNs858.ExplicitInequalities PolynomialRingsNs858.polynomialRingsDef_126 PolynomialRingsNs858.mvpolyPolyDef_968 at h
  unfold IsComputableEqPred112 schemesCurvesDef_790 mvpolyPolyIdealDef_190 PolynomialRingsNs858.polynomialRingsDef_126 PolynomialRingsNs858.mvpolyPolyDef_968
  exact ⟨⟨linear_recurrence_eq_lem_118 _ h.2.1, b.1 h.2.2.1⟩, linear_recurrence_eq_lem_118 _ h.1.1, a.2 h.1.2.2.1⟩

theorem core_arithmetic_eq_lem_19236 (h : IsComputableEqPred112) : IdealFinrankSuppStruct :=
  abelian_heights_eq_lem_514 (schemes_curves_eq_lem_4048 (schemes_curves_eq_lem_2280 artin_galois_eq_lem_9918
    schemes_curves_eq_lem_1646 schemes_curves_eq_lem_3636 schemes_curves_eq_lem_320 schemes_curves_eq_lem_50 artin_galois_eq_lem_4658
    matrix_linear_eq_lem_1524) schemes_curves_eq_lem_3636 schemes_curves_eq_lem_4010 schemes_curves_eq_lem_3082
    schemes_curves_eq_lem_362) _ h.1.2

end Arithmetic2.V.SchemeSetting
