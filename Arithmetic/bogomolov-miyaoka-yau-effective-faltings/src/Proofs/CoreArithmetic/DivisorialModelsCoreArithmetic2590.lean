import Proofs.CoreArithmetic.DivisorialModelsCoreArithmeticEq
import Proofs.PolynomialRings.DivisorialModelsPolynomialRingsExists
import Proofs.PolynomialRings.DivisorialModelsMvpolyPolySupp
import Proofs.PolynomialRings.DivisorialModelsArtinGalois1596
import Proofs.PolynomialRings.DivisorialModelsCoreArithmetic32
import Proofs.PolynomialRings.DivisorialModelsCoeffIffMvpoly
import Proofs.PolynomialRings.DivisorialModelsMvpolyPolyEq
import Proofs.PolynomialRings.DivisorialModelsPolynomialRingsNs1616
import Proofs.PolynomialRings.DivisorialModelsPolynomialRings76
import Proofs.PolynomialRings.DivisorialModelsPolynomialRingsEqPart2
import Proofs.PolynomialRings.DivisorialModelsPolynomialRingsEqPart3
import Proofs.MatrixLinear.DivisorialModelsMatrixLinearEq
import Proofs.PolynomialRings.DivisorialModelsMvpolyPolyNe
import Proofs.PolynomialRings.DivisorialModelsMvpolyPolyNePart2
import Proofs.PolynomialRings.DivisorialModelsArtinGaloisMem
import Proofs.PolynomialRings.DivisorialModelsArtinGaloisMemPart2
import Proofs.MatrixLinear.DivisorialModelsAbelianHeightsEq
import Proofs.PolynomialRings.DivisorialModelsWittSubspaceEq
import Proofs.WittSubspace.DivisorialModelsWittSubspaceEq
import Proofs.CoreArithmetic.DivisorialModelsWittSubspace740
import Proofs.MatrixLinear.DivisorialModelsValueArtinGaloisEq
import Proofs.PolynomialRings.DivisorialModelsAbelianHeightsEq
import Proofs.PolynomialRings.DivisorialModelsPolynomialRingsEq
import Proofs.AbelianHeights.DivisorialModelsAbelianHeightsEq
import Proofs.AbelianHeights.DivisorialModelsSumMem1616
import Proofs.AbelianHeights.DivisorialModelsPolynomialRings606
import Proofs.PolynomialRings.DivisorialModelsAbelianHeights466
import Proofs.PolynomialRings.DivisorialModelsNeZeroSum
import Proofs.SchemesCurves.SchemeSettingPolynomialRingsMvpoly

namespace Arithmetic2.DivisorialModels
open Arithmetic2.V Arithmetic2.V.EffectiveForm

theorem core_arithmetic_prop_lem_2590 : WittSubspaceNs1034 :=
  ⟨polynomial_rings_eq_lem_6174, polynomial_rings_eq_lem_4522, polynomial_rings_eq_lem_2732, MatrixLinearCompleteNs, core_arithmetic_eq_lem_18366,
    polynomial_rings_eq_lem_5880, polynomial_rings_eq_lem_6558, inj_eq_lem_232, polynomial_rings_eq_lem_3114, polynomial_rings_eq_lem_6784,
    matrix_linear_eq_lem_7576, polynomial_rings_eq_lem_4464, polynomial_rings_eq_lem_5026, polynomial_rings_eq_lem_5062, polynomial_rings_eq_lem_1324,
    polynomial_rings_eq_lem_5284, polynomial_rings_eq_lem_5792, witt_subspace_eq_lem_974, witt_subspace_eq_lem_1180, matrix_linear_eq_lem_5568,
    polynomial_rings_eq_lem_1684, polynomial_rings_eq_lem_1702, abelian_heights_eq_lem_2946, abelian_heights_eq_lem_1954, abelian_heights_eq_lem_1670,
    abelian_heights_eq_lem_3146, polynomial_rings_eq_lem_314⟩

theorem schemes_curves_prop_lem_20 : ExplicitInequalities := core_arithmetic_le_lem_3634 core_arithmetic_prop_lem_2590

theorem core_arithmetic_eq_lem_604 : IsWittSubspaceEqPred666 fun g => ack 17 (g + 5) := by
  intro g P T m k N f p q hf hd hp hq F _ _ y hy
  refine (schemes_curves_prop_lem_20.1.2.1 g P T m k N f p q hf hd hp hq F y hy).imp
    (PolynomialRingsNs264.AbelianHeightsNs390.abelian_heights_prop_lem_178 (core_arithmetic_le_lem_6440 g)) fun h => h.trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (core_arithmetic_le_lem_6440 _))
    (add_nonneg zero_le_one (PolynomialRingsNs264.AbelianHeightsNs390.discr_abs_le_lem_22 F))

theorem core_arithmetic_eq_lem_5686 : LangVojtaWith fun g => ack 17 (g + 5) := by
  intro g P T m f hf hd hi F _ _ y hy
  refine (schemes_curves_prop_lem_20.1.2.2.1 g P T m f hf hd hi F y hy).imp
    (PolynomialRingsNs264.AbelianHeightsNs390.abelian_heights_prop_lem_178 (core_arithmetic_le_lem_6440 g)) fun h => h.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (core_arithmetic_le_lem_6440 _)) (PolynomialRingsNs264.AbelianHeightsNs32.abelian_heights_le_lem_446 P y)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (core_arithmetic_le_lem_6440 _))
      (add_nonneg zero_le_one (PolynomialRingsNs264.AbelianHeightsNs390.discr_abs_le_lem_22 F))

theorem core_arithmetic_eq_lem_21020 : SchemeSetting.BombieriLangWith fun g => ack 17 (g + 5) := by
  intro g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_eq_hyp_6070 F _ _ _ x hx hxb
  refine (schemes_curves_prop_lem_20.1.2.2.2 g k θ V b hb n m T f hθ hg ht hw hf h_eq_hyp_6070 F x hx hxb).imp
    (PolynomialRingsNs264.AbelianHeightsNs390.abelian_heights_prop_lem_178 (core_arithmetic_le_lem_6440 g)) fun h => h.trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (core_arithmetic_le_lem_6440 _))
    (add_nonneg zero_le_one (PolynomialRingsNs264.AbelianHeightsNs390.discr_abs_le_lem_22 F))

theorem core_arithmetic_eq_lem_15902 : SchemeSetting.BombieriLang := SchemeSetting.schemes_curves_eq_lem_2902 _ core_arithmetic_eq_lem_21020

end Arithmetic2.DivisorialModels
