import Proofs.CoreArithmetic.PolyCoreArithmeticStruct168
import Proofs.ArtinGalois.ArtinGaloisEqPart2
import Proofs.SchemesCurves.CoreArithmetic680
import Proofs.CoreArithmetic.CoreArithmeticEqPart7
import Proofs.CoreArithmetic.MatrixLinearNs1754MvpolyPolyAbs
import Proofs.CoreArithmetic.AbelianSettingComputableEq
import Proofs.CoreArithmetic.DetEq278
import Proofs.CoreArithmetic.TorsionPointsCoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1056CoreArithmeticEq
import Proofs.SchemesCurves.NeronSchemesCurvesInj
set_option autoImplicit false

namespace CanonicalHeights.Poly
open Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1780

theorem core_arithmetic_eq_of_matrix_lem_476 : P.CoreArithmeticNs3534.ConvexMeasureNs412 := ⟨(artinGaloisDef_40 · 0), _, _, core_arithmetic_eq_lem_13626, fun g => ⟨witt_subspace_le_lem_176 g 0,
  (((by decide : Even 8).mul_right _).mul_right _), Dvd.intro_left _ rfl,
  (Nat.add_le_add_right (Nat.le_add_left _ _) 1).trans (core_arithmetic_le_lem_3178 g 0 0)⟩⟩

theorem core_arithmetic_prop_lem_1676 : CoreArithmeticStruct168 where
  val_fld_2822 := Arithmetic2.AbelianHeights.Dual.core_arithmetic_exists_lem_924
  val_fld_1254 := core_arithmetic_eq_lem_548
  val_fld_688 := core_arithmetic_eq_lem_14966
  val_fld_6234 := Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1780.abelian_heights_eq_lem_24
  val_fld_1834 := core_arithmetic_eq_lem_7342
  val_fld_3322 := core_arithmetic_eq_lem_4494
  val_fld_3762 := core_arithmetic_eq_lem_7788
  val_fld_4194 := core_arithmetic_eq_lem_8050
  val_fld_5148 := Arithmetic2.AbelianHeights.Dual.artin_galois_eq_lem_8016
  val_fld_2230 := Arithmetic2.AbelianHeights.Dual.core_arithmetic_eq_lem_8322
  val_fld_5254 := core_arithmetic_eq_lem_21558
  val_fld_6490 := combinatoricsGraphDef_658
  val_fld_4890 := Arithmetic2.AbelianHeights.Dual.schemes_curves_eq_lem_298
  val_fld_2204 := Arithmetic2.AbelianHeights.Neron.schemes_curves_eq_lem_962
  val_fld_1478 := core_arithmetic_eq_lem_5326
  val_fld_6102 := Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1056.core_arithmetic_eq_lem_5076
  val_fld_2284 := TorsionPoints.core_arithmetic_eq_lem_15992
  val_fld_450 := TorsionPoints.core_arithmetic_eq_lem_8436
  val_fld_3734 := TorsionPoints.core_arithmetic_eq_lem_8984
  val_fld_4906 := TorsionPoints.core_arithmetic_eq_lem_11032
  val_fld_2508 := TorsionPoints.core_arithmetic_eq_lem_9376
  val_fld_6584 := TorsionPoints.core_arithmetic_eq_lem_13582
  primeDef_116 := core_arithmetic_eq_of_matrix_lem_476
  val_fld_6098 := CanonicalHeights.P.artin_galois_eq_lem_5610 CoreArithmeticNs1970.det_eq_lem_278 core_arithmetic_eq_lem_7388 core_arithmetic_eq_lem_14032 core_arithmetic_eq_lem_10914 core_arithmetic_eq_lem_6272 core_arithmetic_eq_lem_2066

theorem core_arithmetic_eq_lem_20706 : LangSilverman := abs_lt_lem_188 (core_arithmetic_prop_lem_3652 core_arithmetic_prop_lem_1676 TorsionPoints.galois_finrank_exists_lem_2)
theorem core_arithmetic_eq_lem_16726 : IsAbsNeZeroPred34 := core_arithmetic_eq_lem_21760 (core_arithmetic_prop_lem_3652 core_arithmetic_prop_lem_1676 TorsionPoints.galois_finrank_exists_lem_2)
theorem abelian_heights_eq_lem_3072 : HeightGap := core_arithmetic_eq_lem_13612 (core_arithmetic_prop_lem_3652 core_arithmetic_prop_lem_1676 TorsionPoints.galois_finrank_exists_lem_2)
theorem core_arithmetic_eq_lem_88 : IsLinIndepNeZeroPred := core_arithmetic_eq_lem_16044 (core_arithmetic_prop_lem_3652 core_arithmetic_prop_lem_1676 TorsionPoints.galois_finrank_exists_lem_2)
theorem IsCombinatoricsGraphIffPred16 : CMFieldProperties := ⟨fun K _ A m c P => ⟨(matrix_linear_eq_lem_4018 (core_arithmetic_prop_lem_3652 core_arithmetic_prop_lem_1676 TorsionPoints.galois_finrank_exists_lem_2) K A m c).1 P,
  (matrix_linear_eq_lem_4018 (core_arithmetic_prop_lem_3652 core_arithmetic_prop_lem_1676 TorsionPoints.galois_finrank_exists_lem_2) K A m c).2.2 P⟩, P.coreArithmeticDef_680 Arithmetic2.AbelianHeights.core_arithmetic_eq_lem_11580 core_arithmetic_eq_lem_16520⟩
theorem core_arithmetic_eq_lem_9868 : IsLogHeightFinrankNcardExistsPred :=
  P.core_arithmetic_eq_lem_62 AbelianSetting.IsCombinatoricsGraphIffPred16 ⟨_, ((AbelianSetting.core_arithmetic_eq_lem_14858.2 _ _).1 MatrixLinearNs1754.core_arithmetic_eq_lem_6056).2.2.1⟩

end CanonicalHeights.Poly
