module

public import Proofs.WittSubspace.HeightsSumLe1066Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart7

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)
@[reducible] def matrixLinearDef_14 : ConvexMeasureNs1562 R where
  X := S.X
  convex_measure_eq_lem_3814 g x y := Subtype.ext (S.convex_measure_eq_lem_6466 g x.1 y.1)
  prop_fld_2298 g t x := Subtype.ext (S.convex_measure_eq_lem_7084 g t x.1)
  convex_measure_eq_lem_3466 g x y := S.convex_measure_eq_lem_7086 g x.1 y.1
  D := S.D
  convex_measure_eq_zero_lem_348 := S.convex_measure_eq_zero_lem_348
  convex_measure_eq_lem_1554 := S.convex_measure_eq_lem_1554
  convex_measure_le_lem_400 := S.convex_measure_le_lem_400
  convex_measure_eq_lem_3980 := S.convex_measure_eq_lem_3980
  bdd := S.core_arithmetic_eq_lem_244
  clip := S.convex_measure_le_lem_8
  prop_fld_444 a x := S.convex_measure_mem_lem_234 a x.1 x.2
  convex_measure_le_lem_470 := S.convex_measure_le_lem_470
  convex_measure_le_lem_1958 := S.convex_measure_le_lem_1958
  tendsto_eq_lem_298 := S.tendsto_eq_lem_298
  bdd_smul _ t _ h := ConvexMeasureCalculusNs.smul h t
  κ := S.κ
  val_fld_4552 := S.val_fld_4552
  K := S.K
  convex_measure_eq_lem_1290 := S.convex_measure_eq_lem_1290
  convex_measure_eq_lem_2208 := S.convex_measure_eq_lem_2208
  convex_measure_eq_lem_6206 := S.convex_measure_eq_lem_6206
  convex_measure_eq_lem_920 := S.convex_measure_eq_lem_920
  convex_measure_eq_lem_7280 := S.convex_measure_eq_lem_7280
  convex_measure_le_lem_1230 := S.convex_measure_le_lem_1230
  B 𝔭 := (S.norm_iff_lem 𝔭).B
  ν 𝔭 := (S.norm_iff_lem 𝔭).ν
  convexMeasureDef_398 𝔭 := (S.norm_iff_lem 𝔭).convexMeasureDef_398
  prop_fld_1510 _ g x h := (S.witt_subspace_eq_of_mvpoly_poly_lem_350 h).prop_fld_1510 g x
  prop_fld_1490 _ x y h := (S.witt_subspace_eq_of_mvpoly_poly_lem_350 h).prop_fld_1490 x y
  prop_fld_1890 _ x h := (S.witt_subspace_eq_of_mvpoly_poly_lem_350 h).prop_fld_1890 x
  abs_le_lem_368 _ x h := (S.witt_subspace_eq_of_mvpoly_poly_lem_350 h).abs_le_lem_368 x
  core_arithmetic_eq_zero_lem_512 _ x h := (S.witt_subspace_eq_of_mvpoly_poly_lem_350 h).core_arithmetic_eq_zero_lem_512 x
  convex_measure_eq_lem_1024 _ t x p h := (S.witt_subspace_eq_of_mvpoly_poly_lem_350 h).convex_measure_eq_lem_1024 t x p
  prop_fld_1394 _ g x p h := (S.witt_subspace_eq_of_mvpoly_poly_lem_350 h).prop_fld_1394 g x p
  core_arithmetic_le_lem_1526 _ x y p q h := (S.witt_subspace_eq_of_mvpoly_poly_lem_350 h).core_arithmetic_le_lem_1526 x y p q
  core_arithmetic_le_lem_6208 _ x z h := (S.witt_subspace_eq_of_mvpoly_poly_lem_350 h).core_arithmetic_le_lem_6208 x z
  prop_fld_1284 _ x p h := (S.witt_subspace_eq_of_mvpoly_poly_lem_350 h).prop_fld_1284 x p
  col := S.sum_le_lem_1066
  prod_le_of_prime_lem := S.prod_le_of_prime_lem
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
