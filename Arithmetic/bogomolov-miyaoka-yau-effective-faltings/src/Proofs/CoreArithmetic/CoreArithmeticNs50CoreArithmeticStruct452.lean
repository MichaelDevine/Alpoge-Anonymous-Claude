import Proofs.MatrixLinear.CoreArithmeticNs50MatrixLinearStruct152
import Proofs.CoreArithmetic.CoreArithmeticNs50WittSubspaceMem

namespace Arithmetic2.CoreArithmeticNs50

structure CoreArithmeticStruct452 : Prop

structure CoreArithmeticStruct264 : Prop extends CoreArithmeticStruct452 where
  IsAbsExistsPred204 : CoreArithmeticNs50.ConvexMeasureNs280

structure CoreArithmeticStruct272 : Prop extends CoreArithmeticStruct264 where
  sum_le_lem_252 : CoreArithmeticNs50.IsTendstoNeZeroPred4

structure CoreArithmeticStruct428 : Prop extends CoreArithmeticStruct272 where
  val_fld_6454 : CoreArithmeticNs50.PolynomialRingsStruct176

structure CoreArithmeticStruct178 : Prop extends CoreArithmeticStruct428 where
  schemesCurvesDef_318 : CoreArithmeticNs50.LinIndepStruct

structure CoreArithmeticStruct242 : Prop extends CoreArithmeticStruct178 where
  absDef_38 : CoreArithmeticNs50.IsDerivCoeffDegIffPred

structure CoreArithmeticStruct328 : Prop extends CoreArithmeticStruct242 where
  MatrixLinearNs2798 : CoreArithmeticNs50.CoreArithmeticNs48

structure CoreArithmeticStruct314 : Prop extends CoreArithmeticStruct328 where
  basic : CoreArithmeticNs50.MatrixLinearNs116

structure CoreArithmeticStruct204 : Prop extends CoreArithmeticStruct314 where
  closure : CoreArithmeticNs50.ArtinGaloisNs8

structure CoreArithmeticStruct112 : Prop extends CoreArithmeticStruct204 where
  frame : CoreArithmeticNs50.Frame

structure CoreArithmeticStruct514 : Prop extends CoreArithmeticStruct112 where
  lattice : CoreArithmeticNs50.CombinatoricsGraphNs40

structure DerivStruct26 : Prop extends CoreArithmeticStruct514 where
  derive : CoreArithmeticNs50.IsDerivSumExistsPred4

structure CoreArithmeticStruct354 : Prop extends DerivStruct26 where
  val_fld_5898 : CoreArithmeticNs50.IsValIffPred6

structure CoreArithmeticStruct376 : Prop extends CoreArithmeticStruct354 where
  val_fld_2490 : CoreArithmeticNs50.IsMatrixLinearExistsPred420

structure CoreArithmeticStruct20 : Prop extends CoreArithmeticStruct376 where
  locality : CoreArithmeticNs50.IsMatrixLinearLePred18

structure CoreArithmeticStruct462 : Prop extends CoreArithmeticStruct20 where
  connected : CoreArithmeticNs50.IsMvpolyPolyAbsNeZeroPred

structure CoreArithmeticStruct382 : Prop extends CoreArithmeticStruct462 where
  sections : CoreArithmeticNs50.IsWeightedHomogPrimeTotDegExistsPred

structure CoreArithmeticStruct338 : Prop extends CoreArithmeticStruct382 where
  val_fld_1770 : CoreArithmeticNs50.IsSchemesCurvesLePred42

structure CoreArithmeticStruct450 : Prop extends CoreArithmeticStruct338 where
  exact : CoreArithmeticNs50.PolynomialRingsNs34

structure CoreArithmeticStruct182 : Prop extends CoreArithmeticStruct450 where
  lift : CoreArithmeticNs50.Lift

structure CoreArithmeticStruct200 : Prop extends CoreArithmeticStruct182 where
  finite : CoreArithmeticNs50.IsArtinGaloisPropPred

structure CoreArithmeticStruct162 : Prop extends CoreArithmeticStruct200 where
  combinatorics_graph_eq_lem_462 : CoreArithmeticNs50.CoreArithmeticEvalNs

structure CoreArithmeticStruct142 : Prop extends CoreArithmeticStruct162 where
  join : CoreArithmeticNs50.CoreArithmeticNs202

structure CoreArithmeticStruct72 : Prop extends CoreArithmeticStruct142 where
  val_fld_4948 : CoreArithmeticNs50.CoreArithmeticNs2408

structure CoreArithmeticStruct258 : Prop extends CoreArithmeticStruct72 where
  contract : CoreArithmeticNs50.MatrixLinearFieldNs2

structure CoreArithmeticStruct386 : Prop extends CoreArithmeticStruct258 where
  poly_exists_lem_16 : CoreArithmeticNs50.ArtinGaloisStruct368

structure CoreArithmeticStruct14 : Prop extends CoreArithmeticStruct386 where
  CombinatoricsGraphNs350 : CoreArithmeticNs50.Plane

structure CoreArithmeticStruct40 : Prop extends CoreArithmeticStruct14 where
  artin_galois_iff_of_mvpoly_poly_lem_72 : CoreArithmeticNs50.WittSubspaceNs1084

structure CoreArithmeticStruct262 : Prop extends CoreArithmeticStruct40 where
  log_eventually_lem_8 : CoreArithmeticNs50.CoreArithmeticNs2236

structure CoreArithmeticStruct278 : Prop extends CoreArithmeticStruct262 where
  generate : CoreArithmeticNs50.Generate

structure CoreArithmeticStruct164 : Prop extends CoreArithmeticStruct278 where
  matrix_linear_eq_lem_9562 : CoreArithmeticNs50.CombinatoricsGraphNs148

structure CoreArithmeticStruct276 : Prop extends CoreArithmeticStruct164 where
  canonical : CoreArithmeticNs50.AbelianHeightsNs4

structure CoreArithmeticStruct414 : Prop extends CoreArithmeticStruct276 where
  val_fld_6042 : CoreArithmeticNs50.IsMatrixLinearNeZeroPred68

structure CoreArithmeticStruct122 : Prop extends CoreArithmeticStruct414 where
  core_arithmetic_eq_lem_6388 : CoreArithmeticNs50.PolynomialRingsStruct268

end Arithmetic2.CoreArithmeticNs50
