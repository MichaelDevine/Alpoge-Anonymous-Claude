module
public import Proofs.CoreArithmetic.MatrixLinearNs768WittSubspaceNs958
public import Proofs.CoreArithmetic.MatrixLinearNs2526CoreArithmeticEq
public import Proofs.SchemesCurves.MatrixLinearNs2526MvpolyPolyEq
public import Proofs.ArtinGalois.MatrixLinearNs2526ArtinGalois394
public import Proofs.CoreArithmetic.WittSubspaceNs58CoreArithmeticEq
public import Proofs.WittSubspace.WittSubspaceNs58IdealEq160
public import Proofs.WittSubspace.WittSubspaceNs360LogSuppSum
public import Proofs.MatrixLinear.SystemKernelMatrixLinear1336
public import Proofs.WittSubspace.MatrixLinearNs12PadicNormSum
public import Proofs.MatrixLinear.MatrixLinearNs590NormExists116
public import Proofs.WittSubspace.CombinatoricsGraphNs40WittSubspaceEq
public import Proofs.MatrixLinear.MatrixLinearNs58MatrixLinear332
public import Proofs.CoreArithmetic.CoreArithmeticNs144DerivEqMvpoly
public import Proofs.CombinatoricsGraph.CoreArithmeticNs144CoeffLe42
public import Proofs.CombinatoricsGraph.CoreArithmeticNs144LemmasCoeffLt4
public import Proofs.SchemesCurves.CoreArithmeticNs144SchemesCurvesEq
public import Proofs.WittSubspace.WittSubspaceNs912IdealEqFin
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs708SumLe1244
public import Proofs.WittSubspace.ArtinGaloisNs60InfPlaceFin
public import Proofs.WittSubspace.ArtinGaloisNs60FinPlaceLog
public import Proofs.WittSubspace.WittSubspaceNs1084IdealNormIdeal
public import Proofs.WittSubspace.WittSubspaceNs1084PrimeSpectrumFin
public import Proofs.PolynomialRings.FieldPolynomialRings408
public import Proofs.PolynomialRings.FieldDerivEqMvpoly

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12 Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58 Arithmetic2.V.CoreArithmeticNs144

theorem core_arithmetic_eq_lem_13762 : Arithmetic2.V.MatrixLinearNs768.CoreArithmeticStruct526 where
  dual := MatrixLinearNs2526.core_arithmetic_eq_lem_3742
  core_arithmetic_eq_lem_14346 := MatrixLinearNs2526.mvpoly_poly_eq_lem_608
  ext := MatrixLinearNs2526.artin_galois_eq_lem_1400
  expansion := (schemes_curves_eq_lem_3662 MatrixLinearNs2526.artin_galois_eq_lem_1400).1
  val_fld_1434 := (schemes_curves_eq_lem_3662 MatrixLinearNs2526.artin_galois_eq_lem_1400).2
  IsDisjointAbsPrimeEventuallyPred := prime_spectrum_fin_place_ideal_eq_lem_6
  card_le_lem_860 := prime_abs_eq_lem
  bracket := matrix_linear_eq_lem_3734
  mvpolyPolyDef_368 := matrix_linear_eq_lem_6236 matrix_linear_eq_lem_3734
  short := det_eq_lem_260 matrix_linear_eq_lem_6516 prime_eq_lem_2
  wronskian := MatrixLinearNs2264.detMatrixDef
  simple := core_arithmetic_eq_lem_23980
  IsMatrixLePred24 := val_eq_lem_372
  sum_ne_zero_of_abs_lem := IsNormExistsPred96
  closure := schemes_curves_eq_lem_698
  above := TensorLiouvilleTellNs.IsFinPlaceIdealAbsExistsPred
  rankOne := TensorLiouvilleTellNs.combinatorics_graph_eq_zero_lem_638
  compare := ArtinGaloisNs60.witt_subspace_le_lem_1142
  le := ArtinGaloisNs60.fin_place_eq_lem_34
  sum := WittSubspaceNs1084.witt_subspace_eq_lem_2602
  count := WittSubspaceNs1084.log_eq_lem_46
  etale := polynomial_rings_eq_lem_4634
  tangent := matrix_linear_eq_lem_8642 MatrixLinearNs2526.core_arithmetic_eq_lem_3742 MatrixLinearNs2526.artin_galois_eq_lem_1400

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714
