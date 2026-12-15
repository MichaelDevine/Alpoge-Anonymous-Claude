module
public import Proofs.PolynomialRings.RelativeFormPolynomialRingsEqPart5
public import Proofs.ArtinGalois.RelativeFormPushArtinGaloisExists
public import Proofs.PolynomialRings.RelativeFormPolynomialRingsExists
public import Proofs.SchemesCurves.RelativeFormConvexMeasureNonempty
public import Proofs.ArtinGalois.RelativeFormMatroidDisjointNcard
public import Proofs.ArtinGalois.RelativeFormArtinGalois118
public import Proofs.CoreArithmetic.RelativeFormFinrankCoeffNat
public import Proofs.ArtinGalois.RelativeFormArtinGaloisLePart2
public import Proofs.ArtinGalois.RelativeFormArtinGaloisLe
public import Proofs.PolynomialRings.RelativeFormPolynomialRingsEqPart3
public import Proofs.PolynomialRings.RelativeFormPolynomialRingsEqPart2
public import Proofs.PolynomialRings.RelativeFormPolynomialRingsEqPart7
public import Proofs.SchemesCurves.RelativeFormDetCardLe
public import Proofs.ArtinGalois.RelativeFormInjEq8
public import Proofs.ArtinGalois.RelativeFormArtinGaloisEqPart5
public import Proofs.ArtinGalois.RelativeFormCoreArithmetic2166
public import Proofs.MatrixLinear.RelativeFormSumEq604
public import Proofs.CombinatoricsGraph.RelativeFormCombinatoricsGraphCoeff
public import Proofs.PolynomialRings.RelativeFormMatrixLinearEq
public import Proofs.PolynomialRings.RelativeFormCoreArithmeticLe
public import Proofs.ArtinGalois.RelativeFormArtinGaloisEqPart3
public import Proofs.ArtinGalois.RelativeFormArtinGaloisEq
public import Proofs.PolynomialRings.RelativeFormPolynomialRings1144
public import Proofs.CoreArithmetic.RelativeFormMatrixLinearLe
public import Proofs.ArtinGalois.RelativeFormArtinGalois686
public import Proofs.ArtinGalois.RelativeFormCoreArithmeticEq
public import Proofs.SchemesCurves.RelativeFormCoeffEqMvpoly
public import Proofs.MatrixLinear.RelativeFormMatrixLinearEq
public import Proofs.MatrixLinear.RelativeFormFinrankEq332

@[expose] public section

namespace Arithmetic2.AbelianHeights.RelativeForm

theorem core_arithmetic_prop_lem_2590 : WittSubspaceNs1034 where
  core_arithmetic_eq_lem_10118 := polynomial_rings_eq_lem_828
  val_fld_5216 := artin_galois_eq_lem_8324
  val_fld_3688 := polynomial_rings_eq_lem_4898
  val_fld_500 := schemes_curves_eq_lem_3662
  exchange := artin_galois_eq_lem_4942
  decomposition := artin_galois_eq_lem_8026
  inertia := core_arithmetic_mem_lem_1288
  primeSpectrumDef_12 := artin_galois_eq_lem_8856
  val_fld_2354 := artin_galois_eq_lem_3366
  val_fld_4320 := polynomial_rings_eq_lem_1992
  val_fld_3114 := polynomial_rings_eq_lem_2006
  val_fld_566 := polynomial_rings_eq_lem_3796
  core_arithmetic_eq_lem_6184 := artin_galois_eq_lem_6774
  mvpolyPolyAbsDef_88 := artin_galois_eq_lem_588
  invariant := artin_galois_eq_lem_10538
  val_fld_6366 := sum_exists_lem_18
  val_fld_2758 := matrix_linear_eq_lem_4454
  val_fld_1020 := combinatorics_graph_eq_lem_2622
  val_fld_2858 := sum_eq_lem_66
  val_fld_5130 := polynomial_rings_eq_lem_7256
  val_fld_4768 := artin_galois_eq_lem_5148
  val_fld_3198 := artin_galois_eq_lem_4006
  wittDef_108 := polynomial_rings_eq_lem_2738
  val_fld_5546 := core_arithmetic_eq_lem_10820
  tangent := artin_galois_prop_lem_2020
  core_arithmetic_eq_lem_18102 := core_arithmetic_eq_lem_3342
  coreArithmeticDef_1506 := schemes_curves_eq_lem_2944
  finrankLogDef_6 := matrix_linear_ne_zero_lem_100
  val_fld_3062 := matrix_linear_prop_lem_1152

theorem artin_galois_eq_lem_1024 (k : CoreArithmeticStruct526) : IsArtinGaloisEqPred266 := core_arithmetic_prop_lem_2590.sum_ne_zero_of_abs_lem k

end Arithmetic2.AbelianHeights.RelativeForm
