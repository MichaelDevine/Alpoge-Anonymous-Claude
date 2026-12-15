import Proofs.CoreArithmetic.FlatCoreArithmeticStruct50
import Proofs.MatrixLinear.AllDegreesFormTaylorMvpolyPolyIdealPart2
import Proofs.PolynomialRings.AllDegreesFormPolynomialRingsEqPart4
import Proofs.SchemesCurves.AllDegreesFormDualFinrank4
import Proofs.SchemesCurves.AllDegreesFormLinearCoeffEqMvpoly
import Proofs.WittSubspace.FlatWittSubspaceEq
import Proofs.WittSubspace.FlatInfPlaceLe
import Proofs.WittSubspace.FlatInfPlaceIdeal
import Proofs.WittSubspace.FlatLogExpAbs
import Proofs.PolynomialRings.FlatPolynomialRingsEqPart2
import Proofs.PolynomialRings.FlatPolynomialRingsEq
import Proofs.ArtinGalois.FlatMatrixLinearEq
import Proofs.ArtinGalois.FlatArtinGaloisEq
import Proofs.WittSubspace.FlatWittSubspaceLe

namespace Arithmetic2.Flat
open Arithmetic2.AllDegreesForm

theorem core_arithmetic_prop_lem_3430 : CoreArithmeticStruct50 where
  ring := polynomial_rings_eq_lem_4088
  val_fld_412 := schemes_curves_eq_lem_3926
  conductor := abs_eq_lem_948
  sumDef_50 := mvpoly_poly_exists_lem_64
  element := witt_subspace_eq_lem_2746
  arch := finrank_lt_lem_54
  place := witt_subspace_eq_lem_2618
  derivAbsDef_16 := witt_subspace_ne_zero_lem_102
  val_fld_2136 := polynomial_rings_eq_lem_4170
  values := polynomial_rings_eq_lem_310
  identity := artin_galois_eq_lem_6326
  IsPolynomialRingsExistsPred102 := artin_galois_eq_lem_1682
  formula := witt_subspace_le_lem_328

end Arithmetic2.Flat
