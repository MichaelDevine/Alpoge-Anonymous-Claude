module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisInfPart2
public import Proofs.CoreArithmetic.CurveReductionMonoPart2
public import Proofs.CoreArithmetic.WittSubspaceNs32WittSubspaceEq

@[expose] public section

namespace Arithmetic2.CurveReduction

theorem core_arithmetic_eq_lem_8630 : CoreArithmeticStruct80 :=
  ⟨WittSubspaceNs32.core_arithmetic_eq_lem_16734, WittSubspaceNs32.core_arithmetic_eq_lem_10714, WittSubspaceNs32.core_arithmetic_eq_lem_24634, WittSubspaceNs32.card_le_lem_24, WittSubspaceNs32.core_arithmetic_eq_lem_13886, WittSubspaceNs32.core_arithmetic_eq_lem_2168,
    WittSubspaceNs32.core_arithmetic_eq_lem_22736⟩

theorem core_arithmetic_eq_lem_20370 (h : IsMvpolyPolyInfPlaceExistsPred2) : IsPolynomialRingsExistsPred362 :=
  core_arithmetic_eq_lem_314 (artin_galois_exists_lem_544 h core_arithmetic_eq_lem_8630)

end Arithmetic2.CurveReduction
