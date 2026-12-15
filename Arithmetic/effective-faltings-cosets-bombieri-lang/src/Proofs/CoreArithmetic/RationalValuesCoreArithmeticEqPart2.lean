module
public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing
public import Proofs.ArtinGalois.SchemeSettingMvpolyPoly54
public import Proofs.MatrixLinear.CurvesDefsCombinatoricsGraphNs10
public import Proofs.WittSubspace.Subspace2InfPlaceFinPart3

@[expose] public section

namespace Arithmetic2.Deduction.RationalValues

def IsCoreArithmeticEqPred1436 : Prop := ∀ G : ℕ → ℕ, Arithmetic2.V.SchemeSetting.BombieriLangWith G → MvpolyPolyAbsStruct44

def IsCoreArithmeticEqPred1504 : Prop := Arithmetic2.V.CoreArithmeticNs144.ArtinGaloisStruct72 → PolynomialRingsStruct156

def IsCoreArithmeticEqPred968 : Prop := PolynomialRingsStruct156 → Corollaries.Curves.MatrixLinearStruct164 → Corollaries.Curves.WittSubspaceNs276 →
  Corollaries.Curves.LinIndepSubmoduleBijStruct → IsMatrixMatrixEqPred

def WittSubspaceNs90 : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, Arithmetic2.Roth.Subspace2.IsWittSubspaceLePred118 A → CoreArithmeticNs2126 (A 2 1 0 + A 3 1 0)

end Arithmetic2.Deduction.RationalValues
