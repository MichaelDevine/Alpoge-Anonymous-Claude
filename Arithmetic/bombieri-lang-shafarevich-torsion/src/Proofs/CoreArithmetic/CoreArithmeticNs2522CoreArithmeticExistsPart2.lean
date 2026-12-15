import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixSumMatrix

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 WittSubspaceNs424

def IsCoreArithmeticExistsPred146 : Prop := ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, k ≠ 0 → ∃ D A, IsFinrankMatrixLePred2 g M d k D A

def IsCoreArithmeticExistsPred206 : Prop := ∀ (K : AlgClosureLoc10) (X : SchemesCurvesNs602 K) (σ : K →+* ℂ),
  ∃ (U : _) (t : Fin (dim X) → _) (u : _ →+ ArtinGaloisNs1088 X σ), SchemesCurvesStruct78 (U := U) t u

def IsCoreArithmeticLePred62 : Prop := IsCoreArithmeticExistsPred206 ∧
  (PolynomialRingsNs106 → IsAbelianHeightsExistsPred254 ∧ IsCoreArithmeticExistsPred146 ∧ ∀ g d, IsDiscrFinrankComputableExistsPred fun g' d' => g' = g ∧ d' ≤ d) ∧
    (IsComputableExistsPred134 → IsComputableExistsPred90 ∧ (IsDiscrFinrankComputableExistsPred fun _ _ => True) ∧ IsDiscrFinrankMatrixExistsPred2)

end CoreArithmeticNs2522
