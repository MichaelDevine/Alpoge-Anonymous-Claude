import Proofs.WittSubspace.AllDegreesFormValuesMatrix172Part2
import Proofs.PolynomialRings.CoreArithmeticNs6PolynomialRings530Part2

namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs6
open PlacedTensorLiouville NumberField

def CoreArithmeticNs910 : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : WittSubspaceNs848) (s : MatrixLinearNs1650.CoreArithmeticNs3364)
    (m : ℕ) (J : ℝ),
  E.CoreArithmeticNs2322.MatrixLinearNs104 T s m → IsWittSubspaceLePred48 T → artinGaloisDef_40 (polynomialRingsDef_530 T.n) (polynomialRingsDef_912 T.n m) F ≤ J →
    IsPrimeExistsPred130 F T s m (polynomialRingsDef_912 T.n m) J

end Arithmetic2.AllDegreesForm.CoreArithmeticNs6
