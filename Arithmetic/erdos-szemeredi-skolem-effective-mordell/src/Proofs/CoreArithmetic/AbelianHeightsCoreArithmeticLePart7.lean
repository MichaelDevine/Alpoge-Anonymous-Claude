import Proofs.CoreArithmetic.CoreArithmeticNs3868CoreArithmetic1300
import Proofs.CoreArithmetic.CoreArithmeticNs2522ComputableLe28
import Proofs.PolynomialRings.CoreArithmeticNs2522IdealMatrixNorm
import Proofs.CoreArithmetic.CoreArithmeticNs2522WittSubspaceEq

namespace Arithmetic2.AbelianHeights

def IsCoreArithmeticLePred54 : Prop :=
  ∀ g : ℕ, CoreArithmeticNs2522.coreArithmeticDef_644 g 2 (CoreArithmeticNs2522.coreArithmeticDef_1608 g) ≤ CoreArithmeticNs3868.coreArithmeticDef_2796 10 g

def IsCoreArithmeticLePred396 : Prop :=
  ∀ g : ℕ, CoreArithmeticNs2522.polynomialRingsDef_48 g ≤ CoreArithmeticNs3868.coreArithmeticDef_2796 10 g

def IsCoreArithmeticLePred330 : Prop :=
  ∀ g M : ℕ, CoreArithmeticNs2522.coreArithmeticDef_1120 g M ≤ CoreArithmeticNs3868.coreArithmeticDef_2796 10 (g + M)

end Arithmetic2.AbelianHeights
