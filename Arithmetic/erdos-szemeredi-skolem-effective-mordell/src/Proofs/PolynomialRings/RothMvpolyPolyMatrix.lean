module
public import Proofs.PolynomialRings.RothPolynomialRings1134

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open MvPolynomial

def mvpolyPolyMatrixDef_76 (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) F

end Arithmetic2.Roth
