import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmetic1816
import Proofs.CoreArithmetic.TowerConstantsCoreArithmetic2322
import Proofs.PolynomialRings.TowerConstantsCardLePred94

namespace Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82

def polynomialRingsDef_356 (d q t : ℕ) : ℕ := (wittSubspaceDef_336 q t ^ 2 + 10) * (d + 1) + coreArithmeticDef_2128 q t + 1

def coreArithmeticDef_658 (B : ℕ → ℕ → ℕ) (d q t : ℕ) : ℕ :=
  artinGaloisDef_10 wittSubspaceDef_410 (CoreArithmeticNs156.wittSubspaceDef_768 q) (coreArithmeticDef_2128 q t) d q t (B (polynomialRingsDef_356 d q t) (blockSize (polynomialRingsDef_208 d q t)))
    ((B (polynomialRingsDef_356 d q t) (blockSize (polynomialRingsDef_208 d q t)) + 1) * blockSize (polynomialRingsDef_208 d q t))

end Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
