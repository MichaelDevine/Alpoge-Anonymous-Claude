import Proofs.CoreArithmetic.WittSubspaceNs82CoreArithmetic1710
import Proofs.WittSubspace.CoreArithmeticNs156Matrix690Part2
import Proofs.WittSubspace.WittSubspaceNs82WittSubspace454
import Proofs.WittSubspace.Arithmetic2DiscrLogAbs
import Proofs.CoreArithmetic.EAbsLe2044

namespace Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82

def coreArithmeticDef_1816 (q t : ℕ) : ℕ := wittSubspaceDef_312 (CoreArithmeticNs156.wittSubspaceDef_768 q) q t

def coreArithmeticDef_2128 (q t : ℕ) : ℕ := CoreArithmeticNs156.wittSubspaceDef_748 q (coreArithmeticDef_1816 q t)

def coreArithmeticDef_1082 (q t : ℕ) : ℕ := CoreArithmeticNs156.mvpolyPolyDef_960 q (coreArithmeticDef_1816 q t)

def polynomialRingsDef_208 (d q t : ℕ) : ℕ := coreArithmeticDef_1710 (CoreArithmeticNs156.wittSubspaceDef_768 q) (CoreArithmeticNs156.wittSubspaceDef_748 q) (CoreArithmeticNs156.mvpolyPolyDef_960 q) d q t

def coreArithmeticDef_2246 (d q t : ℕ) : ℕ :=
  coreArithmeticDef_1474 wittSubspaceDef_410 E.constantZero blockSize (CoreArithmeticNs156.wittSubspaceDef_768 q) (CoreArithmeticNs156.wittSubspaceDef_748 q) (CoreArithmeticNs156.mvpolyPolyDef_960 q) d q t

def coreArithmeticDef_1282 (d q t : ℕ) : ℕ := d + q + coreArithmeticDef_1816 q t

end Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
