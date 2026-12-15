import Proofs.PolynomialRings.PolynomialRingsNs232MvpolyPolyStruct156Part2
import Proofs.WittSubspace.CoreArithmeticNs156Matrix690Part3

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82 Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

def coreArithmeticDef_2116 (B : ℕ → ℕ) (q n : ℕ) : ℕ :=
  polynomialRingsDef_354 B (wittSubspaceDef_768 q) (wittSubspaceDef_748 q) (wittSubspaceDef_264 q) q n

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232
