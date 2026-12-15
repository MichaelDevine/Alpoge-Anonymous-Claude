import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790ArtinGaloisNs1190
import Mathlib

namespace ArtinGaloisNs790

open Height
section WittSubspaceNs360
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

variable {k}

def IsNormEqPred2 (z : k) : Prop := ∀ ι : k →+* PadicAlgCl p, ‖ι z‖ = 1

end WittSubspaceNs360

end ArtinGaloisNs790
