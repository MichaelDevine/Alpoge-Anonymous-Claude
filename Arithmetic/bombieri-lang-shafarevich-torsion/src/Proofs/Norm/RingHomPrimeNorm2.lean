import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Norm.RingHomPrimeNorm
import Mathlib

namespace AuxNs1944

open Height
section AuxNs2209
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

variable {k}

def ringHomNormDef (z : k) : Prop := ∀ ι : k →+* PadicAlgCl p, ‖ι z‖ = 1

end AuxNs2209

end AuxNs1944
