import Proofs.WittSubspace.DWittPrime28
import Proofs.PolynomialRings.Arithmetic2MvpolyPolyCard

namespace Arithmetic2.PolynomialRingsNs1256
open NumberField Polynomial
section
variable {F : Type} [Field F]
variable [NumberField F]
noncomputable def hP_2 (P : MvPolynomial (Fin 2) F) : ℝ := ∑ m ∈ P.support, AbcStatement.ht (P.coeff m)
end

end Arithmetic2.PolynomialRingsNs1256
