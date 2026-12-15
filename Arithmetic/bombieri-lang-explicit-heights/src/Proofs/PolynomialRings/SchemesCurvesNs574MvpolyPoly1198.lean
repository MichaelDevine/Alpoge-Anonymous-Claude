import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart3

namespace Arithmetic2.Hyperbolic.SchemesCurvesNs574

open MvPolynomial

variable {k F : Type} [Field k] [CommRing F] [Algebra k F] {N : ℕ}

noncomputable def mvpolyPolyDef_1198 (φ : MvPolynomial (Fin N) k →ₐ[k] F) (g : MvPolynomial (Fin N) k) :
    Fin N → F :=
  fun i => φ (pderiv i g)

end Arithmetic2.Hyperbolic.SchemesCurvesNs574
