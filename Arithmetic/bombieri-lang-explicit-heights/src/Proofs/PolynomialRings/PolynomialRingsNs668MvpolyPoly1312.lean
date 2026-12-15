import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.PolynomialRings.PolynomialRingsNs1856CombinatoricsGraphEq

noncomputable section

namespace Arithmetic2.Hyperbolic.PolynomialRingsNs668

open PolynomialRingsNs1856

variable {N R : ℕ}

def mvpolyPolyDef_1312 (y : Space2 N) (l : Fin N) : Space2 N :=
  fun k => (if l = k then 1 else 0) - y l * star (y k) / (matrixNormSumDef y : ℂ)

def mvpolyPolyIdealDef (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (y : Space2 N) : ℝ :=
  (∑ l, convexMeasureDef_116 (mvpolyPolyMatrixDef_26 c y) fun i => mvpolyPolyDef_1312 y l ⬝ᵥ fun k => MvPolynomial.eval y (σ i k)) / matrixNormSumDef y

end Arithmetic2.Hyperbolic.PolynomialRingsNs668
