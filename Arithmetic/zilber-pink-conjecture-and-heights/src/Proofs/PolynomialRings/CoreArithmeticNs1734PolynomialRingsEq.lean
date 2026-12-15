import Proofs.MatrixLinear.CoreArithmeticNs1734MatrixLinearNs100
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs2020
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280 MvPolynomial
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] (e : ConvexMeasureNs1330 D C p) {M : ℕ} (N : ℕ) (a a' : CoreArithmeticNs3762.ComplexAnalyticNs64 e.w C e.s M)
  (κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) {A : Type} [CommRing A] (j : e.W →+* A)
def IsPolynomialRingsEqPred1474 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 34)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e _ => IsInjAbsLePred4 e
end PureShimura.CoreArithmeticNs1734
