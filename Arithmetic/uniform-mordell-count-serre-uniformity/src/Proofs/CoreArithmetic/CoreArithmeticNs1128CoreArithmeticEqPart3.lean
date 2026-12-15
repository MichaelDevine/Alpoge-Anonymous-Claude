module
public import Proofs.PolynomialRings.CoreArithmeticNs1128DerivTotDeg
public import Proofs.PolynomialRings.CoreArithmeticNs1128PolynomialRingsNot
public import Proofs.MatrixLinear.CoreArithmeticNs1128PolynomialRingsMvpoly
public import Proofs.WittSubspace.CoreArithmeticNs1128BoundsWittSubspaceMvpoly
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

namespace Corollaries.CoreArithmeticNs1128
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

theorem core_arithmetic_eq_lem_21792 {G G' : ℕ → ℕ} (h : CoreArithmeticNs78 1 G G') :
    ((IsMvpolyPolyInfPlaceNeZeroPred4 G fun g d => G (g + d)) → IsWittSubspaceEqPred96 G') ∧ (IsMvpolyPolyInfPlaceLePred G G → IsWittSubspaceLePred134 G') :=
  discr_log_abs_le_lem_42 core_arithmetic_eq_lem_4820 polynomial_rings_eq_lem_3600 abs_eq_lem_524 deriv_sum_exists_lem G G' h

end Corollaries.CoreArithmeticNs1128
