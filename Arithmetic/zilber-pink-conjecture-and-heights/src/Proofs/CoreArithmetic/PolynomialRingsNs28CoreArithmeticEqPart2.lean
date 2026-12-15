module
public import Proofs.CoreArithmetic.PolynomialRingsNs28CoreArithmeticEqPart4

@[expose] public section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs28

theorem core_arithmetic_eq_lem_19614 : IsCoreArithmeticEqPred580 := by
  intro k S K L _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  exact ⟨IsNoetherianRing.of_finite S _, integralClosure.isIntegrallyClosedOfFiniteExtension K,
    integralClosure.isFractionRing_of_finite_extension K L⟩

end Arithmetic2.AbelianHeights.PolynomialRingsNs28
