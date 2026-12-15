module
public import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticEq
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.WittSubspace.CoreArithmeticNs3310InfPlaceFin

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm

theorem core_arithmetic_eq_lem_22280 : IsCoreArithmeticEqPred1236 := fun G hG _ G' hG' =>
  CoreArithmeticNs3310.witt_subspace_eq_lem_1618 G G' (CoreArithmeticNs78.lift (i := 7) ⟨hG, hG'⟩)

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
