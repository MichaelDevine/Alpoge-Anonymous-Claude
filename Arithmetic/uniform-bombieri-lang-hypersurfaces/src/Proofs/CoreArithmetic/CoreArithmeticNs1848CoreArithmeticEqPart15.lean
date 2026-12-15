import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticNs1656
import Proofs.CoreArithmetic.CoreArithmeticNs1714CoreArithmetic884

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

theorem core_arithmetic_eq_lem_7938 : IsCoreArithmeticEqPred2946 := by
  intro A hA G hG h_step_hyp_55074 G' hG'
  have loc : Local2 G := hA.2.2.1 G hG
  have level := CoreArithmeticNs1714.core_arithmetic_prop_lem_962.level G (jump G) ⟨h_step_hyp_55074, fun _ => le_rfl⟩ loc.2.2.1 loc.2.2.2.1
  exact CoreArithmeticNs1714.core_arithmetic_prop_lem_962.adjoin G (jump G) G' ⟨h_step_hyp_55074.jump, hG'⟩ level

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
