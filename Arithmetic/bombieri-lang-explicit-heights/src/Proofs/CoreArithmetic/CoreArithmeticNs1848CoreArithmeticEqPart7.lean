module
public import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticNs1656
import Proofs.PolynomialRings.HeightTransferArtinGalois3028
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

theorem core_arithmetic_eq_lem_13756 : IsCoreArithmeticEqPred1922 := by
  intro A hA G' hG'
  have h_step_hyp_58940 : CoreArithmeticNs3170 A := hA.1
  have hlift : Lift A G' := ⟨h_step_hyp_58940, fun b => by
    have h := h_step_hyp_58940.core_arithmetic_le_lem_926 (i := 1) (by norm_num) b
    rw [pow_one] at h
    exact h.trans (hG' b)⟩
  exact HeightTransfer.polynomial_rings_eq_lem_4346 A G' hlift (hA.2.2.1 A fun _ => le_rfl).1.1

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
