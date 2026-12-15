import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticNs1656
import Proofs.CoreArithmetic.CoreArithmeticNs1714CoreArithmetic884

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

theorem core_arithmetic_eq_lem_21814 : IsCoreArithmeticEqPred2598 := by
  intro A hA G hG
  obtain ⟨hA₀, -, hloc, -⟩ := hA
  have hI := (hloc A fun _ => le_rfl).1
  refine Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.core_arithmetic_prop_lem_884.transfer A G ⟨hA₀, fun b => ?_⟩ hI.1 hI.2.2.2.2.2.2.1
  have h := hA₀.core_arithmetic_le_lem_926 (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG b)

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
