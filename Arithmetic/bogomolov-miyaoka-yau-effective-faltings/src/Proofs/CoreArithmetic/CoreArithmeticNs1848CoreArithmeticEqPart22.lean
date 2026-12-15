import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticNs1656
import Proofs.CoreArithmetic.CoreArithmeticNs1714CoreArithmetic884

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

theorem core_arithmetic_eq_lem_2794 : IsCoreArithmeticEqPred1298 := by
  intro A hA G' hG'
  have witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 A := (hA.2.2.1 A fun _ => le_rfl).1.1
  refine Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.core_arithmetic_prop_lem_884.minpoly A G' ⟨hA.1, fun b => ?_⟩ witt_subspace_eq_of_mvpoly_poly_lem_350
  have h := hA.1.core_arithmetic_le_lem_926 (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG' b)

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
