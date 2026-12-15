import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticNs1656
import Proofs.CoreArithmetic.CoreArithmeticNs1714CoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1714CoreArithmetic884

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 PolynomialRingsNs14

namespace CoreArithmeticNs1068

private theorem core_arithmetic_eq_lem_12604 {A : ℕ → ℕ} (hA : IsCoreArithmeticEqPred1716 A) {n : ℕ} (hn : 0 < n) : Local2 A^[n] :=
  hA.2.2.1 _ fun _ => hA.1.core_arithmetic_le_lem_2330 (i := 1) hn le_rfl

end CoreArithmeticNs1068

open CoreArithmeticNs1068 in
theorem core_arithmetic_eq_lem_11894 : CoreArithmeticNs1068 := by
  intro A hA G' hG'
  have hG := hA.1
  have ke : IsMvpolyPolySumExistsPred12 A^[99 ^ 1] :=
    CoreArithmeticNs1714.core_arithmetic_prop_lem_884.kernel _ _ (hG.core_arithmetic_le_lem_572 0 fun _ => le_rfl) (core_arithmetic_eq_lem_12604 hA (by positivity)).1.2.2.1
  have coreArithmeticDef_1504 : IsMvpolyPolySumLePred4 A^[99 ^ 2] :=
    CoreArithmeticNs1714.core_arithmetic_prop_lem_884.relative _ _ (hG.core_arithmetic_le_lem_572 1 fun _ => le_rfl) ke
  exact CoreArithmeticNs1714.core_arithmetic_prop_lem_884.push CoreArithmeticNs1714.core_arithmetic_eq_lem_13762.core_arithmetic_eq_lem_14346 CoreArithmeticNs1714.core_arithmetic_eq_lem_13762.expansion _ _
    (hG.core_arithmetic_le_lem_572 2 fun b => (hG.core_arithmetic_le_lem_926 (i := 3) (by norm_num) b).trans (hG' b))
    (core_arithmetic_eq_lem_12604 hA (by positivity)).1.1 (core_arithmetic_eq_lem_12604 hA (by positivity)).2.1 coreArithmeticDef_1504

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
