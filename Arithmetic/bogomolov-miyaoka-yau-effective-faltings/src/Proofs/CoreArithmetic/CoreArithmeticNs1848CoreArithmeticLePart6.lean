import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticNs1656
import Proofs.CoreArithmetic.CoreArithmeticNs1714CoreArithmetic884

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

namespace CoreArithmeticNs1804

theorem core_arithmetic_le_lem_2816 {A : ℕ → ℕ} (hA : CoreArithmeticNs3170 A) (b : ℕ) :
    (jump^[9] A)^[99] b ≤ jump^[10] A b := by
  have h := (hA.abs_le_lem_2052 9).core_arithmetic_le_lem_926 (i := 1) (by norm_num) b
  rw [pow_one] at h
  rwa [Function.iterate_succ_apply' jump 9 A]

end CoreArithmeticNs1804

open CoreArithmeticNs1804 in
theorem core_arithmetic_le_lem_4086 (all : IsCoreArithmeticEqPred1920) : CoreArithmeticNs1804 := by
  intro A hA G' hG'
  have hK : ∀ b, A b ≤ jump^[9] A b := fun b => by
    simpa using hA.1.core_arithmetic_le_lem_2706 0 9 b
  exact Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.core_arithmetic_prop_lem_962.quot (jump^[9] A) G'
    ⟨hA.1.abs_le_lem_2052 9, fun b => (core_arithmetic_le_lem_2816 hA.1 b).trans (hG' b)⟩
    (hA.2.1 _ hK).core_arithmetic_eq_lem_13418.2.2.1 (all A hA _ fun _ => le_rfl).1

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
