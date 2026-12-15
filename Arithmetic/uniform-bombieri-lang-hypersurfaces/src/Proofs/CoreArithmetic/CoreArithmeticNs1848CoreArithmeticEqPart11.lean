import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticNs1656
import Proofs.CoreArithmetic.CoreArithmeticNs1714CoreArithmetic884

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714

theorem core_arithmetic_eq_lem_15848 : IsCoreArithmeticEqPred2960 := by
  intro A hA G' hG
  obtain ⟨h, -, loc, free⟩ := hA
  have l := loc _ fun _ => le_rfl
  have top : ∀ b, (jump^[3] A)^[99 ^ (0 + 1)] b ≤ G' b := fun b => by
    refine ((h.abs_le_lem_2052 3).core_arithmetic_le_lem_926 (by norm_num) b).trans ?_
    have := hG b
    rwa [Function.iterate_succ_apply'] at this
  exact core_arithmetic_prop_lem_962.pole core_arithmetic_prop_lem_884.mono core_arithmetic_eq_lem_13762.ext core_arithmetic_eq_lem_13762.card_le_lem_860 core_arithmetic_prop_lem_884.level _ _ _ _ (core_arithmetic_prop_lem_648 h 0 top)
    l.1.1 l.2.1 (free _ fun _ => le_rfl) (core_arithmetic_eq_lem_6000 core_arithmetic_prop_lem_962 h loc)

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
