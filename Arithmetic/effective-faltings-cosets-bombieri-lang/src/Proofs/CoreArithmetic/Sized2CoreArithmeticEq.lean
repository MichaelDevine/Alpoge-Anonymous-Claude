import Proofs.PolynomialRings.Sized2PolynomialRingsCard
import Proofs.CoreArithmetic.Sized2CoreArithmetic2158
import Proofs.PolynomialRings.TowerConstantsCardLePred94

namespace Arithmetic2.ConstantTuple.Sized2

theorem core_arithmetic_eq_lem_18608 (h : CardStruct22) : TowerConstants.IsCoreArithmeticEqPred126 := by
  intro F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  letI := coreArithmeticDef_2158 a
  have a1 : 1 ≤ a := hn.trans_le hna
  refine polynomial_rings_prop_of_card_lem_38 (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn (hna.trans hak)
    (h ι κ φ n s a k hι hκ hφ hn hna hs hak) fun x wf hτ => hF _ (5 * a ^ 2) wf hτ ?_ ?_
  · show Fintype.card (CombinatoricsGraphNs618 ι κ φ s) ≤ 5 * a ^ 2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  · show n ≤ 5 * a ^ 2
    nlinarith

end Arithmetic2.ConstantTuple.Sized2
