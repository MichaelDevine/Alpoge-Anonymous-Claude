import Proofs.PolynomialRings.PolynomialRingsNs1018PolynomialRingsCard
import Proofs.CoreArithmetic.PolynomialRingsNs1018CoreArithmetic1072
import Proofs.PolynomialRings.ConstantTupleMvpolyPolyNe

namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018

theorem prime_abs_lt_lem (a : ℕ) (h : PolynomialRingsNs1992.IsMvpolyPolyPrimeLePred4 PolynomialRingsNs1992.abelianHeightsDef_770) : @ArtinGaloisNs674 (coreArithmeticDef_1072 a) := by
  intro d n M
  show ∀ (p : ℕ) [Fact p.Prime], min _ _ < p → _
  rcases le_total (PolynomialRingsNs1992.abelianHeightsDef_770 d n M) (mvpolyPolyDef_666 d n M) with hle | hle
  · simpa only [PolynomialRingsNs10.measurableDef_6, min_eq_left hle] using h d n M
  · simpa only [PolynomialRingsNs10.measurableDef_6, min_eq_right hle] using IsCoreArithmeticLePred4 d n M

theorem core_arithmetic_eq_lem_18608 (h : CardStruct22) : CoreArithmeticNs128.IsCoreArithmeticEqPred126 := by
  intro hS F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  letI := coreArithmeticDef_1072 a
  have a1 : 1 ≤ a := hn.trans_le hna
  refine polynomial_rings_prop_of_card_lem_38 (prime_abs_lt_lem a hS) (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn (hna.trans hak)
    (h ι κ φ n s a k hι hκ hφ hn hna hs hak) fun x wf hτ => hF _ (5 * a ^ 2) wf hτ ?_ ?_
  · show Fintype.card (CombinatoricsGraphNs618 ι κ φ s) ≤ 5 * a ^ 2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  · show n ≤ 5 * a ^ 2
    nlinarith

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018
