import Proofs.MvPolynomial.MvpolyNnrealCard4
import Proofs.General.Card11
import Proofs.MvPolynomial.MvpolyNnrealCard2

namespace aux_sym_5167.aux_sym_10514.AuxNs302

theorem aux_lem_24148 (h : auxDef_1878) : AuxStruct14.auxDef_789 := by
  intro F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  letI := auxDef_10209 a
  have a1 : 1 ≤ a := hn.trans_le hna
  refine of_card_lem_99 (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn (hna.trans hak)
    (h ι κ φ n s a k hι hκ hφ hn hna hs hak) fun x wf hτ => hF _ (5 * a ^ 2) wf hτ ?_ ?_
  · show Fintype.card (aux_sym_6157 ι κ φ s) ≤ 5 * a ^ 2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  · show n ≤ 5 * a ^ 2
    nlinarith

end aux_sym_5167.aux_sym_10514.AuxNs302
