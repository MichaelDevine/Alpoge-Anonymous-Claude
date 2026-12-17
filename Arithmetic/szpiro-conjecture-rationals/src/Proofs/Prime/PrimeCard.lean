import Proofs.MvPolynomial.MvpolyNnrealCard
import Proofs.General.Card9
import Proofs.MvPolynomial.MvpolyPolyAlgHomNeZero

namespace aux_sym_5167.aux_sym_10514.AuxNs3032

theorem aux_lem_7449 (a : ℕ) (h : aux_sym_9444.auxDef_2544 aux_sym_9444.aux_sym_9927) : @aux_sym_2246 (auxDef_5075 a) := by
  intro d n M
  show ∀ (p : ℕ) [Fact p.Prime], min _ _ < p → _
  rcases le_total (aux_sym_9444.aux_sym_9927 d n M) (aux_sym_5025 d n M) with hle | hle
  · simpa only [AuxNs32.aux_sym_7090, min_eq_left hle] using h d n M
  · simpa only [AuxNs32.aux_sym_7090, min_eq_right hle] using aux_decl_363 d n M

theorem aux_lem_24148 (h : auxDef_1878) : AuxNs258.auxDef_789 := by
  intro hS F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  letI := auxDef_5075 a
  have a1 : 1 ≤ a := hn.trans_le hna
  refine of_card_lem_99 (aux_lem_7449 a hS) (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn (hna.trans hak)
    (h ι κ φ n s a k hι hκ hφ hn hna hs hak) fun x wf hτ => hF _ (5 * a ^ 2) wf hτ ?_ ?_
  · show Fintype.card (aux_sym_6157 ι κ φ s) ≤ 5 * a ^ 2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  · show n ≤ 5 * a ^ 2
    nlinarith

end aux_sym_5167.aux_sym_10514.AuxNs3032
