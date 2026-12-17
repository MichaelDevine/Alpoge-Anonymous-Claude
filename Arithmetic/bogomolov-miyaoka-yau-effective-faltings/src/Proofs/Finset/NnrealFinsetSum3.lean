import Proofs.Submodule.SubmoduleAlgHomEventuallyDefs
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.aux_sym_141

open Module
open scoped NNReal Classical

theorem aux_lem_16332 : auxDef_4740 := by
  intro G hS hG hD hV hL h_step_41706 L Ω F _ _ _ _ _ _ t hB X b S M hM
  have g := fun i => (hG L Ω F t hB X b).2 S _ hM.toAuxStruct159 i
  refine ⟨hM.toAuxStruct159, fun i => (g i).2.1, fun i => (G.aux_sym_3533 L Ω F t hB b _ _ (g i).1).2.1,
    fun β => (hV L Ω F t hB X b S M hM β).1, fun β => (hV L Ω F t hB X b S M hM β).2, hL L Ω F t hB X b S M hM,
    hM.slope, hM.par, hM.centre, ?_, hD L Ω F t hB X b S M hM⟩
  have h : ∑ i, S.d i = 2 * aux_sym_2928 Ω F - 2 := h_step_41706 L Ω F t hB X b S M hM
  simp only [(hS L S).1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, S.sum_eq_lem_11,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  unfold AuxNs5357.n
  omega

end aux_sym_5167.AuxNs6291.aux_sym_141
