module
public import Proofs.General.AuxLemmas232
public import Proofs.MvPolynomial.MvpolyPolyLocalizationLt
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe46

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037

theorem aux_lem_14105 (size : auxDef_10315) : auxDef_6528 := by
  intro G hG hC G' hG'
  have h3 : aux_sym_8606 (aux_sym_1727^[3] G) := hG.aux_sym_9103 3
  have h4 : aux_sym_8606 (aux_sym_1727^[4] G) := hG.aux_sym_9103 4
  have aux_sym_6647 : aux_sym_8946.AuxNs4891 (aux_sym_1727^[4] G) := by
    refine aux_sym_8946.aux_lem_6249 _ _ ⟨h3, fun b => ?_⟩ (size G hG hC _ fun _ => le_rfl)
    have := h3.aux_sym_1554 (i := 1) (by norm_num) b
    rw [pow_one, ← Function.iterate_succ_apply' aux_sym_1727] at this
    exact this
  refine aux_sym_8946.aux_lem_6767 _ _ ⟨h4, fun b => ?_⟩ aux_sym_6647
  have := h4.aux_sym_1554 (i := 1) (by norm_num) b
  rw [pow_one, ← Function.iterate_succ_apply' aux_sym_1727] at this
  exact this.trans ((hG.aux_sym_4452 5 3 b).trans (hG' b))

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
