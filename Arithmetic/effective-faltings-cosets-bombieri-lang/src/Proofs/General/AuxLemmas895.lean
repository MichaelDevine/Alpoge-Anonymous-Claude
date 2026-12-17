module
public import Proofs.General.AuxLemmas232
public import Proofs.MvPolynomial.MvpolyFinsetCard12
public import Proofs.General.AuxLeLemmas21

public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037

theorem aux_lem_21006 : auxDef_13244 := by
  intro G hG _ G' hG'
  refine aux_sym_8946.aux_lem_2020 (aux_sym_1727^[7] G) G' ⟨hG.aux_sym_9103 7, fun b => ?_⟩
  have h := (hG.aux_sym_9103 7).aux_sym_1554 (i := 1) (by norm_num) b
  rw [pow_one, ← Function.iterate_succ_apply' aux_sym_1727 7 G] at h
  exact h.trans (hG' b)

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
