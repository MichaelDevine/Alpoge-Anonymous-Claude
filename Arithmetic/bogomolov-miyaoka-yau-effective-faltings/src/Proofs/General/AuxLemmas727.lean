module
public import Proofs.General.AuxLemmas232
import Proofs.NumberField.NumberFieldMvpolyFinsetLe5

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037

theorem aux_lem_666 : auxDef_4122 := by
  intro G hG _ G' hG'
  refine aux_lem_10882 G G' ⟨hG, fun b => ?_⟩
  have h₁ : G^[99 ^ 1] b ≤ aux_sym_1727 G b := hG.aux_sym_1554 (by norm_num) b
  rw [pow_one] at h₁
  exact h₁.trans ((hG.aux_sym_4452 1 7 b).trans (hG' b))

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
