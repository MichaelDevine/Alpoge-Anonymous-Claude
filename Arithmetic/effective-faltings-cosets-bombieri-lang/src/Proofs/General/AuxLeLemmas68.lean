module
public import Proofs.General.AuxLemmas232
public import Proofs.General.AuxLemmas63
public import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix45
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly62
public import Proofs.MvPolynomial.MvpolyMatrixDet125

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037

namespace AuxNs4976

private theorem aux_le_lem_667 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) :
    (aux_sym_1727^[3] G)^[99] b ≤ aux_sym_1727^[8] G b := by
  have h := (hG.aux_sym_9103 3).aux_sym_1554 (i := 1) (by norm_num) b
  rw [pow_one, ← Function.iterate_succ_apply' aux_sym_1727 3 G] at h
  exact h.trans (hG.aux_sym_4452 4 4 b)

end AuxNs4976

theorem aux_lem_33477 (size : auxDef_10315) : AuxNs4976 := by
  intro G hG h_step_31614 G' hG'
  exact Field.aux_lem_13489 aux_sym_5167.V.AuxNs5957.aux_sym_1777 Field.aux_lem_1053 Field.aux_lem_20980 (aux_sym_1727^[3] G) G'
    ⟨hG.aux_sym_9103 3, fun b => (AuxNs4976.aux_le_lem_667 hG b).trans (hG' b)⟩
    (size G hG h_step_31614 _ fun _ => le_rfl)

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
