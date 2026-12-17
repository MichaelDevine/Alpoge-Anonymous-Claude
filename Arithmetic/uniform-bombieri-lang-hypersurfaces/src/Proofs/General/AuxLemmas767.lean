module
public import Proofs.General.AuxLemmas232
public import Proofs.General.AuxLeLemmas21
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe16
public import Proofs.NumberField.NumberFieldDerivationMvpoly47

public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037

namespace AuxNs6051

theorem aux_lem_23181 {G : ℕ → ℕ} (hG : aux_sym_8606 G) : Lift G (aux_sym_1727^[7] G) := by
  refine ⟨hG, fun b => ?_⟩
  have h := hG.aux_sym_1554 (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG.aux_sym_4452 1 6 b)

theorem aux_le_lem_8111 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) :
    (aux_sym_1727^[7] G)^[99] b ≤ aux_sym_1727^[8] G b := by
  have h := (hG.aux_sym_9103 7).aux_sym_1554 (i := 1) (by norm_num) b
  rw [pow_one] at h
  rwa [Function.iterate_succ_apply' aux_sym_1727 7 G]

end AuxNs6051

open AuxNs6051 in
theorem aux_lem_20274 (all : auxDef_10162) : AuxNs6051 := by
  intro G hG hc G' hG'
  exact aux_sym_8946.aux_lem_27007 (aux_sym_1727^[7] G) G'
    ⟨hG.aux_sym_9103 7, fun b => (aux_le_lem_8111 hG b).trans (hG' b)⟩
    (aux_lem_5177 G _ (aux_lem_23181 hG)) (all G hG hc _ fun _ => le_rfl).1

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
