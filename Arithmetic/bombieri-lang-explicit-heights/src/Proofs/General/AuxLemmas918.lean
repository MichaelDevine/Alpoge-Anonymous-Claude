module
public import Proofs.General.AuxLemmas232
public import Proofs.NumberField.NumberFieldMvpolyFinrank67
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly69
public import Proofs.NumberField.NumberFieldMvpolyPolyLe18
public import Proofs.IntermediateField.IntermediateFieldMvpolyIdealLe10
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe16
public import Proofs.General.AuxLeLemmas21

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_388.AuxNs3439

namespace AuxNs996

theorem aux_lem_20715 {G H : ℕ → ℕ} (hG : aux_sym_8606 G) (j : ℕ) (hH : ∀ b, aux_sym_1727^[j + 1] G b ≤ H b) :
    Lift (aux_sym_1727^[j] G) H := by
  refine ⟨hG.aux_sym_9103 j, fun b => ?_⟩
  have h := (hG.aux_sym_9103 j).aux_sym_1554 (i := 1) (by norm_num) b
  rw [pow_one] at h
  rw [Function.iterate_succ_apply'] at hH
  exact h.trans (hH b)

end AuxNs996

open AuxNs996 in
theorem aux_lem_23767 (size : auxDef_10315) (all : auxDef_10162) : AuxNs996 := by
  intro G hG hC G' hG'
  have h_step_1356 : AuxNs32.AuxNs263 (aux_sym_1727^[5] G) := size G hG hC _ fun b => hG.aux_sym_4452 3 2 b
  have h_step_10616 : AuxNs32.AuxNs263 (aux_sym_1727^[6] G) := size G hG hC _ fun b => hG.aux_sym_4452 3 3 b
  have point : Field.aevalDef_24 (aux_sym_1727^[6] G) := Field.aux_lem_5934 _ _ (aux_lem_20715 hG 5 fun _ => le_rfl) h_step_1356
  have quot : numberFieldSumDef_3 (aux_sym_1727^[5] G) := aux_lem_5177 _ _ (aux_lem_20715 hG 4 fun _ => le_rfl)
  have root : AuxNs5666.AuxNs1919 (aux_sym_1727^[6] G) := aux_sym_7185 _ _ (aux_lem_20715 hG 5 fun _ => le_rfl) quot
  have sections : AuxNs5666.numberFieldMvpolyFinrankDef_101 (aux_sym_1727^[7] G) :=
    aux_lem_1539 _ _ (aux_lem_20715 hG 6 fun _ => le_rfl) h_step_10616 point root
  have aux_sym_4057 : AuxNs2905 (aux_sym_1727^[7] G) (auxDef_4561 (aux_sym_1727^[7] G)) := (all G hG hC _ fun _ => le_rfl).2.2.2.2.2
  exact aux_lem_26183 _ _ (aux_lem_20715 hG 7 hG') sections aux_sym_4057

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
