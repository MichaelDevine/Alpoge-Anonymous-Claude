import Proofs.NumberField.NumberFieldMatrixLog3

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

theorem aux_lem_9347 : auxDef_1260 := by
  intro A S
  rw [AuxStruct26.Sub.aux_eq_lem_13290 S ⊥]
  have hsum : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) =
      A.dg.deg (⊥ : A.M.Sub Unit) + A.dg.deg (⊥ : A.M.Sub (Fin 0)) := by
    rw [← A.dg.aux_sym_6126 ⊥ ⊥ (AuxStruct26.AuxNs457.bot _) (AuxStruct26.AuxNs457.bot _), AuxStruct26.Sub.aux_eq_lem_2298]
  have h_step_3546 : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) = A.dg.deg (⊥ : A.M.Sub Unit) := by
    rw [← A.dg.reindex (Equiv.sumEmpty Unit (Fin 0)).symm ⊥ (AuxStruct26.AuxNs457.bot _), AuxStruct26.Sub.eq_of_matrix_lem_14]
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
