module

public import Proofs.Measure.MeasureEventuallyFilter25
public import Proofs.Measure.MeasureDistLogMem
public import Proofs.Finset.LogEnnrealFinsetLe

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs263
open aux_sym_4249 aux_sym_4249.aux_sym_279

variable {A : aux_sym_279} (d : AuxNs273 A)

theorem aux_lem_25207 {C : ℝ} (hC : 16 * 90 + 416 ≤ C) : d.distLogFinsetDef_4 C := by
  intro k E p hp
  obtain ⟨hD, h_step_1806⟩ := AuxNs2280.dist_log_le_lem_36 d E (by norm_num : (0 : ℝ) ≤ 90)
    (aux_lem_24241 d le_rfl) hC hp
  exact ⟨aux_sym_279.aux_lem_23634 E.toAuxStruct29 E.fin (AuxNs2280.aux_ne_zero_lem_7 ℚ hp), hD, h_step_1806⟩

end aux_sym_9833.AuxNs263
