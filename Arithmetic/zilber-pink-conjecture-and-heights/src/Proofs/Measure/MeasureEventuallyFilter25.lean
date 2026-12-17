module
public import Proofs.Measure.MeasureRingHomEventually
import Proofs.Measure.MeasureDistLogMem

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs273
variable {A : aux_sym_279} (d : AuxNs273 A)

theorem eventually_filter_lem_34 : ∀ᶠ C in atTop, d.distLogFinsetDef_4 C := by
  obtain ⟨C₀, aux_sym_9676, h₀⟩ := (d.eventually_filter_lem_24.and (eventually_ge_atTop (0 : ℝ))).exists
  filter_upwards [eventually_ge_atTop (16 * C₀ + 416)] with C hC k E p hp
  exact ⟨aux_sym_279.aux_lem_23634 E.toAuxStruct29 E.fin (AuxNs2280.aux_ne_zero_lem_7 ℚ hp),
    AuxNs2280.dist_log_le_lem_36 d E h₀ aux_sym_9676 hC hp⟩

end AuxNs273
end aux_sym_4249
