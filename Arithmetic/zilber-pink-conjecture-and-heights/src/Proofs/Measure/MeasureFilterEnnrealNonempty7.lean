module

public import Proofs.Measure.MeasureTendstoNhds11
import Proofs.Matrix.MatrixPrimeTendsto2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

theorem AuxNs6375.aux_lem_12075 (m : AuxNs6375 auxDef_9505) : Nonempty (AuxNs6375 aux_sym_247) :=
  open AuxNs640 in
  ⟨⟨m.M, m.mass, filterDef_5 m, of_matrix_lem_345 m, aux_lem_12817 m, eq_of_finset_lem_53 m, aux_lem_26551 m,
    filterDef ∘ m.Δ, aux_lem_24177 m⟩⟩
end aux_sym_4249
