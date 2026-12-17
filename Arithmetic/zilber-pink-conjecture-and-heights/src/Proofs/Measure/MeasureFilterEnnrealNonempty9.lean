module

public import Proofs.Measure.MeasureFilterEnnreal6

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

theorem AuxNs6375.aux_nonempty_lem_51 (m : AuxNs6375 aux_sym_247) : Nonempty AuxNs5145 :=
  let ⟨J, Δ, aux_sym_5952, h⟩ := m.aux_exists_lem_246
  let ⟨M, F, r, gen⟩ := h.aux_lem_93 aux_sym_10855
  ⟨⟨J, Δ, M, F, h, r, gen, aux_sym_5952.aux_decl_100 h r, aux_sym_5952.add h r, aux_sym_5952.lift h r, aux_sym_5952.aux_sym_5311 h r⟩⟩
end aux_sym_4249
