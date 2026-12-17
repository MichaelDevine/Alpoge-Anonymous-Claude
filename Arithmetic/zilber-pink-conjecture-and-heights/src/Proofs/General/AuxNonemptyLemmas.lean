import Proofs.Measure.MeasureZmodEventuallyDefs4
import Proofs.General.AuxLemmas405
import Proofs.Measure.MeasureIntegralMatrix4
import Proofs.Topology.ZmodTendstoEventuallyEq2

namespace aux_sym_5167.G
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs1028

theorem aux_nonempty_lem_41 (h : auxDef_520) (R : AuxNs6363) : Nonempty (AuxNs392 auxDef_1670 R) := by
  obtain ⟨m⟩ := h
  obtain ⟨A⟩ := aux_nonempty_lem_94 m
  obtain ⟨d⟩ := aux_nonempty_lem_42 A
  obtain ⟨C, hA⟩ := d.aux_exists_lem_584
  obtain ⟨S, -, -, hS⟩ := eventually_eq_lem_31 d hA (θ := 1 / 2) le_rfl one_half_lt_one R
  exact ⟨⟨S, hS, hS.mono fun _ hp => hp.normal⟩⟩

end aux_sym_5167.G
