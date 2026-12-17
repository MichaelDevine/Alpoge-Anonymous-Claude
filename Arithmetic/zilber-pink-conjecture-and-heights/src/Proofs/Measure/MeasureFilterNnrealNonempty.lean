module

public import Proofs.General.AuxLemmas405
public import Proofs.Measure.MeasureIntegralMatrix4
import Proofs.Measure.MeasureZmodTendsto4
import Proofs.Topology.ZmodTendstoEventuallyEq2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs4096
open AuxNs1028

private theorem aux_nonempty_lem_41 (h : auxDef_520) (R : AuxNs6363) : Nonempty (AuxNs392 auxDef_1670 R) := by
  obtain ⟨A⟩ := aux_nonempty_lem_94 h.some
  obtain ⟨C, hC⟩ := (aux_nonempty_lem_42 A).some.aux_exists_lem_584
  obtain ⟨S, -, -, hS⟩ := eventually_eq_lem_31 _ hC (θ := 1 / 2) le_rfl (by norm_num) R
  exact ⟨{ S with exact := hS, normal := hS.mono fun _ h _ _ _ E a hE => h.normal E a hE }⟩

theorem aux_sym_1049 (h : auxDef_520) : nnrealDef_64 auxDef_1670 :=
  aux_lem_5132 fun R _ => aux_nonempty_lem_41 h R

end aux_sym_4249.AuxNs4096
