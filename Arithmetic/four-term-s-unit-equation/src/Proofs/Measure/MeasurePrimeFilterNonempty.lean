module

public import Proofs.Measure.MeasureIntegralPrime2
public import Proofs.Measure.MeasureZmodPrimeLe22
import Proofs.Measure.MeasureMatrixSubmodule5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}
theorem aux_nonempty_lem_86 (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) : Nonempty (AuxNs5555 D η l G) := by
  obtain ⟨T⟩ := nonempty_of_eventually_filter_lem_2 W.mass (auxDef_8671 W j) (aux_sym_1152 G) fun g => (eventually_filter_eq_lem_27 h hG g).mono fun _ hd => hd.1
  obtain ⟨Z, hF, hH⟩ := (AuxNs5986.zmod_lem_143 T h hG).aux_lem_29367 T.mass
  exact ⟨T, Z, hF, hH⟩

end aux_sym_4249.aux_sym_1256
