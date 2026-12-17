module

public import Proofs.Measure.MeasureIntegralPrime10
public import Proofs.Measure.MeasureZmodPrimeLe77
import Proofs.Measure.MeasureMatrixSubmodule14

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (nonempty_of_eventually_filter_lem_2)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}
theorem aux_nonempty_lem_86 (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) : Nonempty (AuxNs5555 D η l G) := by
  obtain ⟨T⟩ := nonempty_of_eventually_filter_lem_2 (D.B aux_sym_5913).aux_sym_10508 _ _ fun g => (eventually_filter_eq_lem_27 h hG g).mono fun _ => And.left
  obtain ⟨Z, hF, hH⟩ := (AuxNs5986.zmod_lem_143 T h hG).aux_lem_29367 T.mass
  exact ⟨⟨T, Z, hF, hH⟩⟩
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
