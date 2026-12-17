module
public import Proofs.Measure.MeasureMatrixFilterDefs4
import Proofs.Measure.MeasureMatrixZmod21
import Proofs.Measure.MeasureMatrixAlgHomEq2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

theorem aux_sym_142.aux_sym_141.aux_lem_27838 {Z : aux_sym_142} (P : Nat.Primes) (D : Z.aux_sym_141 P) :
    Nonempty (AuxNs353 Z.auxDef_8100 D.aux_sym_6286 (aux_sym_7243 P)) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r⟩ := D.zmod_nonempty_lem
  exact r.aux_lem_131

end aux_sym_4249
