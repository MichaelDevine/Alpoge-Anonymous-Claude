module

public import Proofs.Measure.MeasureMatrixFilterDefs4
import Proofs.Measure.MeasureMatrixZmod4
import Proofs.Measure.MeasureMatrixAlgHomEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

theorem aux_sym_142.aux_sym_141.aux_lem_27838 {Z : aux_sym_142} (P : Nat.Primes) (D : Z.aux_sym_141 P) :
    Nonempty (AuxNs353 Z.auxDef_8100 D.aux_sym_6286 (aux_sym_7243 P)) :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  D.zmod_nonempty_lem.elim fun r => r.aux_lem_131 (K' := AlgebraicClosure (ZMod P.1))

end aux_sym_4249
