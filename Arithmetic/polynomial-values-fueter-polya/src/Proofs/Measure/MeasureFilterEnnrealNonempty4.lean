module

public import Proofs.Measure.MeasureFilterEnnrealNonempty5
public import Proofs.Measure.MeasureMatrixFilterExists

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

namespace AuxNs5589
variable {T : Type} [Preorder T] (τ : AuxNs5589 T)

theorem aux_lem_24384 : Nonempty τ.Real :=
  let ⟨P⟩ := τ.aux_nonempty_lem_19
  let ⟨_, ⟨e⟩⟩ := P.N.aux_lem_12518 P.aux_sym_939
  P.aux_lem_24384 e

end AuxNs5589

end aux_sym_4249
