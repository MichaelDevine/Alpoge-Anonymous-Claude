module
public import Proofs.Measure.MeasureFilterEnnrealNonempty11
public import Proofs.Measure.MeasureMatrixFilterExists2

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

theorem aux_lem_24384 : Nonempty τ.Real := by
  obtain ⟨P⟩ := τ.aux_nonempty_lem_19
  obtain ⟨C, ⟨e⟩⟩ := AuxStruct262.aux_lem_12518 P.N P.aux_sym_939
  exact P.aux_lem_24384 e

end AuxNs5589

end aux_sym_4249
