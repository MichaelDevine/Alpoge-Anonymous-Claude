import Proofs.IntermediateField.IntermediateFieldTraceSubmodule2
import Proofs.IntermediateField.IntermediateFieldMvpolyTraceMem
set_option autoImplicit false
namespace AuxNs5267.aux_sym_2504
open Submodule
theorem aux_sym_9136 : auxDef_6409 := fun _ _ _ _ _ _ _ _ _ x X s _ h k => AuxNs197.aux_sym_9136 fun j => AuxNs197.aux_sym_62 _ (span_le.2 (Set.range_subset_iff.2 k)) fun O o z => by
  obtain ⟨i, -, q⟩ := (Finset.le_sup_iff (pow_pos (O.valuation.pos_iff.2 z) s)).1
    ((pow_le_pow_left' (Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ j)) s).trans (h O o))
  exact ⟨X i, subset_span ⟨i, rfl⟩, q⟩
theorem aux_sym_2746 : traceAlgHomDef_2 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j i t h => AuxNs197.aux_sym_2746 i t fun O o _ a b =>
  (h O o).trans (pow_le_pow_left' (max_le a (Finset.sup_le fun i _ => b i)) j)
end AuxNs5267.aux_sym_2504
