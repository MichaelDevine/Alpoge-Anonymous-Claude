import Proofs.Measure.MeasureMvpolyComplexLe3
import Proofs.Measure.MeasureSubmoduleComplex6

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

open AuxNs1479 in
theorem aux_lem_24883 : auxDef_11774 := by
  intro sh aux_sym_9440 de X _ C k β e σ r hC h
  exact ⟨fun f i hf => complex_deriv_lem_179 sh hC h hf i,
    fun f hf => ⟨of_complex_lem_18 sh hC h, of_complex_option_lem_9 sh hC h hf⟩,
    fun φ i hφ => aux_exists_lem_288 sh hC h hφ i, fun φ i hφ => aux_exists_lem_382 sh hC h hφ i,
    (de X C k β e σ r hC h).1, (de X C k β e σ r hC h).2, aux_sym_9440 X C k β e σ r hC h⟩

end aux_sym_5167.aux_sym_7962.AuxNs362
