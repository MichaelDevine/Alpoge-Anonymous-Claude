import Proofs.Measure.MeasureComplexFilterMem
import Proofs.Measure.MeasureComplexFilterMem2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

theorem aux_lem_11144 : auxDef_4209 := by
  intro sh aux_sym_9440 co rem ch cm n X _ U V J hU h
  obtain ⟨hV, -, hc⟩ := ch n X U V J hU h
  have h_step_31574 : ∀ B, U.AuxNs670 B → V.AuxNs670 B := fun B ⟨r, W, hW, hB⟩ =>
    ⟨r, W, fun i => h.2.2.2.1 _ (hW i), fun x hx => hB x (aux_subset_lem_88 h hx)⟩
  refine ⟨hV, h_step_31574, fun φ hφ => Submodule.span_mono h_step_31574 hφ, fun X' _ π d hπ => ?_⟩
  obtain ⟨hπ', -, -, hm⟩ := hc X' π d hπ
  have r := AuxNs6309.of_complex_lem_763 sh co ch cm hU h hπ
  exact ⟨hπ', fun f hf => r.aux_sym_5811 hf, hm, r.aux_sym_10508, fun φ hφ => ⟨fun f hf => r.eq_of_continuous_lem_7 sh rem hφ hf,
    fun f hf => r.aux_lem_29656 sh rem hφ hf, r.eq_of_continuous_lem_16 sh aux_sym_9440 rem hφ, r.eq_of_continuous_lem sh aux_sym_9440 rem hφ⟩⟩

end aux_sym_5167.aux_sym_7962.AuxNs362
