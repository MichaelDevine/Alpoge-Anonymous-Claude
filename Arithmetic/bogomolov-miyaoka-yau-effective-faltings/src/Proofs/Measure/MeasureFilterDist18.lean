import Proofs.Measure.MeasureMvpolyComplex9
import Proofs.Measure.MeasureMvpolySubmodule4

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

open AuxNs1075 in
theorem aux_lem_30931 : auxDef_13339 := by
  intro sh aux_sym_1372 fl n X _ U hU
  obtain ⟨hQ, h_step_35653, h_step_54194, hchar⟩ := aux_sym_1372 n X U hU
  exact ⟨hQ, h_step_35653, h_step_54194, hchar, fun f hf h => of_complex_lem_755 fl hU hf h, aux_lem_22329, aux_lem_6132,
    fun B B' => aux_lem_23308, fun φ hφ => ⟨continuous_lem_150 sh hU hφ, mvpoly_norm_exists_lem fl hU hφ⟩⟩

end aux_sym_5167.aux_sym_7962.AuxNs362
