import Proofs.General.AuxDefs4
import Proofs.Measure.MeasurableMeasureIntegralLe9
import Proofs.Measure.MeasurableMeasureMvpolyNeZero

set_option autoImplicit false

theorem aux_sym_7646.aux_lem_9517 : aux_sym_7646.AuxStruct3 → aux_sym_7646.AuxNs3220 := fun _ _ _ _ u Δ h => by
  simp only [aux_sym_7646.MeasurableMeasureNs3.aux_lem_137]
  exact aux_sym_7646.MeasurableMeasureNs115.null u Δ h
