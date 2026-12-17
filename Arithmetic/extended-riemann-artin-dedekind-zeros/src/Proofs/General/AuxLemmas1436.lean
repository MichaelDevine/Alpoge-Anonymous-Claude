module
public import Proofs.Finset.NnrealFinsetDefs2
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureLogSqrt7
public import Proofs.Measure.MeasureMatrixSubgroupLe2
public import Proofs.Measure.MeasurableMeasureMatrix5
public import Proofs.Measure.MeasurableMeasureLog4
public import Proofs.Measure.MeasureLogSqrt8
public import Proofs.Measure.MeasureZmodExp10
public import Proofs.Measure.MeasurableMeasureExp12
public import Proofs.Measure.MeasureExpLog18
public import Proofs.ZMod.ZmodExpLog3
public import Proofs.Measure.MeasurableExpNnrealLe
public import Proofs.Topology.PrimeFilterExpEq
public import Proofs.Measure.MeasureIntegralPrimeLe3
public import Proofs.Measure.MeasureComplexFilter5

@[expose] public section

noncomputable section
namespace aux_sym_9833

theorem aux_lem_1469 (h_step_49494 : logSqrtDef_12) (hI : AuxStruct276) : RiemannHypothesis := by
  have h_step_46734 : logSqrtDef_2 := aux_lem_14465 h_step_49494
  have h_step_36235 : expLogDef_3 := aux_lem_22505 h_step_46734
  have h_step_36301 : expNnrealDef_4 := aux_lem_23585 (aux_lem_1271 h_step_36235)
  have h_step_47261 : measurableExpLogDef := aux_lem_3915 h_step_36235 (aux_lem_4145 h_step_46734) h_step_46734
  refine aux_lem_32545 fun δ _ hδ => aux_lem_29090 (by linarith) ?_
  exact aux_lem_17965 (aux_nonempty_lem_3 hI) h_step_36301 h_step_47261 (aux_lem_21055 h_step_36301) (aux_lem_5388 h_step_36301) δ hδ

theorem aux_lem_28521 (hI : AuxStruct276) : RiemannHypothesis :=
  aux_lem_1469 aux_lem_11597 hI

end aux_sym_9833
