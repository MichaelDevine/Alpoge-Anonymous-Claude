module
public import Proofs.NumberField.NumberFieldMatrixDet44
public import Proofs.Topology.ComplexCompactDistEqZero

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane

theorem aux_eq_lem_15626 :
    AuxNs3019.aux_sym_6391 = UpperHalfPlane.aux_sym_6391 :=
  rfl

theorem aux_eq_lem_6190 :
    AuxNs3019.complexDef_263 = UpperHalfPlane.complexDef_263 :=
  rfl

theorem aux_eq_lem_4800 :
    AuxNs3019.expLogDef_6 = UpperHalfPlane.expLogDef_6 :=
  rfl

theorem aux_lem_18662 : complexDistExpDef := by
  intro G _ _ red F k T M hF hbdd hk hT hM hequiv h_step_40890
  rw [aux_eq_lem_15626, aux_eq_lem_6190,
    aux_eq_lem_4800] at *
  exact dist_exp_le_of_complex_lem red F hF hbdd hk hT hM hequiv h_step_40890

end AuxNs3019
