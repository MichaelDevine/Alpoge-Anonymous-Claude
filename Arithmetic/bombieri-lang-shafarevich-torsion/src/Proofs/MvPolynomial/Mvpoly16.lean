import Proofs.MvPolynomial.MvpolyComplex2
import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleEq4
set_option autoImplicit false

namespace aux_sym_7646.C
open MvPolynomial aux_sym_4033 aux_sym_7646.B

theorem aux_lem_19662 : AuxStruct259 → AuxNs6685.mvpolyIdealDef := by
  intro o N n d a b K _ _ S I a0 aux_sym_3389 M g
  refine ⟨((o.aux_sym_8186 N n K I).1 d a b M).1, M.cut, fun R _ _ x f => ?_, fun v m => (g v m).imp fun _ q => ((o.aux_sym_8186 N n _ _).1 d a b q).1⟩
  obtain ⟨J, _, G, h, rfl⟩ := AuxNs3086.aux_sym_2835 M.cut
  obtain ⟨⟨l, aux_sym_1545⟩, R₀, _, _, x₀, h_step_24766, gt⟩ := AuxNs3086.aux_sym_283 o.toAuxStruct3 o.aux_sym_5970 o.fld_2162 a0 aux_sym_3389 h M
  have aux_sym_6690 : auxDef_704 G x := ⟨⟨fun z => aux_sym_1545 ((f.1 _ 1 (isHomogeneous_X K l)).2 ((aeval_X x l).trans (congrFun z l))), f.1⟩, f.2⟩
  obtain ⟨e⟩ := (o.fld_2073 N d K R₀ J G x₀ h h_step_24766).2.2.1 R x aux_sym_6690
  exact AuxNs3086.aux_sym_79 o.sub e gt (o.fld_2073 N d K R J G x h aux_sym_6690).2.1
end aux_sym_7646.C
