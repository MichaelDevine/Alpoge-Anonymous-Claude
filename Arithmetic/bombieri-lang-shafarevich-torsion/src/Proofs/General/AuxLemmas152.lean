import Proofs.IntermediateField.IntermediateFieldMvpolyPoly5
import Proofs.MvPolynomial.MvpolySubmoduleIdealMem
import Proofs.MvPolynomial.MvpolyMatrixDetMem10

set_option autoImplicit false

theorem aux_sym_7646.W.AuxNs3142 : aux_sym_7646.AuxStruct3 → aux_sym_4033.aux_sym_7037.computableDef_20 → aux_sym_7646.localRingRingHomEvalDef → aux_sym_7646.W.Order → aux_sym_7646.W.AuxNs321 := fun o _ _ ord N n d a b K _ _ O I v m s _ G _ h aux_sym_10448 e => by
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨p, f, p', r⟩ := ord N n d a b K O I v m s π ir
  exact AuxNs4053.aux_sym_216 o.sat o.gen o.cramer o.fld_2043 o.closure O m (AuxNs6006.aux_lem_27953 o.sat m) rfl ir p f p' r G h aux_sym_10448 e
