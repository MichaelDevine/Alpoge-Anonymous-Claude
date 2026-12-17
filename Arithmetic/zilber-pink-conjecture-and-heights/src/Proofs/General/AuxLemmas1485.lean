import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2

set_option autoImplicit false
namespace AuxNs6549
open aux_sym_6671

def auxDef_8809 : Prop := ∀ S, auxDef_13293 S
def AuxStruct184 : Prop := (∃ S, auxDef_37 S ∧ aux_sym_6091 S) → auxDef_11364
theorem aux_lem_12149 (h : aux_sym_2902.auxDef_4158) (a : auxDef_12687) (b : auxDef_1901) (c : F.aux_sym_3085) (d : F.aux_sym_11004) (e : aux_sym_2902.aux_sym_67) (f : aux_sym_2902.normDef_19) (t1 : aux_sym_2902.AuxNs475) (t2 : aux_sym_2902.aux_sym_1183)
    (aux_sym_9222 : aux_sym_2902.aux_sym_6445) (aux_sym_8421 : aux_sym_2902.aux_sym_3388) (aux_sym_9739 : aux_sym_2902.AuxNs81) (aux_sym_7625 : aux_sym_2902.aux_sym_9099) : auxDef_8809 := h a b c d e f t1 t2 aux_sym_9222 aux_sym_8421 aux_sym_9739 aux_sym_7625
theorem aux_lem_293 (t : aux_sym_9078.F.auxDef_1729) (spec : auxDef_10148) (aux_sym_1032 : auxDef_13518) (st : aux_sym_220) (lt : auxDef_8809) (aux_sym_822 : auxDef_3359) : AuxStruct184 := fun h =>
  top (fun S => auxDef_37 S ∧ aux_sym_6091 S) t h spec aux_sym_1032 st (fun _ w => w.1) (fun _ w _ => w.2) lt aux_sym_822
structure AuxStruct86 : Prop where
  given : AuxStruct184
  conj : aux_sym_6671.finrankDef_51
  fn : aux_sym_6671.auxDef_5492
  aux_sym_2534 : aux_sym_6671.auxDef_2904
  aux_sym_4751 : aux_sym_6671.auxDef_10135
  aux_sym_4415 : aux_sym_6671.aux_sym_2902.auxDef_306
  leaf : aux_sym_6671.aux_sym_2902.auxDef_5371

end AuxNs6549
