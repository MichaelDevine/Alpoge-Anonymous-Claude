module
public import Proofs.General.Sum
public import Proofs.NumberField.NumberFieldMvpolyPoly48
public import Proofs.NumberField.NumberFieldMvpolyMatrix49

@[expose] public section

namespace aux_sym_5167.V.AuxNs1934
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.aux_sym_8946 AuxNs47 AuxNs228 aux_sym_340

structure AuxStruct250 (G : ℕ → ℕ) : Prop where
  aux_sym_5867 : AuxStruct276 G
  all : AuxNs6293 G
  aux_sym_8315 : numberFieldPlaceMvpolyDef_17 G
  aux_sym_8142 : AuxNs6893 G
  fld_926 : numberFieldMvpolyFinrankDef_95 G
  product : AuxNs207.mvpolyPolyIdealDef_12 G fun _ => True
  next : numberFieldDef_146 G
  aux_sym_4530 : Field.mvpolyCardAevalDef_3 G
  aux_sym_9625 : AuxNs4891 G
  aux_sym_432 : AuxNs5565 G
  aux_sym_7738 : numberFieldPlaceFinrankDef_6 G
  aux_sym_7374 : aux_sym_8613 G
  aux_sym_7000 : AuxNs5666.AuxNs1919 G
  lang : AuxNs5666.numberFieldFinrankLogDef_73 G (auxDef_4561 G)

def auxDef_1798 (G : ℕ → ℕ) : Prop := ∀ d, AuxNs2565.numberFieldMvpolyMatrixDef_39 d (fun n => G (n + d)) fun n => G (n + d)

structure AuxStruct311 (G : ℕ → ℕ) : Prop where
  weak : AuxStruct250 G
  aux_sym_10633 : aux_sym_141 G
  adjoin : aux_sym_8606 G → AuxNs5983 (aux_sym_1727^[2] G) (auxDef_78 G)
  free : finsetDef_74 G fun _ => True
  pole : AuxNs5821 G
  aux_sym_8097 : AuxNs6786 G
  all : auxDef_3679 G
  aux_sym_8315 : numberFieldPlaceMvpolyDef_2 G
  aux_sym_8142 : numberFieldFinrankLogDef_39 G
  aux_sym_3533 : auxDef_1798 G
  lang : AuxNs5666.numberFieldFinrankLogDef_85 G G
  aux_sym_9085 : auxDef_3752 G
  aux_sym_3113 : polyCardCoeffDef G
  aux_sym_6873 : AuxNs5400 G
  transfer : algHomDef_74 G
  kernel : numberFieldMvpolyCardDef_3 G
  relative : numberFieldMvpolyFinsetDef_2 G
  push : sumDef_64 G

def auxDef_13708 (g : ℕ) : ℕ := ack 13 (g + 5)

def auxDef_12757 : ℕ → ℕ := aux_sym_1727^[10] fun b => ack (4 * b + 21) (b + 5)

def auxDef_13840 : Prop := AuxNs417.auxDef_6606 → ∀ G G', Lift G G' → numberFieldPlaceMvpolyDef_2 G → numberFieldPlaceFinrankDef_6 G →
  aux_sym_8613 G → auxDef_1798 G'
def computableDef_40 : Prop := aux_sym_8606 auxDef_13708 ∧ Computable auxDef_13708 ∧ AuxNs5983 auxDef_13708 AuxStruct250
def computableDef_67 : Prop := aux_sym_8606 auxDef_12757 ∧ Computable auxDef_12757 ∧ AuxNs5983 auxDef_12757 AuxStruct311

end aux_sym_5167.V.AuxNs1934
