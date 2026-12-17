import Proofs.General.AuxLemmas1156
import Proofs.WittVector.WittMvpolyMatrix53
import Proofs.NumberField.NumberFieldPlaceMvpoly52
import Proofs.WittVector.WittNumberFieldMvpoly12
import Proofs.General.ExpLe

namespace aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
open aux_sym_5167.AuxNs477

def auxDef_8679 (q t : ℕ) : ℕ := auxDef_3824 (AuxNs306.auxDef_10092 q) q t

def auxDef_10095 (q t : ℕ) : ℕ := AuxNs306.auxDef_9730 q (auxDef_8679 q t)

def aux_sym_4039 (q t : ℕ) : ℕ := AuxNs306.auxDef_9187 q (auxDef_8679 q t)

def auxDef_2130 (d q t : ℕ) : ℕ := auxDef_8119 (AuxNs306.auxDef_10092 q) (AuxNs306.auxDef_9730 q) (AuxNs306.auxDef_9187 q) d q t

def auxDef_10759 (d q t : ℕ) : ℕ :=
  auxDef_7021 auxDef_4765 E.aux_sym_9577 aux_sym_10515 (AuxNs306.auxDef_10092 q) (AuxNs306.auxDef_9730 q) (AuxNs306.auxDef_9187 q) d q t

def auxDef_6124 (d q t : ℕ) : ℕ := d + q + auxDef_8679 q t

end aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
