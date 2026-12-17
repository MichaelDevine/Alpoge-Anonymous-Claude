import Proofs.General.AuxLemmas1122
import Proofs.General.AuxLemmas484
import Proofs.MvPolynomial.MvpolyNnrealCard2

namespace aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
open aux_sym_5167.AuxNs477

def auxDef_3782 (d q t : ℕ) : ℕ := (auxDef_4097 q t ^ 2 + 10) * (d + 1) + auxDef_10095 q t + 1

def auxDef_2982 (B : ℕ → ℕ → ℕ) (d q t : ℕ) : ℕ :=
  auxDef_26 auxDef_4765 (AuxNs306.auxDef_10092 q) (auxDef_10095 q t) d q t (B (auxDef_3782 d q t) (aux_sym_10515 (auxDef_2130 d q t)))
    ((B (auxDef_3782 d q t) (aux_sym_10515 (auxDef_2130 d q t)) + 1) * aux_sym_10515 (auxDef_2130 d q t))

end aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
