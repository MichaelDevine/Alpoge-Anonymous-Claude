module
public import Proofs.MvPolynomial.MvpolyPolyIdeal41

@[expose] public section

namespace aux_sym_5167.AuxNs6785.AuxStruct209

theorem aux_lem_31715 (V : ℕ → ℕ) (bound : AuxNs5628 V) (aux_sym_4470 : polyDef_57)
    (aux_sym_4009 : polyDef_99) (h_step_5367 : AuxNs922) (aux_sym_7107 : AuxNs1016)
    (aux_sym_5064 : AuxNs2416) (aux_sym_4980 : AuxNs2147) (aux_sym_9145 : AuxNs2710)
    (h_step_321 : AuxNs6348) (h_step_33272 : AuxNs6308) : polyDef_143 V :=
  h_step_33272 V bound aux_sym_4470 aux_sym_4009 h_step_5367 aux_sym_7107 aux_sym_5064 aux_sym_4980 aux_sym_9145 h_step_321

theorem aux_lem_32839 (V : ℕ → ℕ) (bound : AuxNs5628 V) (aux_sym_4470 : polyDef_57)
    (aux_sym_4009 : polyDef_99) (h_step_5367 : AuxNs922) (aux_sym_7107 : AuxNs1016)
    (aux_sym_5064 : AuxNs2416) (aux_sym_4980 : AuxNs2147) (aux_sym_9145 : AuxNs2710)
    (h_step_321 : AuxNs6348) (h_step_33272 : AuxNs6308) (aux_sym_9504 : auxDef_6981) :
    polyDef_58 :=
  aux_sym_9504 V (aux_lem_31715 V bound aux_sym_4470 aux_sym_4009 h_step_5367 aux_sym_7107 aux_sym_5064
    aux_sym_4980 aux_sym_9145 h_step_321 h_step_33272)

theorem aux_lem_24667 (V : ℕ → ℕ) (bound : AuxNs5628 V) (aux_sym_5064 : AuxNs2416)
    (aux_sym_4980 : AuxNs2147) (aux_sym_9145 : AuxNs2710) (h_step_321 : polyRingHomAlgHomDef_14)
    (h_step_37599 : auxDef_3577) : polyDef_160 V :=
  h_step_37599 V bound aux_sym_5064 aux_sym_4980 aux_sym_9145 h_step_321

theorem aux_lem_11336 (V : ℕ → ℕ) (bound : AuxNs5628 V) (aux_sym_5064 : AuxNs2416)
    (aux_sym_4980 : AuxNs2147) (aux_sym_9145 : AuxNs2710) (h_step_321 : polyRingHomAlgHomDef_14)
    (h_step_37599 : auxDef_3577) (aux_sym_9504 : auxDef_2063) : AuxNs968 :=
  aux_sym_9504 V (aux_lem_24667 V bound aux_sym_5064 aux_sym_4980 aux_sym_9145 h_step_321 h_step_37599)

end aux_sym_5167.AuxNs6785.AuxStruct209
