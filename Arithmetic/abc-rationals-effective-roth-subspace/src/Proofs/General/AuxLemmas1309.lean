import Proofs.MvPolynomial.MvpolyCard4

namespace aux_sym_5167.E.AuxNs306

def aux_sym_8287 (b l : ℕ) : ℕ := 4 ^ ((l + b + 1) / 2) - 1

def aux_sym_3303 (N : ℕ) : ℕ := (N + 1) * N

def auxDef_827 (S N : ℕ) : ℕ := aux_sym_3303^[S] N

def aux_sym_10347 : ℕ := 6

def aux_sym_6769 : ℕ := 22

def aux_sym_10311 : ℕ := aux_sym_10347 + 1 + 2 * aux_sym_6769

def aux_decl_149 : ℕ := aux_sym_10311 + 3

def auxDef_1065 (l : ℕ) : ℕ := aux_sym_8287 aux_sym_10347 l

end aux_sym_5167.E.AuxNs306
