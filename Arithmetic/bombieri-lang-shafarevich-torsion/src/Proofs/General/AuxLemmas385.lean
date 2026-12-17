import Proofs.Polynomial.PolyMatrixDet4

namespace AuxNs4304

open AuxNs2315

def auxDef_7943 (g : ℕ) : ℕ := 4 * aux_sym_5756 g

def aux_decl_556 (g M : ℕ) : ℕ := auxDef_6241 (aux_decl_772 g M) 8 (4 * (g + 1)) (4 ^ g)

def auxDef_423 (g M : ℕ) : ℕ := aux_decl_676 (aux_decl_556 g M) ^ (4 * M ^ 2) *
  (M ^ (8 * (g + 1))) ^ (aux_decl_865 (aux_decl_556 g M) * (4 * M ^ 2) * 4 ^ g)

def auxDef_13800 (g M : ℕ) : ℕ := (auxDef_423 g M).factorial

end AuxNs4304
