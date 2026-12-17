import Proofs.Calculus.ComplexDerivCompactDefs2
import Proofs.Matrix.MatrixComplexNorm
import Proofs.General.AuxModule54

namespace AuxNs4304

open aux_sym_5167.aux_sym_6953 AuxNs2315

def aux_decl_564 (g : ℕ) : ℕ := g * (g + 1) / 2 + 1

def auxDef_12458 (g : ℕ) : ℕ :=
  aux_sym_5756 g + 2 * (2 * aux_decl_564 g).factorial * ((aux_decl_564 g).factorial * (aux_decl_564 g * 2 ^ aux_decl_564 g))

def auxDef_1091 (g e : ℕ) : ℕ := auxDef_12458 g + 512 * 4 ^ g * e * aux_decl_564 g * g ^ 2 * (g + 1).factorial

def aux_sym_7746 (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + M ^ (2 * g * aux_decl_564 g) +
  4 * ((aux_decl_564 g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) + (aux_decl_564 g).factorial) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) +
  M ^ (8 * aux_decl_564 g) * ((aux_decl_564 g).factorial * (12 ^ (4 * (g + 1).factorial * g)) ^ aux_decl_564 g) ^ 4

def auxDef_12352 (g M e : ℕ) : ℕ := auxDef_629 (auxDef_6241 (aux_sym_7746 g M) (4 * auxDef_4242 g) 0 (4 ^ g * e))

def auxDef_7278 (g N : ℕ) : ℕ := 2 * N ^ 2 * 4 ^ N ^ (2 * g)

def auxDef_5372 (g M : ℕ) : ℕ :=
  auxDef_7278 g (M * ((g + 1) * ((g + 1) * M ^ 2) ^ g)) * (((g + 1) * M ^ 2) ^ g) ^ M ^ (2 * g)

end AuxNs4304
