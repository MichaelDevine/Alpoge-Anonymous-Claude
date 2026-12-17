module

public import Proofs.Polynomial.PolyMatrixFinset11

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs6776.AuxNs3676

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020 aux_sym_10207.aux_sym_4778 aux_sym_10207.aux_sym_4778.AuxNs6776

variable {k : ℕ} (node : Fin k → ℤ)

def aux_sym_8052 (R : ℕ) : Fin (2 * R) × Fin k ≃ Fin (2 * R * k) := finProdFinEquiv

def matrixDef_123 (R : ℕ) : Matrix (Fin (2 * R * k)) (Fin (2 * R) × Fin k) ℤ :=
  Matrix.of fun n aux_sym_9285 => (Polynomial.X ^ (aux_sym_9285.2 : ℕ) * polyProdDef_9 node ^ (aux_sym_9285.1 : ℕ)).coeff n

def aux_sym_8814 (c : ℤ) (e : ℕ) : Matrix (Fin e) (Fin e) ℤ :=
  Matrix.of fun m n => c ^ ((n : ℕ) - m) * ((n : ℕ).choose m : ℤ)


end aux_sym_10207.aux_sym_4778.AuxNs6776.AuxNs3676
