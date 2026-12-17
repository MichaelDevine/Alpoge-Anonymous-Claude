module

public import Proofs.Polynomial.PolyMatrixLog2
public import Proofs.Matrix.MatrixSubmoduleEnnreal4

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

namespace AuxNs5834

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

def aux_decl_47 (c : Fin k) (n : ℕ) : Fin k :=
  ⟨(n + c) % k, Nat.mod_lt _ (by have := F.two_le; omega)⟩

def aux_decl_172 (a : ℕ) (c : Fin k) : Matrix (Fin (k * (2 * F.aux_sym_7579))) (Fin (2 * F.aux_sym_7579) × Fin k) ℚ :=
  Matrix.of fun n aux_sym_10603 => (-1 : ℚ) ^ ((n : ℕ) / k) * ((2 * F.aux_sym_7579 - aux_sym_10603.1 + ((n : ℕ) / k) - 1).choose (((n : ℕ) / k)) : ℚ) *
    (F.u a (F.aux_decl_47 c n) aux_sym_10603.2 : ℚ) ^ (-((2 * F.aux_sym_7579 - aux_sym_10603.1 + ((n : ℕ) / k) : ℕ) : ℤ))

def matrixDef_142 (a : ℕ) (c : Fin k) (n : ℕ) : Matrix (Fin (k * (2 * F.aux_sym_7579))) (Fin (2 * F.aux_sym_7579) × Fin k) ℚ :=
  Matrix.of fun m aux_sym_10603 => if (m : ℕ) < n then F.aux_decl_172 a c m aux_sym_10603 else 0

def matrixDef_137 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.aux_sym_7579))) : Matrix Unit (Fin (2 * F.aux_sym_7579) × Fin k) ℚ :=
  Matrix.of fun _ aux_sym_10603 => F.aux_decl_172 a c n aux_sym_10603

def aux_sym_1595 (a : ℕ) (c : Fin k) (n : ℕ) : A.M.Sub (Fin (2 * F.aux_sym_7579) × Fin k) :=
  F.S ⊓ AuxStruct26.Sub.aux_sym_254 (F.matrixDef_142 a c n) ⊥

def aux_sym_9993 (a : ℕ) (c : Fin k) (m : ℕ) : ℚ[X] :=
  Polynomial.C (a : ℚ) * Polynomial.X - Polynomial.C ((a : ℚ) * F.node (F.aux_decl_47 c m) + 1)

def aux_sym_235 (a : ℕ) : Matrix (Fin (2 * F.aux_sym_7579) × Fin k) (Fin (2 * F.aux_sym_7579) × Fin k) ℚ :=
  diagonal fun aux_sym_10603 => (a : ℚ) ^ (-((2 * F.aux_sym_7579 - aux_sym_10603.1 : ℕ) : ℤ))

def auxDef_14031 (a : ℕ) (w : Fin k) : ℚ × ℚ := (((F.aux_sym_283 a w).1 : ℚ), ((F.aux_sym_283 a w).2 : ℚ))

end AuxNs5834

end aux_sym_10207.aux_sym_4778
