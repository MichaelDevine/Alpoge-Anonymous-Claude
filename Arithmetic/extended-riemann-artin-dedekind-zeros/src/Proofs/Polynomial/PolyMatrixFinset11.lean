module

public import Proofs.Matrix.MatrixSum2
public import Proofs.Measure.MeasurePolyMatrix14
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

namespace AuxNs6776

variable {k : ℕ} (node : Fin k → ℤ)

def polyProdDef_9 : ℤ[X] := ∏ w, (Polynomial.X - Polynomial.C (node w))

def auxDef_5833 (v : Fin k) : ℤ[X] := ∏ w ∈ Finset.univ.erase v, (Polynomial.X - Polynomial.C (node w))

def aux_sym_2849 (b : ℕ) : Matrix (Fin (2 * b) × Fin k) (Fin (2 * b) × Fin k) ℤ :=
  Matrix.of fun mv aux_sym_9285 =>
    (Polynomial.taylor (node mv.2) (Polynomial.X ^ (aux_sym_9285.2 : ℕ) * polyProdDef_9 node ^ (aux_sym_9285.1 : ℕ))).coeff mv.1

def aux_sym_102 (f : ℤ[X]) (j : ℕ) : ℤ[X] := (f /ₘ polyProdDef_9 node ^ j) %ₘ polyProdDef_9 node

def aux_sym_5800 (b : ℕ) : Matrix (Fin (2 * b) × Fin k) (Fin (2 * b) × Fin k) ℤ :=
  Matrix.of fun aux_sym_9285 mv =>
    (aux_sym_102 node ((Polynomial.X - Polynomial.C (node mv.2)) ^ (mv.1 : ℕ) * auxDef_5833 node mv.2 ^ (2 * b))
      aux_sym_9285.1).coeff aux_sym_9285.2

variable {A : aux_sym_279}

def auxDef_7028 {b : ℕ} (U : Fin k → Fin (2 * b) → A.M.Sub Unit) : A.M.Sub (Fin (2 * b) × Fin k) :=
  AuxStruct26.Sub.aux_decl_151 fun v => aux_sym_10033.aux_sym_3244 (U v)

def aux_sym_2956 (z : Fin k → A.M.F) (b : ℕ) : A.M.Sub (Fin (2 * b) × Fin k) :=
  AuxStruct26.Sub.aux_decl_151 fun v => aux_sym_10033.aux_sym_3244 fun m : Fin (2 * b) => (z v).step ((b : ℝ) - m)

def pull (b : ℕ) (V : A.M.Sub (Fin (2 * b) × Fin k)) : A.M.Sub (Fin (2 * b) × Fin k) :=
  AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (aux_sym_2849 node b)) V

def AuxNs5395 (d : AuxNs273 A) (b : ℕ) (V : A.M.Sub (Fin (2 * b) × Fin k)) : ℝ :=
  d.deg V - d.deg (pull node b V)

end AuxNs6776

end aux_sym_10207.aux_sym_4778
