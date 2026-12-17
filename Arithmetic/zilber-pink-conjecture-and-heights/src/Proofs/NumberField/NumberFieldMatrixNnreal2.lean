import Proofs.NumberField.NumberFieldZmodDist
import Proofs.Matrix.MatrixSubmoduleLog5
import Proofs.Polynomial.PolyMatrixDet40

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

def matrixDef_184 {R : Type} [CommRing R] (s : R) : Matrix (Fin 2) (Fin 2) R := !![1, s; 0, 1]

def auxDef_12954 {A : AuxStruct6} {k : ℕ} (E : A.B.AuxNs3693 k) (s : A.AuxStruct4) (e : ℕ) : A.M.Sub (Fin e) :=
  (E.aux_decl_973 e).map (aux_sym_137 (matrixDef_277 (matrixDef_184 s) e))

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
