import Proofs.WittVector.WittMatrixDet10

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def aux_sym_2299 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  (if x.2 = j then 1 else 0) + if (x.2 : ℕ) + 1 = j then 1 else 0

def matrixDef_12 {A : Type} (t : AuxNs265 p) (w : Matrix Bool A (AuxNs265 p)) : Matrix Bool A (AuxNs265 p) :=
  matrixDef_287 (fun _ : Unit => false) (fun _ => true) t w

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
