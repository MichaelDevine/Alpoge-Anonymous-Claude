import Proofs.NumberField.NumberFieldDistLog3
import Proofs.NumberField.NumberFieldDistLog4
import Proofs.Measure.MeasureMatrixFilter5

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2030
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

abbrev AuxNs6153 (A : AuxStruct6) := A.M.Sub Unit × ∀ ℓ : Nat.Primes, (A.aux_sym_68 ℓ).T.toAuxStruct26.Sub Unit

instance (A : AuxStruct6) : IsModularLattice (AuxNs6153 A) where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1, fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩

variable {A : AuxStruct6}

def aux_decl_669 (S : A.M.Sub Unit) : AuxNs6153 A := (S, fun ℓ => A.B.aux_sym_2528 ℓ S)

namespace AuxNs6153

def index (a : AuxNs6153 A) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ a.1) (a.2 ℓ)

structure aux_sym_8606 (a : AuxNs6153 A) : Prop where
  word : A.AuxNs457 a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.B.aux_sym_2528 ℓ a.1
  fin : AuxNs5430 (index a)

end AuxNs6153

def auxDef_12078 (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : AuxNs6153 A :=
  AuxNs278.conv r (fun j => aux_decl_669 (Y j)) (fun j => aux_decl_669 (Z j)) i

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2030
