import Proofs.Galois.GaloisNumberFieldLog
import Proofs.WittVector.WittMvpolySubmoduleDefs3

noncomputable section

namespace aux_sym_4781.AuxNs2868

abbrev AuxNs2085 (B : Type) (s A : ℕ) := B × Fin 3 × (Fin s → Set.Icc (-(A : ℤ)) A)

variable {γ Φ B : Type} {s A : ℕ}

def AuxNs2085.aux_sym_203 (f : AuxNs2085 B s A) (i : Fin s) : ℤ := (f.2.2 i).1

def AuxNs2085.shift (f : AuxNs2085 B s A) : ℕ := if f.2.1 = 0 then 0 else 1

def AuxNs2085.sumDef_39 (l c W : ℕ) (f : AuxNs2085 B s A) : ℕ :=
  if f.2.1 = 0 then (if f.aux_sym_203 = 0 then 0 else min (l + c + ∑ i, (f.aux_sym_203 i).natAbs) W)
  else W

abbrev optionDef_40 (γ Φ B : Type) (s A : ℕ) :=
  aux_sym_8528.AuxNs5843 γ (Fin s ⊕ AuxNs2085 B s A × Bool) (Φ ⊕ Unit ⊕ Fin s)
    (Option (Fin s)) (AuxNs2085 B s A)

end aux_sym_4781.AuxNs2868

end
