import Proofs.General.AuxModule12
import Proofs.NumberField.NumberFieldMvpolyMatrix84
import Proofs.Scheme.SchemeIntermediateFieldNumberField28

open aux_sym_4781 aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs5210
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
    Height Module
  Matrix IsDedekindDomain AuxNs4304 AuxNs237 AuxNs2639

def AuxNs2426.auxDef_7885 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b n : ℕ) : ℕ :=
  (b + 1) * AuxNs237.auxDef_137 b n (auxDef_5756 b n (auxDef_1357 e C b))

namespace AuxNs4536

open AuxNs2426 (auxDef_7885)

def auxDef_255 : Prop := aux_sym_8238 ∧ ∀ e C, (AuxNs2565.AuxNs2475 e C → AuxNs403 (auxDef_8483 e C) ∧
  AuxNs219 (auxDef_661 e C) ∧ AuxNs20 (auxDef_7885 e C) ∧ auxDef_269 (fun T => finsetDef_173 T e C) Exists ∧
    auxDef_269 (fun T δ => finsetDef_97 T δ e C) ExistsUnique) ∧ (auxDef_269 (fun T => finsetDef_173 T e C) fun _ =>
      True) ∧
    (Computable e → Computable₂ C →
      Computable (auxDef_8483 e C) ∧ Computable₂ (auxDef_661 e C) ∧
        Computable₂ (auxDef_7885 e C))

end AuxNs4536
