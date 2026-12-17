import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly88
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation35
import Proofs.NumberField.NumberFieldMvpolyAlgHom18

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj AuxNs3019.AuxNs3294 MvPolynomial

def AuxNs4989 : Prop :=
  ∀ (K : aux_decl_563) (A : AuxNs6036 K) (r : ℕ) (c : A.AuxNs6103 (r + 1)),
    (∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m → ∃ Z : Set A.X.left, IsClosed Z ∧
      ∀ P y, c.AuxNs5668 P y → (Set.range P.left ⊆ Z ↔ aeval y q = 0)) ∧
    ∀ Y Z : Set A.X.left, IsClosed Y → IsClosed Z →
      (∀ P : A.AuxStruct13 (algebraMap K aux_sym_335), Set.range P.left ⊆ Y → Set.range P.left ⊆ Z) → Y ⊆ Z

def AuxNs5287 : Prop := AuxNs2792 → AuxNs426 → AuxNs4989 → numberFieldMvpolyAevalDef_6 →
  AuxNs3019.AuxNs3294.numberFieldMvpolyFinrankDef_107 → AuxNs4536.numberFieldMvpolyFinrankDef_107

def AuxNs3691 : Prop := AuxNs2792 → AuxNs4846 → AuxNs426 → AuxNs4989 → numberFieldMvpolyAevalDef_6 →
  AuxNs3019.AuxNs3294.numberFieldMvpolyFinrankDef_75 → AuxNs4536.numberFieldMvpolyFinrankDef_75

end AuxNs4536
