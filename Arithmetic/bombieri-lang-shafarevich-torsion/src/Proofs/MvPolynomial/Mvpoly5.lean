import Proofs.NumberField.NumberFieldMvpolyFinrank42
import Proofs.Galois.GaloisIntermediateFieldNumberField17

noncomputable section

open MvPolynomial

namespace aux_sym_4033.aux_sym_7037

def AuxNs124 : Prop := ∀ (n d : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : MvPolynomial (Fin n) L)
  (g : GL (Fin n) L), 3 ≤ d → F.IsHomogeneous d → AuxNs6688 O F → AuxNs6688 O (subst g.val F) →
    ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O

structure AuxStruct111 : Prop where
  aux_sym_9435 : derivationMvpolyMatrixDef_4 → AuxNs124
  aux_sym_5670 : computableDef_20 → derivationMvpolyMatrixDef_4 → AuxNs124 → numberFieldFinrankExpDef_2 → numberFieldMvpolyFinrankDef_57 → auxDef_10500
  aux_sym_1518 : derivationMvpolyMatrixDef_4 → numberFieldIdealFinsetDef_2 → mvpolyCoeffDef_18 → AuxNs6666 → AuxNs2143 → AuxStruct184

end aux_sym_4033.aux_sym_7037
