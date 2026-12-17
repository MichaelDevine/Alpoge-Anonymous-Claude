import Proofs.NumberField.NumberFieldMatrixDet

namespace AuxNs4304

open SchemeGaloisNs AuxNs2565

def auxDef_3682 : Prop := ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, k ≠ 0 → ∃ D A, numberFieldMatrixDetDef_17 g M d k D A

def ringHomComplexDef_23 : Prop := ∀ (K : AuxStruct297) (X : AuxNs4256 K) (σ : K →+* ℂ),
  ∃ (U : _) (t : Fin (dim X) → _) (u : _ →+ aux_sym_3628 X σ), RingHomComplexDerivStruct (U := U) t u

def auxDef_2194 : Prop := ringHomComplexDef_23 ∧
  (AuxNs417 → auxDef_11397 ∧ auxDef_3682 ∧ ∀ g d, numberFieldMatrixFinrankDef_4 fun g' d' => g' = g ∧ d' ≤ d) ∧
    (computableDef_110 → computableDef_74 ∧ (numberFieldMatrixFinrankDef_4 fun _ _ => True) ∧ numberFieldMatrixDetDef_11)

end AuxNs4304
