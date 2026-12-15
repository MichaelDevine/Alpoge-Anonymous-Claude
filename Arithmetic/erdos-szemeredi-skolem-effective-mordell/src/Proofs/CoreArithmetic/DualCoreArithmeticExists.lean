module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
namespace ArtinGaloisNs170
open NumberField
open scoped NNReal

def IsCoreArithmeticExistsPred152 : Prop := PolynomialRingsModelNs → ArtinGaloisNs1702 → IsArtinGaloisPropPred34 fun L K F _ _ _ _ _ _ a ψ =>
  ∀ (g : ℕ) (s : ArtinGaloisDefsNs6) (v : Valuation F ℝ≥0) (T : Fin g → F) (S : Finset F), CoreArithmeticNs1794 s v → LinearRecurrenceNs4 ArtinGaloisStruct462 T →
    ∃ (L' K' : Type) (_ : Field L') (_ : NumberField L') (_ : Field K') (_ : Algebra L' K') (_ : Algebra K K')
      (b : L →+* L') (a' : L' →+* ArtinGaloisStruct462) (ψ' : K' →+* F),
      IsCompositum b (algebraMap L K) (algebraMap L' K') (algebraMap K K') ∧ a'.comp b = a ∧ SchemesCurvesNs520 a' ψ' ∧
        ψ'.comp (algebraMap K K') = ψ ∧ (S : Set F) ⊆ Set.range ψ' ∧ ∀ x : K', ∃ c : L', v (ψ' x) = s.v (a' c)

end ArtinGaloisNs170
end Arithmetic2.AbelianHeights.Dual
