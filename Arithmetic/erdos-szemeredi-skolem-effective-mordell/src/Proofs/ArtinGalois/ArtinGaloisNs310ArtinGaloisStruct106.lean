module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs168SumExists262

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs310
open NumberField

def ArtinGaloisStruct106 : Prop := ∀ (L K F : Type) [Field L] [Field K] [Algebra L K] [Field F] [Algebra ArtinGaloisStruct462 F]
  (a : L →+* ArtinGaloisStruct462) (ψ : K →+* F), SchemesCurvesNs520 a ψ → ∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)

def ArtinGaloisStruct492 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) (m : AbelianHeightsNs168 L K g),
  FiniteDimensional (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) K

end Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs310
