import Proofs.WittSubspace.AllDegreesFormCalculusWittSubspaceNs46Part3
import Proofs.MatrixLinear.AllDegreesFormFieldSubmoduleExistsPred112Part2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module WittSubspaceNs70

def finrankLogDef_14 (F : Type) [Field F] [NumberField F] : ℝ :=
  1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F

def WittSubspaceNs136 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : Finset ι)
    (x : ι → F),
  ∃ (m : 𝓞 F) (y : ι → 𝓞 F), m ≠ 0 ∧ logHeightFinrankDef_2 m ≤ ∑ i ∈ s, AbcStatement.ht (x i) + 2 * finrankLogDef_14 F ∧
    ∀ i ∈ s, (y i : F) = m * x i ∧ logHeightFinrankDef_2 (y i) ≤ ∑ i ∈ s, AbcStatement.ht (x i) + 2 * finrankLogDef_14 F

def IsCoreArithmeticEqPred2564 : Prop := InfPlaceIdealNormIdealStruct18 → WittSubspaceNs136

end Arithmetic2.AllDegreesForm
