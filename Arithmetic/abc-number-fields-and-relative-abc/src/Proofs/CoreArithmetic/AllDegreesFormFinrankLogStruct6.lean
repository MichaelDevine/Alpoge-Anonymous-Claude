import Proofs.AbelianHeights.AllDegreesFormDiscrFinrankLogPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField IsDedekindDomain Module

def FinrankLogStruct6 : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ discrFinrankLogDef_4 F ∧
  (∀ B B' : ℕ, B ≤ B' → artinGaloisDef_10 B F ≤ artinGaloisDef_10 B' F) ∧ (∀ B : ℕ, (B : ℝ) ≤ artinGaloisDef_10 B F) ∧
  (∀ B c : ℕ, c ≤ B → B * ((1 + Real.log (finrank ℚ F)) ^ c + discrFinrankLogDef_4 F) ≤ artinGaloisDef_10 B F) ∧
  ∀ B c : ℕ, c * artinGaloisDef_10 B F ≤ artinGaloisDef_10 (c * B) F

end Arithmetic2.AllDegreesForm
