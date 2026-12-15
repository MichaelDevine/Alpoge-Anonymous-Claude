import Proofs.ArtinGalois.MilnorWoodInjStruct
import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170

namespace Arithmetic2.MilnorWood

def coreArithmeticDef_2412 : ℕ → ℕ := V.EffectiveForm.jump^[24] fun b => ack (4 * b + 21) (b + 5)

def IsComputableLePred4 : Prop :=
  Computable coreArithmeticDef_2412 ∧ ∀ g d : ℕ, d ≤ g → IsArtinGaloisLePred120 d g (1 / (g + 1)) (coreArithmeticDef_2412 g)

end Arithmetic2.MilnorWood
