module
public import Proofs.ArtinGalois.CurvesCardStruct24
public import Proofs.ArtinGalois.CurvesArtinGalois1062

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

def LogStruct42 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y f : K) (D : Derivation F K K) (g : ℕ) (H : ℝ), IsModel P t y → D t = 1 → DegreeLe P g →
    height_2 P ≤ H → CoreArithmeticNs42 F t y g H f → ∀ m : ℕ,
      CoreArithmeticNs42 F t y (G g * (m + 1)) (G g * (m + 1) * (1 + H + Real.log (m + 1))) (D^[m] f)

def IsArtinGaloisEqPred1494 : Prop := ArtinGaloisStruct324 → LogStruct42 fun g => artinGaloisDef_1062^[4] (g + 1)

def IsArtinGaloisEqPred1322 : Prop := IsArtinGaloisEqPred1494 → IsArtinGaloisEqPred1392

def IsArtinGaloisEqPred1986 : Prop := ArtinGaloisStruct324 → IsArtinGaloisEqPred1494 →
  IsArtinGaloisEqPred1954 → IsArtinGaloisEqPred1392

end Corollaries.Curves
