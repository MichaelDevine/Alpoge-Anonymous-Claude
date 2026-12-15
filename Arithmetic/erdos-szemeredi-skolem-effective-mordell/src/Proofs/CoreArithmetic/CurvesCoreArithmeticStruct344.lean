module
public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

def CoreArithmeticStruct344 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : CombinatoricsGraphNs10 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (O : points_2 F K), Sized2 𝓑 P₀ y g H →
    WittSubspaceSystemNs 𝓑 y H O → ∀ l (k : ℕ), ht (value_2 O (𝓑.D^[k] (𝓑.dual l)) / k.factorial) ≤ G (g + k) * (1 + H)

def IsCoreArithmeticEqPred1210 : Prop := SchemesCurvesNs258 → ∀ G G' : ℕ → ℕ, Lift G G' → IsConvexMeasureExistsPred98 G → CoreArithmeticStruct344 G'

def IsCoreArithmeticEqPred2120 : Prop := SchemesCurvesNs258 → ∀ G G' : ℕ → ℕ, Lift G G' → IsConvexMeasureExistsPred98 G → CoreArithmeticStruct344 G →
  CardCoeffStruct G'

end Corollaries.Curves
