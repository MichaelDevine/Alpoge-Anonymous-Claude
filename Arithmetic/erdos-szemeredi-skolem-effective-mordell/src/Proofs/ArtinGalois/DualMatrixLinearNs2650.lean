module
public import Proofs.SchemesCurves.NeronRegularOn

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open NumberField Module Neron

def MatrixLinearNs2650 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
  (m : AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim), m.Regular2 → ∃ h : ℝ, m.mvpolyPolyIdealDef_80 = (finrank ℚ K * h : ℝ) ∧
    ∀ H, (Eventually2 K A.SchemesCurvesStruct8 fun L' K' _ _ _ _ _ =>
      IsSchemesCurvesPropPred32 m (smoothMultipliers L' (𝓞 L') (m.primeSpectrumCoeffDef L' K')) H) → h ≤ H

end Arithmetic2.AbelianHeights.Dual
