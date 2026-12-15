module
public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128

def DiscrFinrankLogStruct40 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K]
  [Algebra F K], MatrixLinearNs232 F K → 2 ≤ genus F K → G (genus F K) < (points_2 F K).encard →
    ∃ (P : F[X][X]) (t y : K), IsModel P t y ∧ DegreeLe P (12 * genus F K ^ 3) ∧
      height_2 P ≤ G (genus F K + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AbelianHeightsNs72 : Prop := IsConvexMeasureExistsPred10 matrix_linear_eq_lem_1754 → ∀ G G', Lift G G' → IsDiscrFinrankLogLePred8 G → IsDiscrFinrankLogLePred G →
  IsWittSubspaceEqPred96 G → DiscrFinrankLogStruct40 G'

end Corollaries.Curves
