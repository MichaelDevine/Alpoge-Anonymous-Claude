module

public import Proofs.ArtinGalois.ArtinGaloisNs942MatrixLinearNs2588

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.CoreArithmeticNs1014
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : SchemesCurvesNs564 L}

def IsArtinGaloisLtPred60 (F : E.ArtinGaloisNs662) (i : ℕ) : E.w.W.M.F :=
  if h : i < F.S.r then E.ℛ.matrix_linear_exists_lem_470 (F.e i) F.S.IsDetNormEqPred (fun ω => F.X.U ω ⟨i, h⟩) else 0

def IsMatrixLinearExistsPred212 (F : E.ArtinGaloisNs662) (j : ℕ) : E.w.W.M.F :=
  core_arithmetic_prop_lem_1546 (Finset.range (F.S.r - j)) fun i => IsArtinGaloisLtPred60 F (i + j)

def wt (F : E.ArtinGaloisNs662) (j : ℕ) : E.w.W.M.F := IsMatrixLinearExistsPred212 F (j + 1) ⊞₂ (E.A)⁻¹ • F.artinGaloisDef_1102

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.CoreArithmeticNs1014

end
