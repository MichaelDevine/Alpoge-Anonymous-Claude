module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois76

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : SchemesCurvesNs564 L}

def coreArithmeticDef_1216 (F : E.ArtinGaloisNs662) (k : ℕ) : E.w.W.M.F :=
  E.artinGaloisDef_332 (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j)
    (fun j => if (j : ℕ) < k then F.X.X' j else F.X.X j)

theorem artin_galois_lt_lem_524 (F : E.ArtinGaloisNs662) : F.u = E.A • coreArithmeticDef_1216 F F.r := by
  have h : ∀ j : Fin F.S.r, (j : ℕ) < F.r := fun j => F.r_eq ▸ j.isLt
  simp only [ArtinGaloisNs662.u, coreArithmeticDef_1216, h, ite_true]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214

end
