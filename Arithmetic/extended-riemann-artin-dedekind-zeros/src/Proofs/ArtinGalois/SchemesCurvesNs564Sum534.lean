module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois652

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.SchemesCurvesNs564

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : SchemesCurvesNs564 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def sumDef_534 (core_arithmetic_eq_lem_17920 : κ → ι) (f : κ → ArtinGaloisNs950 L) (b : ι) : ArtinGaloisNs950 L :=
  fun τ j => ∑ k ∈ Finset.univ.filter (fun k => core_arithmetic_eq_lem_17920 k = b), f k τ j

def artinGaloisDef_484 (core_arithmetic_eq_lem_17920 : κ → ι) (f : κ → ArtinGaloisNs950 L) (q' : ℕ) [NeZero q'] (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q') : E.w.W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun b => E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (sumDef_534 core_arithmetic_eq_lem_17920 f b)) q' (artinGaloisDef_1172 b)

end ArtinDedekindLSeries.SchemesCurvesNs564

end
