module

public import Proofs.ArtinGalois.ArtinGaloisNs2948ArtinGalois568
public import Proofs.ArtinGalois.ArtinGaloisNs2352ArtinGalois1100

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_eq_of_matrix_lem_2 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs662) :
    ∀ {m : ℕ} (C : towerBound → Fin m), MatrixLinearNs1134 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      IsConvexMeasureEqPred184 C (fun ω => (F.X.V ω, F.X.A ω)) →
      IsConvexMeasureEqPred184 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      artinGaloisDef_568 F ⊞₂ artinGaloisDef_1460 F C = artinGaloisDef_274 F := by
  intro m C hU hC h_le_hyp_4984
  rw [ArtinGaloisNs2352.artin_galois_eq_lem_2494 F C hU hC h_le_hyp_4984, ArtinGaloisNs2352.artin_galois_eq_lem_8332 F]
  unfold core_arithmetic_prop_lem_1546
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [Finset.mem_toList, Finset.mem_range] at hj
  rw [ArtinGaloisNs2352.artin_galois_eq_lem_7608 F C hC h_le_hyp_4984 hj]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948

end
