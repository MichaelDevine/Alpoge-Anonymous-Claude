module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
public import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs344ConeConvexMeasureEqPart2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ConvexMeasureIncNs
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem artin_galois_prop_lem_2038 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : towerBound → Γ} {T' : towerBound → Δ}
    (hT : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 T T')) {A B : Set h.W.M.F} (hA : ∀ y ∈ A, ConvexMeasureConeNs2 T y) (hB : ∀ z ∈ B, ConvexMeasureConeNs2 T' z) :
    CoreArithmeticNs1634 h A B := by
  obtain ⟨g, I, I', hd, hI, hI'⟩ := CoreArithmeticNs3634.disjoint_exists_lem_48 (ConvexMeasureNs344.convex_measure_eq_lem_6820 hT)
  exact ⟨g, I, I', hd, fun y hy => ((hA y hy).smul g).convex_measure_prop_lem_1182 hI, fun z hz => ((hB z hz).smul g).convex_measure_prop_lem_1182 hI'⟩

end ArtinDedekindLSeries.ConvexMeasureIncNs
