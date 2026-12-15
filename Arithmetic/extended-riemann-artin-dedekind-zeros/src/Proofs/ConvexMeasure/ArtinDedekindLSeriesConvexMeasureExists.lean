module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesAuxConvexMeasureNs1988
import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIffPart2
import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

namespace ConvexMeasureNs1988

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

open Classical in
def IsConvexMeasureExistsPred106 (y : ConvexMeasureNs1988 w (Γ × Δ)) (X : towerBound → Δ) : w.A.M.F :=
  if h : ∃ C : towerBound → Γ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C X) then absDef_484 X (y.Y (mvpoly_poly_eq_lem_28 h.choose X)) else 0

theorem convex_measure_eq_lem_4424 (y : ConvexMeasureNs1988 w (Γ × Δ)) (C : towerBound → Γ) (X : towerBound → Δ) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C X)) :
    IsConvexMeasureExistsPred106 y X = absDef_484 X (y.Y (mvpoly_poly_eq_lem_28 C X)) := by
  have hex : ∃ C : towerBound → Γ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C X) := ⟨C, h⟩
  rw [IsConvexMeasureExistsPred106, dif_pos hex]
  obtain ⟨g, h_poly_hyp_80, h_le_hyp_11190⟩ := MatrixLinearNs1134.combinatorics_graph_eq_lem_380 hex.choose_spec h
  have hfix : ConvexMeasureConeNs2 X (absDef_484 X (y.Y (mvpoly_poly_eq_lem_28 hex.choose X))) := CoreArithmeticNs24.convex_measure_le_lem_1530 X _
  have hp : convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 hex.choose X) = mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g hex.choose) (convex_measure_eq_lem_1760 g X) := rfl
  calc absDef_484 X (y.Y (mvpoly_poly_eq_lem_28 hex.choose X))
      = g • absDef_484 X (y.Y (mvpoly_poly_eq_lem_28 hex.choose X)) := (hfix g h_le_hyp_11190).symm
    _ = absDef_484 (convex_measure_eq_lem_1760 g X) (g • y.Y (mvpoly_poly_eq_lem_28 hex.choose X)) := convex_measure_eq_lem_4778 g X _
    _ = absDef_484 X (y.Y (mvpoly_poly_eq_lem_28 C X)) := by rw [y.eqv g _ hex.choose_spec, hp, h_poly_hyp_80, h_le_hyp_11190]

theorem convex_measure_exists_lem_272 (y : ConvexMeasureNs1988 w (Γ × Δ)) : Eqv (IsConvexMeasureExistsPred106 y) := by
  intro g X hX
  by_cases hex : ∃ C : towerBound → Γ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C X)
  · obtain ⟨C, hC⟩ := hex
    have hp : convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 C X) = mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g C) (convex_measure_eq_lem_1760 g X) := rfl
    have hC' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g C) (convex_measure_eq_lem_1760 g X)) := by rw [← hp]; exact hC.convex_measure_eq_lem_1760 g
    rw [convex_measure_eq_lem_4424 y C X hC, convex_measure_eq_lem_4424 y _ _ hC', convex_measure_eq_lem_4778, y.eqv g _ hC, hp]
  · have hex' : ¬ ∃ C : towerBound → Γ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C (convex_measure_eq_lem_1760 g X)) := by
      rintro ⟨C', hC'⟩
      apply hex
      refine ⟨convex_measure_eq_lem_1760 g⁻¹ C', ?_⟩
      have hu := hC'.convex_measure_eq_lem_1760 g⁻¹
      have hp : convex_measure_eq_lem_1760 g⁻¹ (mvpoly_poly_eq_lem_28 C' (convex_measure_eq_lem_1760 g X)) = mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g⁻¹ C') (convex_measure_eq_lem_1760 g⁻¹ (convex_measure_eq_lem_1760 g X)) := rfl
      rwa [hp, ConvexMeasureNs182.core_arithmetic_eq_lem_12090] at hu
    rw [IsConvexMeasureExistsPred106, dif_neg hex, IsConvexMeasureExistsPred106, dif_neg hex', convex_measure_eq_zero_lem_972]

theorem convex_measure_exists_lem_276 (y : ConvexMeasureNs1988 w (Γ × Δ)) (X : towerBound → Δ) (hX : MatrixLinearNs1134 X) : (IsConvexMeasureExistsPred106 y X).integrable_integral_eq_of_tendsto_lem = 0 := by
  by_cases hex : ∃ C : towerBound → Γ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C X)
  · obtain ⟨C, hC⟩ := hex
    rw [convex_measure_eq_lem_4424 y C X hC]
    exact CoreArithmeticNs24.core_arithmetic_eq_zero_lem_502 X (y.mean _ hC)
  · rw [IsConvexMeasureExistsPred106, dif_neg hex]
    exact FilteredRingGrading.convex_measure_eq_zero_lem_854

theorem convex_measure_exists_lem_374 (y : ConvexMeasureNs1988 w (Γ × Δ)) (X : towerBound → Δ) (hX : MatrixLinearNs1134 X) : ConvexMeasureConeNs2 X (IsConvexMeasureExistsPred106 y X) := by
  by_cases hex : ∃ C : towerBound → Γ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C X)
  · obtain ⟨C, hC⟩ := hex
    rw [convex_measure_eq_lem_4424 y C X hC]
    exact CoreArithmeticNs24.convex_measure_le_lem_1530 X _
  · rw [IsConvexMeasureExistsPred106, dif_neg hex]
    intro g _
    exact convex_measure_eq_zero_lem_972 g

def proj (y : ConvexMeasureNs1988 w (Γ × Δ)) : ConvexMeasureNs1988 w Δ where
  Y := IsConvexMeasureExistsPred106 y
  eqv := convex_measure_exists_lem_272 y
  mean := convex_measure_exists_lem_276 y
  fix := convex_measure_exists_lem_374 y

theorem convex_measure_eq_lem_4878 (y : ConvexMeasureNs1988 w (Γ × Δ)) (C : towerBound → Γ) (X : towerBound → Δ) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C X)) :
    (proj y).Y X = absDef_484 X (y.Y (mvpoly_poly_eq_lem_28 C X)) :=
  convex_measure_eq_lem_4424 y C X h

end ConvexMeasureNs1988

end ArtinDedekindLSeries
