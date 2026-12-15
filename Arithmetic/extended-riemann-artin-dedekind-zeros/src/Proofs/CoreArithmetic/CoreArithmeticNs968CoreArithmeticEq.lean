module

public import Proofs.CoreArithmetic.ArtinGaloisNs38CoreArithmetic1372
public import Proofs.ConvexMeasure.AnalyticZeroFreeFieldConvexMeasureEq

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.CoreArithmeticNs968

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ArtinGaloisNs38

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} (c : Core W)

theorem core_arithmetic_eq_lem_17368 {Γ : Type} {B : WittSubspaceNs122} {G : towerBound → Γ} (hB : B.Is G) (hG : Loc G) (ϱ : ℝ≥0) (y : c.W'.M.F) :
    c.convexMeasureDef_4 (ideal_exists_lem c.W' B ϱ y) = ideal_exists_lem W B ϱ (c.convexMeasureDef_4 y) := by
  simp only [ideal_exists_lem, c.convex_measure_eq_lem_510, c.convex_measure_eq_zero_lem_566, WittSubspaceNs122.mvpoly_poly_eq_lem_14, c.convex_measure_eq_lem_3386, AnalyticZeroFree.abs_mem_lem_372 c B.I,
    WittSubspaceNs122.Is.top (W := c.W') hB, WittSubspaceNs122.Is.top (W := W) hB, c.convex_measure_iff_lem_276 hG]

theorem core_arithmetic_eq_lem_18288 {r : ℕ} (B : Fin (r + 1) → WittSubspaceNs122) {Γ : Fin (r + 1) → Type} {G : ∀ l, towerBound → Γ l}
    (hB : ∀ l, (B l).Is (G l)) (hG : ∀ l, Loc (G l)) (ϱ : ℝ≥0) (y : c.W'.M.F) :
    c.convexMeasureDef_4 (coreArithmeticDef_1372 c.W' B ϱ y) = coreArithmeticDef_1372 W B ϱ (c.convexMeasureDef_4 y) := by
  unfold coreArithmeticDef_1372
  generalize (List.finRange (r + 1)).reverse = l
  induction l generalizing y with
  | nil => rfl
  | cons k l ih => simp only [List.foldl]; rw [ih, core_arithmetic_eq_lem_17368 c (hB k) (hG k)]

end ArtinDedekindLSeries.ArtinGaloisNs38.CoreArithmeticNs968
