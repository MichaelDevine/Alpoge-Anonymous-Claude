module
public import Proofs.ArtinGalois.MatrixLinearNs2048ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs2576ArtinGaloisLt

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.ArtinGaloisNs2576

open PlacedTensorLiouville AnalyticZeroFree AnalyticZeroFree.Field CoreArithmeticNs3666
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem sum_le_lem_546 {k : ℕ} (z : Fin k → h.W.M.F) (b : ℕ) :
    (ConvexMeasureNs826.matrixLinearDef_900 (primeDef_2 h (artinGaloisDef_522 h z (2 * b)) (2 * b)) -
        ConvexMeasureNs826.matrixLinearDef_900 (primeDef_2 h (artinGaloisDef_522 h z (2 * b)) (2 * b) ⊓ primeDef_2 h (artinGaloisDef_522 h z b) (2 * b))) +
      (ConvexMeasureNs826.matrixLinearDef_900 (primeDef_2 h (artinGaloisDef_522 h z b) (2 * b)) -
        ConvexMeasureNs826.matrixLinearDef_900 (primeDef_2 h (artinGaloisDef_522 h z (2 * b)) (2 * b) ⊓ primeDef_2 h (artinGaloisDef_522 h z b) (2 * b))) ≤
      ∑ v, ∑ a ∈ Finset.Ioc b (2 * b),
        (ConvexMeasureNs826.matrixLinearDef_900 ((z v).step (a : ℝ)) + 1 - ConvexMeasureNs826.matrixLinearDef_900 ((z v).step (1 - (a : ℝ)))) := by
  apply le_of_eq
  rw [show primeDef_2 h (artinGaloisDef_522 h z (2 * b)) (2 * b) ⊓ primeDef_2 h (artinGaloisDef_522 h z b) (2 * b) =
      ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (fun p : Fin k × Fin (2 * (2 * b)) =>
        ((z p.1).convex_measure_le_lem_8 ((2 * b : ℕ) : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)) ⊓
          ((z p.1).convex_measure_le_lem_8 (b : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ))) from ConvexMeasureNs2026.convex_measure_le_lem_648 _ _]
  simp only [primeDef_2, artinGaloisDef_522, ConvexMeasureNs2026.sum_eq_lem_2432]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun v _ => artin_galois_prop_of_sum_lem_62 h (z v) b

end ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.ArtinGaloisNs2576
