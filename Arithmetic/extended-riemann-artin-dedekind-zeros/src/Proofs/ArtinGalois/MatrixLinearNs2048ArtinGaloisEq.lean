module

public import Proofs.ArtinGalois.MatrixLinearNs2048ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs2756ArtinGalois1502
public import Proofs.ArtinGalois.ArtinGaloisNs2756ArtinGaloisEq
public import Proofs.ArtinGalois.FieldLatticeMatrixLinearNe

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048

open PlacedTensorLiouville AnalyticZeroFree AnalyticZeroFree.Field CoreArithmeticNs3666
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem artin_galois_eq_lem_6882 {k : ℕ} (z : Fin k → h.W.M.F) (hf : ∀ v, h.ConvexMeasureReductionNs2 (z v)) (b : ℕ) : h.W.ConvexMeasureNs104 (primeDef_2 h z b) :=
  ArtinGaloisLatticeNs2.artin_galois_prop_lem_552 h.toExt _ fun p => (hf p.1).2 _

theorem artin_galois_prop_lem_1694 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (z : Fin k → h.W.M.F) (hf : ∀ v, h.ConvexMeasureReductionNs2 (z v)) (b : ℕ) :
    h.W.ConvexMeasureNs104 (polynomialRingsDef_682 h E z b) :=
  CoreArithmeticNs170.ConvexMeasureNs104.comap _ (CoreArithmeticNs170.ConvexMeasureNs104.comap _ (artin_galois_eq_lem_6882 h z hf b))

theorem artin_galois_eq_lem_8708 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) (u : Fin k → h.W.M.F) (b : ℕ)
    (hu : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (u v) b) (hf : ∀ v, h.ConvexMeasureReductionNs2 (u v)) :
    matrixDef_2 h E u (2 * b) = matrixDef_2 h E u b := by
  obtain ⟨h_step_hyp_55872, hV⟩ := ArtinGaloisNs2756.artin_galois_eq_lem_9676 h u b hu
  obtain ⟨combinatoricsGraphDef_66, hG⟩ := ArtinGaloisNs2756.artin_galois_eq_lem_7424 h E h₀ u b hu
  have h_mem_hyp_996 := artin_galois_eq_lem_6882 h u hf b
  have wittMvpolyDef_14 := artin_galois_prop_lem_1694 h E u hf b
  unfold matrixDef_2
  rw [hV, hG, h.artin_galois_eq_lem_8022 h_step_hyp_55872 _ (CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 (CoreArithmeticNs170.ConvexMeasureNs104.bot _) (CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 h_mem_hyp_996 (CoreArithmeticNs170.ConvexMeasureNs104.top _))),
    h.artin_galois_eq_lem_8022 combinatoricsGraphDef_66 _ (CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 (CoreArithmeticNs170.ConvexMeasureNs104.top _) (CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 wittMvpolyDef_14 (CoreArithmeticNs170.ConvexMeasureNs104.bot _))),
    h.artin_galois_eq_lem_3012 _ _ (CoreArithmeticNs170.ConvexMeasureNs104.bot _) (CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 h_mem_hyp_996 (CoreArithmeticNs170.ConvexMeasureNs104.top _)), h.artin_galois_eq_lem_3012 _ _ h_mem_hyp_996 (CoreArithmeticNs170.ConvexMeasureNs104.top _),
    h.artin_galois_eq_lem_3012 _ _ (CoreArithmeticNs170.ConvexMeasureNs104.top _) (CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 wittMvpolyDef_14 (CoreArithmeticNs170.ConvexMeasureNs104.bot _)), h.artin_galois_eq_lem_3012 _ _ wittMvpolyDef_14 (CoreArithmeticNs170.ConvexMeasureNs104.bot _)]
  simp only [h.artin_galois_eq_zero_lem_414, h.sum_eq_zero_lem_260]
  ring

end ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048
