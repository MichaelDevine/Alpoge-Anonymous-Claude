module

public import Proofs.ArtinGalois.ArtinGaloisNs748AbsExistsPred58
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
public import Proofs.ArtinGalois.FieldArtinGaloisEqPart21

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs3330

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748 ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem abs_le_lem_1370 (h : Ext L) {I J : Finset CombinatoricsGraphNs16} {y z : h.W.M.F} (hy : ConvexMeasureConeNs26 I y)
    (matrix_eq_zero_lem_168 : CoreArithmeticNs2236 J) (hz : ConvexMeasureConeNs26 J z) : |tensorLiouvilleDef_126 ((injDef_80 h).φ y) z| ≤ norm_integral_eq_of_measurable_lem (absDef_564 y) * norm_integral_eq_of_measurable_lem z := by
  haveI := h.artin_galois_eq_lem_1964
  obtain ⟨g, hg⟩ := combinatorics_graph_eq_lem_5772 (artin_galois_eq_lem_2234 h) I
  have hc : (injDef_80 h).φ y = g • y := hg y hy
  have h_step_hyp_23722 : ConvexMeasureConeNs26 (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0)) ((injDef_80 h).φ y) := combinatorics_graph_prop_lem_268 (artin_galois_eq_lem_2234 h) hy
  have hd : Disjoint (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0)) J := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact matrix_eq_zero_lem_168 _ hn' m rfl
  have hip := (h.artin_galois_prop_lem_18 _ _ hd _ _ _ _ h_step_hyp_23722 h_step_hyp_23722 hz hz).2.1
  rw [hip, hc, (convex_measure_eq_lem_3160 g y).1]
  calc |tensorLiouvilleDef_126 (absDef_564 y) (absDef_564 z)| ≤ norm_integral_eq_of_measurable_lem (absDef_564 y) * norm_integral_eq_of_measurable_lem (absDef_564 z) := CoreArithmeticNs3666.abs_le_lem_606 _ _
    _ ≤ norm_integral_eq_of_measurable_lem (absDef_564 y) * norm_integral_eq_of_measurable_lem z :=
      mul_le_mul_of_nonneg_left (CoreArithmeticNs24.core_arithmetic_le_of_closed_lem (closed_abs_eq_lem (X := h.W.M.F)).1 (closed_abs_eq_lem (X := h.W.M.F)).2 z)
        dist_nonneg

theorem artin_galois_eq_zero_lem_524 (h : Ext L) : norm_integral_eq_of_measurable_lem (absDef_564 (0 : h.W.M.F)) = 0 :=
  le_antisymm ((CoreArithmeticNs24.core_arithmetic_le_of_closed_lem (closed_abs_eq_lem (X := h.W.M.F)).1 (closed_abs_eq_lem (X := h.W.M.F)).2 0).trans
    (le_of_eq (dist_self _))) dist_nonneg

end ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs3330
