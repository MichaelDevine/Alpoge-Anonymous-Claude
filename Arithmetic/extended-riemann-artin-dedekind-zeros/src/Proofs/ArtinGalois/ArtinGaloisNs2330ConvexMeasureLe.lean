module

public import Proofs.ArtinGalois.ArtinGaloisNs748ArtinGaloisEq
public import Proofs.CombinatoricsGraph.ArtinGaloisNs748CombinatoricsGraph552
public import Proofs.ArtinGalois.FieldArtinGaloisEqPart21
public import Proofs.ArtinGalois.ArtinGaloisNs854MatrixLinearEq

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.ArtinGaloisNs2330

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem convex_measure_le_lem_900 (h : Ext L) (z : h.W.M.F) : norm_integral_eq_of_measurable_lem (absDef_564 z) ≤ norm_integral_eq_of_measurable_lem z := by
  obtain ⟨-, hip, -⟩ := convex_measure_le_of_closed_lem (closed_abs_eq_lem (X := h.W.M.F)).1 (closed_abs_eq_lem (X := h.W.M.F)).2 z
  have h_eq_hyp_7928 : tensorLiouvilleDef_126 z (absDef_564 z) = norm_integral_eq_of_measurable_lem (absDef_564 z) ^ 2 := hip
  have h1 := (abs_le.1 (abs_le_lem_606 z (absDef_564 z))).2
  have ha : 0 ≤ norm_integral_eq_of_measurable_lem (absDef_564 z) := dist_nonneg
  have hb : 0 ≤ norm_integral_eq_of_measurable_lem z := dist_nonneg
  nlinarith

theorem disjoint_prop_lem_16 {I J : Finset CombinatoricsGraphNs16} (matrix_eq_zero_lem_168 : CoreArithmeticNs2236 J) : Disjoint (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0)) J := by
  rw [Finset.disjoint_left]
  intro n hn h_mem_hyp_1250
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  exact matrix_eq_zero_lem_168 _ h_mem_hyp_1250 m rfl

theorem artin_galois_eq_lem_8642 (h : Ext L) {I J : Finset CombinatoricsGraphNs16} (matrix_eq_zero_lem_168 : CoreArithmeticNs2236 J) {y z : h.W.M.F}
    (hy : ConvexMeasureConeNs26 I y) (hz : ConvexMeasureConeNs26 J z) :
    tensorLiouvilleDef_126 ((injDef_80 h).φ y) z = tensorLiouvilleDef_126 (absDef_564 y) (absDef_564 z) := by
  obtain ⟨g, hg⟩ := (injDef_80 h).spec I
  have hc : ConvexMeasureConeNs26 (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 0)) ((injDef_80 h).φ y) := combinatorics_graph_prop_lem_268 (artin_galois_eq_lem_2234 h) hy
  rw [(h.artin_galois_prop_lem_18 _ J (disjoint_prop_lem_16 matrix_eq_zero_lem_168) _ _ z z hc hc hz hz).2.1, hg y hy, (convex_measure_eq_lem_3160 g y).1]

theorem abs_mem_lem_364 (h : Ext L) (y : h.W.M.F) : y ∈ closure {y : h.W.M.F | IsConvexMeasureExistsPred128 y} := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨I, y', hd, -, hw⟩ := ArtinGaloisNs854.artin_galois_exists_lem_630 h y hε
  exact ⟨y', ⟨I, convex_measure_prop_lem_890 fun t => ConvexMeasureNs826.convex_measure_mem_lem_376 (hw t)⟩, hd⟩

theorem artin_galois_le_lem_1076 (h : Ext L) {z : h.W.M.F} {J : Finset CombinatoricsGraphNs16} (matrix_eq_zero_lem_168 : CoreArithmeticNs2236 J) (hzJ : ConvexMeasureConeNs26 J z)
    (y : h.W.M.F) : -(norm_integral_eq_of_measurable_lem (absDef_564 y) * norm_integral_eq_of_measurable_lem z) ≤ tensorLiouvilleDef_126 ((injDef_80 h).φ y) z := by
  have h1 : Continuous (injDef_80 h).φ := (ConvexMeasureNs826.convex_measure_eq_lem_3730 (computable_eq_lem_48 (artin_galois_eq_lem_2234 h))
    (fun A => combinatorics_graph_eq_lem_6212 (artin_galois_eq_lem_2234 h) Unit A)).continuous
  have h2 : Continuous (absDef_564 : h.W.M.F → h.W.M.F) :=
    (CoreArithmeticNs176.convex_measure_exists_lem_332 ((closed_abs_eq_lem (X := h.W.M.F)).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem (X := h.W.M.F)).2)).continuous
  have hcont : Continuous fun y : h.W.M.F => tensorLiouvilleDef_126 ((injDef_80 h).φ y) z + norm_integral_eq_of_measurable_lem (absDef_564 y) * norm_integral_eq_of_measurable_lem z :=
    (cont_eq_lem_206.comp (h1.prodMk continuous_const)).add
      ((continuous_dist.comp (h2.prodMk continuous_const)).mul continuous_const)
  have hclosed : IsClosed {y : h.W.M.F | 0 ≤ tensorLiouvilleDef_126 ((injDef_80 h).φ y) z + norm_integral_eq_of_measurable_lem (absDef_564 y) * norm_integral_eq_of_measurable_lem z} :=
    isClosed_le continuous_const hcont
  have hsub : {y : h.W.M.F | IsConvexMeasureExistsPred128 y} ⊆
      {y : h.W.M.F | 0 ≤ tensorLiouvilleDef_126 ((injDef_80 h).φ y) z + norm_integral_eq_of_measurable_lem (absDef_564 y) * norm_integral_eq_of_measurable_lem z} := by
    rintro y ⟨I, hI⟩
    simp only [Set.mem_ofPred_eq]
    rw [artin_galois_eq_lem_8642 h matrix_eq_zero_lem_168 hI hzJ]
    have e1 := (abs_le.1 (abs_le_lem_606 (absDef_564 y) (absDef_564 z))).1
    have e2 := convex_measure_le_lem_900 h z
    have matrix_linear_eq_lem_9940 : 0 ≤ norm_integral_eq_of_measurable_lem (absDef_564 y) := dist_nonneg
    nlinarith
  have := closure_minimal hsub hclosed (abs_mem_lem_364 h y)
  simp only [Set.mem_ofPred_eq] at this
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs748.ArtinGaloisNs2330
