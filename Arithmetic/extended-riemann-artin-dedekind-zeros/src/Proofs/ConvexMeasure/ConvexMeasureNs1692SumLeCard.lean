module
public import Proofs.ConvexMeasure.ConvexMeasureNs1692SumEqZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1692

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38 ArtinDedekindLSeries.ConvexMeasureNs1488

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem sum_le_of_card_zmod_lem_4 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hp : 7 ≤ p) (L : ConvexMeasureStruct52 p n) {N : Finset (OnePoint (ZMod p))}
    (hN : N.card = 3) {B : Set ℝ} (hB : IsMeasurableZmodLtPred L B) :
    ∑ j ∈ Finset.range n, primeZmodDef_44 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
      primeSumPrimeDef p n (convexMeasureDef_196 r L.a L.b L.c) (convexMeasureDef_196 r L.a L.b L.c) +
        ∑ e ∈ convexMeasureDef_804 L.a L.lo, primeSumPrimeDef p n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) +
          primeSumPrimeDef p n (convexMeasureDef_502 r L.a L.lo L.b L.c B) (convexMeasureDef_502 r L.a L.lo L.b L.c B) + core_arithmetic_le_lem_5138 p r n := by
  haveI : IsFiniteMeasure (zmodDef_38 p) := AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_138
  have h_eq_hyp_1070 := ConvexMeasureNs1362.measurable_eq_lem_96 (r := r) L
  have h_mem_hyp_1354 := fun e => ConvexMeasureNs1362.convex_measure_prop_of_measurable_lem_76 (r := r) L hB.1 e
  have h_mem_hyp_1064 := ConvexMeasureNs1362.convex_measure_prop_of_measurable_lem_52 (r := r) L hB.1
  have h_step_hyp_9926 : ∀ t : AbsAbsStruct r, primeSumPrimeDef p n t t =
      ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1), ∫ μ in matrix_linear_eq_lem_80 p, (t i j μ : ℝ) ^ 2 ∂zmodDef_38 p := by
    intro t
    simp only [primeSumPrimeDef, AnalyticZeroFree.Cone.matrixMatrixDef_4, AnalyticZeroFree.Cone.ConvexMeasureNs472.integral_exists_lem]
    exact Finset.sum_comm
  have h_step_hyp_47430 : (zmodDef_38 p).real (matrix_linear_eq_lem_80 p) ≤ Real.log p :=
    (measureReal_mono (Set.subset_univ _)).trans_eq AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_228
  have hc0 : (0 : ℝ) ≤ (r + 1) * (r : ℝ) ^ 2 := by positivity
  have h_step_hyp_27402 : ∀ j, primeZmodDef_44 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
      ∑ i : Fin (r + 1), ∫ μ in matrix_linear_eq_lem_80 p, (convexMeasureDef_196 r L.a L.b L.c i j μ : ℝ) ^ 2 ∂zmodDef_38 p +
        ∑ e ∈ convexMeasureDef_804 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), ∫ μ in matrix_linear_eq_lem_80 p, (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) ^ 2 ∂zmodDef_38 p +
          ∑ i : Fin (r + 1), ∫ μ in matrix_linear_eq_lem_80 p, (convexMeasureDef_502 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂zmodDef_38 p +
            (r + 1) * (r : ℝ) ^ 2 * Real.log p := by
    intro j
    have h_eq_hyp_4734 : Integrable (fun μ => ∑ i : Fin (r + 1), (convexMeasureDef_196 r L.a L.b L.c i j μ : ℝ) ^ 2)
        ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)) :=
      integrable_finset_sum _ fun i _ => integrable_integral_eq_lem h_eq_hyp_1070 i j
    have iL : Integrable (fun μ => ∑ e ∈ convexMeasureDef_804 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1),
        (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) ^ 2) ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)) :=
      integrable_finset_sum _ fun e _ => integrable_finset_sum _ fun i _ => integrable_integral_eq_lem (h_mem_hyp_1354 e) i j
    have iC : Integrable (fun μ => ∑ i : Fin (r + 1), (convexMeasureDef_502 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2)
        ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)) :=
      integrable_finset_sum _ fun i _ => integrable_integral_eq_lem h_mem_hyp_1064 i j
    have h_integrable_hyp_60 : Integrable (fun μ => ∑ i : Fin (r + 1), (convexMeasureDef_196 r L.a L.b L.c i j μ : ℝ) ^ 2 +
        ∑ e ∈ convexMeasureDef_804 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) ^ 2)
        ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)) := h_eq_hyp_4734.add iL
    have h_integrable_hyp_94 : Integrable (fun μ => ∑ i : Fin (r + 1), (convexMeasureDef_196 r L.a L.b L.c i j μ : ℝ) ^ 2 +
        ∑ e ∈ convexMeasureDef_804 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) ^ 2 +
          ∑ i : Fin (r + 1), (convexMeasureDef_502 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2) ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)) :=
      h_integrable_hyp_60.add iC
    have hmono : primeZmodDef_44 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
        ∫ μ in matrix_linear_eq_lem_80 p, (∑ i : Fin (r + 1), (convexMeasureDef_196 r L.a L.b L.c i j μ : ℝ) ^ 2 +
          ∑ e ∈ convexMeasureDef_804 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) ^ 2 +
            ∑ i : Fin (r + 1), (convexMeasureDef_502 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 + (r + 1) * (r : ℝ) ^ 2) ∂zmodDef_38 p := by
      unfold primeZmodDef_44
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => Finset.sum_nonneg fun i _ => sq_nonneg _)
        (h_integrable_hyp_94.add (integrable_const _)) ?_
      filter_upwards [ae_restrict_mem AnalyticZeroFree.Cone.measurable_eq_lem_68] with μ hμ
      exact exp_norm_le_lem_48 hW hp L hN hB j hμ
    have prop_fld_132 : ∫ μ in matrix_linear_eq_lem_80 p, (∑ i : Fin (r + 1), (convexMeasureDef_196 r L.a L.b L.c i j μ : ℝ) ^ 2 +
          ∑ e ∈ convexMeasureDef_804 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) ^ 2 +
            ∑ i : Fin (r + 1), (convexMeasureDef_502 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 + (r + 1) * (r : ℝ) ^ 2) ∂zmodDef_38 p =
        ∫ μ in matrix_linear_eq_lem_80 p, ∑ i : Fin (r + 1), (convexMeasureDef_196 r L.a L.b L.c i j μ : ℝ) ^ 2 ∂zmodDef_38 p +
          ∫ μ in matrix_linear_eq_lem_80 p, ∑ e ∈ convexMeasureDef_804 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) ^ 2 ∂zmodDef_38 p +
            ∫ μ in matrix_linear_eq_lem_80 p, ∑ i : Fin (r + 1), (convexMeasureDef_502 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂zmodDef_38 p +
              (zmodDef_38 p).real (matrix_linear_eq_lem_80 p) * ((r + 1) * (r : ℝ) ^ 2) := by
      rw [integral_add h_integrable_hyp_94 (integrable_const _), integral_add h_integrable_hyp_60 iC, integral_add h_eq_hyp_4734 iL, setIntegral_const,
        smul_eq_mul]
    have coreArithmeticDef_776 : ∫ μ in matrix_linear_eq_lem_80 p, ∑ i : Fin (r + 1), (convexMeasureDef_196 r L.a L.b L.c i j μ : ℝ) ^ 2 ∂zmodDef_38 p =
        ∑ i : Fin (r + 1), ∫ μ in matrix_linear_eq_lem_80 p, (convexMeasureDef_196 r L.a L.b L.c i j μ : ℝ) ^ 2 ∂zmodDef_38 p :=
      integral_finset_sum _ fun i _ => integrable_integral_eq_lem h_eq_hyp_1070 i j
    have eL : ∫ μ in matrix_linear_eq_lem_80 p, ∑ e ∈ convexMeasureDef_804 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1),
          (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) ^ 2 ∂zmodDef_38 p =
        ∑ e ∈ convexMeasureDef_804 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), ∫ μ in matrix_linear_eq_lem_80 p, (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) ^ 2 ∂zmodDef_38 p :=
      (integral_finset_sum _ fun e _ => integrable_finset_sum _ fun i _ => integrable_integral_eq_lem (h_mem_hyp_1354 e) i j).trans
        (Finset.sum_congr rfl fun e _ => integral_finset_sum _ fun i _ => integrable_integral_eq_lem (h_mem_hyp_1354 e) i j)
    have polynomialRingsDef_244 : ∫ μ in matrix_linear_eq_lem_80 p, ∑ i : Fin (r + 1), (convexMeasureDef_502 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂zmodDef_38 p =
        ∑ i : Fin (r + 1), ∫ μ in matrix_linear_eq_lem_80 p, (convexMeasureDef_502 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂zmodDef_38 p :=
      integral_finset_sum _ fun i _ => integrable_integral_eq_lem h_mem_hyp_1064 i j
    linarith [mul_le_mul_of_nonneg_right h_step_hyp_47430 hc0]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) => h_step_hyp_27402 j
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hswap : ∑ j ∈ Finset.range n, ∑ e ∈ convexMeasureDef_804 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1),
        ∫ μ in matrix_linear_eq_lem_80 p, (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) ^ 2 ∂zmodDef_38 p =
      ∑ e ∈ convexMeasureDef_804 (L.a : ℝ) L.lo, ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1),
        ∫ μ in matrix_linear_eq_lem_80 p, (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) ^ 2 ∂zmodDef_38 p :=
    Finset.sum_comm
  have hL : ∑ e ∈ convexMeasureDef_804 (L.a : ℝ) L.lo, primeSumPrimeDef p n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) =
      ∑ e ∈ convexMeasureDef_804 (L.a : ℝ) L.lo, ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1),
        ∫ μ in matrix_linear_eq_lem_80 p, (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) ^ 2 ∂zmodDef_38 p :=
    Finset.sum_congr rfl fun e _ => h_step_hyp_9926 _
  have hH := h_step_hyp_9926 (convexMeasureDef_196 r L.a L.b L.c)
  have hC := h_step_hyp_9926 (convexMeasureDef_502 r L.a L.lo L.b L.c B)
  unfold core_arithmetic_le_lem_5138
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1692

namespace ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1362

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38 ArtinDedekindLSeries.ConvexMeasureNs1488

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

theorem convex_measure_le_of_card_zmod_lem (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : ConvexMeasureStruct52 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → Node2)
    (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) {Δ : Type} {Z' : towerBound → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z' (y v)) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (h_eq_hyp_5036 : Indep Z Z') {B : Set ℝ} (hB : IsMeasurableZmodLtPred L B) (s : Node2) :
    norm_integral_eq_of_measurable_lem (zmodDef_202 S L r N ℓ y Z s) ^ 2 ≤
      primeSumPrimeDef p n (convexMeasureDef_196 r L.a L.b L.c) (convexMeasureDef_196 r L.a L.b L.c) +
        ∑ e ∈ convexMeasureDef_804 L.a L.lo, primeSumPrimeDef p n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) +
          primeSumPrimeDef p n (convexMeasureDef_502 r L.a L.lo L.b L.c B) (convexMeasureDef_502 r L.a L.lo L.b L.c B) +
            norm_integral_eq_of_measurable_lem (zmodDef_6 p N y (s.IsSubmoduleIffPred p)) ^ 2 + core_arithmetic_le_lem_5138 p r n := by
  have hnorm : norm_integral_eq_of_measurable_lem (zmodDef_202 S L r N ℓ y Z s) ^ 2 ≤
      ∑ j ∈ Finset.range n, primeZmodDef_44 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j +
        norm_integral_eq_of_measurable_lem (zmodDef_6 p N y (s.IsSubmoduleIffPred p)) ^ 2 := by
    have h := convex_measure_eq_of_zmod_lem_270 S hW hn IsConvexMeasureExistsPred82 h_eq_hyp_5036 N (fun _ => L.a • L.b) (fun _ => L.a • L.c)
      (fun _ => ConvexMeasureNs1076.combinatorics_graph_eq_lem_3096 L.val_fld_794 L.prop_fld_1900 L.a)
      (fun _ => ConvexMeasureNs1076.combinatorics_graph_eq_lem_3096 L.val_fld_3512 L.prop_fld_1900 L.a) ℓ hℓ hy (s.IsSubmoduleIffPred p)
    rw [zmodDef_202, ConvexMeasureNs1692.convex_measure_eq_lem_2644]
    exact h
  have hsum := ConvexMeasureNs1692.sum_le_of_card_zmod_lem_4 (r := r) hW hp L hN hB
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1362
