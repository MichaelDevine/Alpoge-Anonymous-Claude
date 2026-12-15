module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs176
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

theorem artin_galois_eq_lem_9882 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (a b : X) :
    tensorLiouvilleDef_126 a (a ⊞₂ b) + tensorLiouvilleDef_126 b (a ⊞₂ b) = norm_integral_eq_of_measurable_lem (a ⊞₂ b) ^ 2 := by
  have h1 : dist a (a ⊞₂ b) = norm_integral_eq_of_measurable_lem b := CoreArithmeticNs3666.convex_measure_le_lem_3588 a b
  have h2 : dist b (a ⊞₂ b) = norm_integral_eq_of_measurable_lem a := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090 a b]
    exact CoreArithmeticNs3666.convex_measure_le_lem_3588 b a
  unfold CoreArithmeticNs3666.tensorLiouvilleDef_126
  rw [h1, h2]
  ring

theorem artin_galois_le_lem_1942 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (a b c : X) (K ε : ℝ)
    (ha : norm_integral_eq_of_measurable_lem a ≤ K) (hb : norm_integral_eq_of_measurable_lem b ≤ K) (hc : norm_integral_eq_of_measurable_lem c ≤ K) (hd : dist (a ⊞₂ b) c ≤ ε) :
    tensorLiouvilleDef_126 a a + tensorLiouvilleDef_126 b b + 2 * tensorLiouvilleDef_126 a b + tensorLiouvilleDef_126 c c - 2 * tensorLiouvilleDef_126 c a - 2 * tensorLiouvilleDef_126 c b ≤ 8 * K * ε := by
  have coreArithmeticDef_2274 := artin_galois_eq_lem_9882 a b
  have hsq := CoreArithmeticNs3666.convex_measure_le_lem_3988 a b
  have e1 := abs_le.mp (CoreArithmeticNs3666.abs_le_lem_896 a (a ⊞₂ b) c)
  have e2 := abs_le.mp (CoreArithmeticNs3666.abs_le_lem_896 b (a ⊞₂ b) c)
  have hca := CoreArithmeticNs3666.convex_measure_eq_lem_500 c a
  have hcb := CoreArithmeticNs3666.convex_measure_eq_lem_500 c b
  have hsa := CoreArithmeticNs3666.convex_measure_eq_zero_lem_266 a
  have finrank_le_lem_260 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_266 b
  have mvpoly_poly_supp_mem_lem_114 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_266 c
  have sum_le_lem_288 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 a
  have nb := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 b
  have core_arithmetic_le_lem_4224 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 c
  have deriv_norm_integral_le_lem := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (a ⊞₂ b)
  have hε : 0 ≤ ε := le_trans dist_nonneg hd
  have hK : 0 ≤ K := le_trans sum_le_lem_288 ha
  have hs : norm_integral_eq_of_measurable_lem (a ⊞₂ b) ≤ norm_integral_eq_of_measurable_lem a + norm_integral_eq_of_measurable_lem b := by
    show dist (a ⊞₂ b) 0 ≤ dist a 0 + dist b 0
    have h := CoreArithmeticNs3666.convex_measure_eq_lem_7224 a b 0 0
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_2852] at h
    exact h
  have hcs : norm_integral_eq_of_measurable_lem c ≤ norm_integral_eq_of_measurable_lem (a ⊞₂ b) + ε := by
    show dist c 0 ≤ dist (a ⊞₂ b) 0 + ε
    have h := dist_triangle c (a ⊞₂ b) 0
    rw [dist_comm c (a ⊞₂ b)] at h
    linarith
  have m1 : norm_integral_eq_of_measurable_lem a * dist (a ⊞₂ b) c ≤ K * ε := mul_le_mul ha hd dist_nonneg hK
  have log_sum_prod_exists_lem : norm_integral_eq_of_measurable_lem b * dist (a ⊞₂ b) c ≤ K * ε := mul_le_mul hb hd dist_nonneg hK
  have p1 : 0 ≤ (ε - (norm_integral_eq_of_measurable_lem c - norm_integral_eq_of_measurable_lem (a ⊞₂ b))) * (norm_integral_eq_of_measurable_lem c + norm_integral_eq_of_measurable_lem (a ⊞₂ b)) :=
    mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ ε * (3 * K - (norm_integral_eq_of_measurable_lem c + norm_integral_eq_of_measurable_lem (a ⊞₂ b))) := mul_nonneg hε (by linarith)
  have core_arithmetic_ne_zero_lem_70 : 0 ≤ K * ε := mul_nonneg hK hε
  nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_1790 (w : Quantitative.CombinatoricsGraphNs232 L) {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type}
    [∀ i, Fintype (Γ i)] [∀ i, DecidableEq (Γ i)] (X : ∀ i, towerBound → Γ i) (hX : MatrixLinearNs1134 (fun o i => X i o))
    (a b c : ν → w.W.M.F) (K ε : ℝ) (ha : ∀ i, ConvexMeasureConeNs14 (a i)) (hb : ∀ i, ConvexMeasureConeNs14 (b i)) (hc : ∀ i, ConvexMeasureConeNs14 (c i))
    (matrix_eq_lem_2288 : ∀ i, ConvexMeasureConeNs2 (X i) (a i)) (hfb : ∀ i, ConvexMeasureConeNs2 (X i) (b i)) (hfc : ∀ i, ConvexMeasureConeNs2 (X i) (c i))
    (hna : ∀ i, norm_integral_eq_of_measurable_lem (a i) ≤ K) (hnb : ∀ i, norm_integral_eq_of_measurable_lem (b i) ≤ K) (hnc : ∀ i, norm_integral_eq_of_measurable_lem (c i) ≤ K)
    (hd : ∀ i, dist (a i ⊞₂ b i) (c i) ≤ ε) :
    dist (core_arithmetic_prop_lem_1546 Finset.univ a ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ b) (core_arithmetic_prop_lem_1546 Finset.univ c) ^ 2 ≤
      8 * Fintype.card ν * K * ε := by
  have h_step_hyp_46682 := ArtinDedekindLSeries.ArtinGaloisNs36.sum_mem_lem_1902 hX a a ha ha matrix_eq_lem_2288 matrix_eq_lem_2288
  have h_nat_deg_eq_hyp_30 := ArtinDedekindLSeries.ArtinGaloisNs36.sum_mem_lem_1902 hX b b hb hb hfb hfb
  have h_step_hyp_31332 := ArtinDedekindLSeries.ArtinGaloisNs36.sum_mem_lem_1902 hX c c hc hc hfc hfc
  have hAB := ArtinDedekindLSeries.ArtinGaloisNs36.sum_mem_lem_1902 hX a b ha hb matrix_eq_lem_2288 hfb
  have hCA := ArtinDedekindLSeries.ArtinGaloisNs36.sum_mem_lem_1902 hX c a hc ha hfc matrix_eq_lem_2288
  have hCB := ArtinDedekindLSeries.ArtinGaloisNs36.sum_mem_lem_1902 hX c b hc hb hfc hfb
  have prod_prop_lem := CoreArithmeticNs3666.convex_measure_le_lem_3684 (core_arithmetic_prop_lem_1546 Finset.univ c) (core_arithmetic_prop_lem_1546 Finset.univ a) (core_arithmetic_prop_lem_1546 Finset.univ b)
  have hsplit := CoreArithmeticNs3666.abs_le_lem_16 (core_arithmetic_prop_lem_1546 Finset.univ a ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ b) (core_arithmetic_prop_lem_1546 Finset.univ c)
  have hn := CoreArithmeticNs3666.convex_measure_le_lem_3988 (core_arithmetic_prop_lem_1546 Finset.univ a) (core_arithmetic_prop_lem_1546 Finset.univ b)
  have hsA := CoreArithmeticNs3666.convex_measure_eq_zero_lem_266 (core_arithmetic_prop_lem_1546 Finset.univ a)
  have hsB := CoreArithmeticNs3666.convex_measure_eq_zero_lem_266 (core_arithmetic_prop_lem_1546 Finset.univ b)
  have hsC := CoreArithmeticNs3666.convex_measure_eq_zero_lem_266 (core_arithmetic_prop_lem_1546 Finset.univ c)
  have abs_eq_lem_1044 := CoreArithmeticNs3666.convex_measure_eq_lem_500 (core_arithmetic_prop_lem_1546 Finset.univ a ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ b) (core_arithmetic_prop_lem_1546 Finset.univ c)
  have h_abs_hyp_36 : ∑ i, (tensorLiouvilleDef_126 (a i) (a i) + tensorLiouvilleDef_126 (b i) (b i) + 2 * tensorLiouvilleDef_126 (a i) (b i) + tensorLiouvilleDef_126 (c i) (c i) -
      2 * tensorLiouvilleDef_126 (c i) (a i) - 2 * tensorLiouvilleDef_126 (c i) (b i)) ≤ ∑ _i : ν, 8 * K * ε :=
    Finset.sum_le_sum fun i _ => artin_galois_le_lem_1942 (a i) (b i) (c i) K ε (hna i) (hnb i) (hnc i) (hd i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at h_abs_hyp_36
  rw [← h_step_hyp_46682, ← h_nat_deg_eq_hyp_30, ← h_step_hyp_31332, ← hAB, ← hCA, ← hCB] at h_abs_hyp_36
  nlinarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs176

end
