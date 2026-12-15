module
public import Proofs.CombinatoricsGraph.PolynomialRingsNs2332CombinatoricsGraphEq

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ArtinDedekindLSeries.ArtinGaloisNs66
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field.PolynomialRingsNs2332

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

set_option maxHeartbeats 800000 in
theorem combinatorics_graph_prop_of_card_lem_20 (V : Finset (OnePoint K)) (hV : (OnePoint.infty : OnePoint K) ∉ V) (hq : 1 ≤ V.card)
    (IsFinrankExistsPred28 HI δ a₀ : ℝ≥0) (h_step_hyp_52242 : 0 < IsFinrankExistsPred28) (h_prod_mem_hyp_26 : 0 < HI) (h_card_le_hyp_296 : (HI : ℝ) ≤ V.card * IsFinrankExistsPred28 / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ha₀ : 0 < a₀) (h_le_hyp_13768 : a₀ ≤ IsFinrankExistsPred28)
    {o o₁ : ℝ} (ho : 0 ≤ o) (ho₁ : 0 ≤ o₁) {T T' matrixLinearDef_1296 : M.F} (hT : FilteredRingGrading.ConvexMeasureShiftNs T T') (Fs Φ u : OnePoint K → M.F)
    (hFs : ∀ v ∈ V, matrixLinearDef_1296 ⊞₂ Fs v = T) (mvpolyPolyProdDef_8 sumDef_106 mX' mY' N U e : ℝ)
    (hΦ : ∀ v ∈ V, norm_integral_eq_of_measurable_lem (Φ v) ^ 2 = N) (hu : ∀ v ∈ V, norm_integral_eq_of_measurable_lem (u v) ^ 2 = U) (he : ∀ v ∈ V, e ≤ tensorLiouvilleDef_126 (Φ v) (u v))
    {ξ η : CurveReduction p M} (hξ : ξ.ConvexMeasureNs310) (hη : η.ConvexMeasureNs310) (h_step_hyp_17156 : norm_integral_eq_of_measurable_lem ξ ^ 2 ≤ N + o₁) (h_step_hyp_27326 : norm_integral_eq_of_measurable_lem η ^ 2 ≤ U + o₁)
    (h_le_hyp_9140 : HI * sumDef_106 - o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (HI • matrixLinearDef_1296) ξ - ξ.matrix_linear_le_lem_12)
    (h_le_hyp_4070 : HI * mY' - o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (HI • matrixLinearDef_1296) η - η.matrix_linear_le_lem_12)
    (h_mem_hyp_4274 : ∀ v ∈ V, IsFinrankExistsPred28 * mvpolyPolyProdDef_8 - o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 v (IsFinrankExistsPred28 • Fs v) ξ)
    (h_mem_hyp_4382 : ∀ v ∈ V, IsFinrankExistsPred28 * mX' - o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 v (IsFinrankExistsPred28 • Fs v) η)
    (h_mem_hyp_3754 : ∀ v ∈ V, (δ * a₀ : ℝ≥0) * N - o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 v ((δ * a₀) • Φ v) ξ)
    (h_mem_hyp_884 : ∀ v ∈ V, a₀ * U - o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 v (a₀ • u v) η)
    (h_step_hyp_47998 : -HI * (mvpolyPolyProdDef_8 + sumDef_106) - o ≤ HI * tensorLiouvilleDef_126 ξ (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ T'))
    (h_step_hyp_49250 : -HI * (mX' + mY') - o ≤ HI * tensorLiouvilleDef_126 η (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ T')) :
    e ≤ tensorLiouvilleDef_126 ξ η + δ * (N + U) / 2 + 12 * o / (δ ^ 2 * a₀) + 2 * o₁ / δ := by
  classical
  have hL : (0 : ℝ) < IsFinrankExistsPred28 := by exact_mod_cast h_step_hyp_52242
  have hH : (0 : ℝ) < HI := by exact_mod_cast h_prod_mem_hyp_26
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  have core_arithmetic_eq_lem_3242 : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
  have h_ne_zero_hyp_1368 : (0 : ℝ) < a₀ := by exact_mod_cast ha₀
  obtain ⟨χ, h_step_hyp_9744⟩ : ∃ χ : CurveReduction p M, χ = ξ ⊞₂ δ • η := ⟨_, rfl⟩
  have hχ : χ.ConvexMeasureNs310 := h_step_hyp_9744 ▸ hξ.box (hη.smul δ)
  obtain ⟨g, hg⟩ : ∃ g : OnePoint K → M.F → ℝ,
      ∀ v z, g v z = ConvexMeasureNs1422.convex_measure_le_lem_46 v z ξ + δ * ConvexMeasureNs1422.convex_measure_le_lem_46 v z η - ConvexMeasureNs1422.convex_measure_le_lem_46 v z χ := ⟨_, fun _ _ => rfl⟩
  obtain ⟨submoduleDef_176, h_eq_hyp_7932⟩ : ∃ submoduleDef_176 : OnePoint K → M.F, ∀ v,
      g v (IsFinrankExistsPred28 • Fs v) ≤ g v (submoduleDef_176 v) ∧ g v ((δ * a₀) • Φ v) ≤ g v (submoduleDef_176 v) :=
    ⟨fun v => if g v (IsFinrankExistsPred28 • Fs v) ≤ g v ((δ * a₀) • Φ v) then (δ * a₀) • Φ v else IsFinrankExistsPred28 • Fs v, fun v => by
      dsimp only
      split_ifs with h
      exacts [⟨h, le_rfl⟩, ⟨le_rfl, (not_le.mp h).le⟩]⟩
  have coeff_ne_zero_of_val_lem : V.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hw, artin_galois_exists_of_submodule_matrix_lem⟩ := V.exists_min_image (fun v => g v (submoduleDef_176 v)) coeff_ne_zero_of_val_lem
  have hqc : (V.card : ℝ) * g w (submoduleDef_176 w) ≤ ∑ v ∈ V, g v (submoduleDef_176 v) := by
    have := Finset.card_nsmul_le_sum V (fun v => g v (submoduleDef_176 v)) (g w (submoduleDef_176 w)) artin_galois_exists_of_submodule_matrix_lem
    rwa [nsmul_eq_mul] at this
  have hsum : ∑ v ∈ V, g v (submoduleDef_176 v) = ∑ v ∈ V, ConvexMeasureNs1422.convex_measure_le_lem_46 v (submoduleDef_176 v) ξ + δ * ∑ v ∈ V, ConvexMeasureNs1422.convex_measure_le_lem_46 v (submoduleDef_176 v) η -
      ∑ v ∈ V, ConvexMeasureNs1422.convex_measure_le_lem_46 v (submoduleDef_176 v) χ := by
    simp only [hg, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hb := ConvexMeasureNs1422.convex_measure_le_lem_2942 (insert OnePoint.infty V) (Function.update submoduleDef_176 OnePoint.infty (HI • matrixLinearDef_1296)) hξ (hη.smul δ)
  rw [← h_step_hyp_9744, ConvexMeasureNs1422.sum_mem_lem_910] at hb
  simp only [combinatorics_graph_eq_lem_2248 hV] at hb
  unfold ConvexMeasureNs1422.PolynomialRingsLemmasNs at hb
  have h1 := core_arithmetic_le_lem_5810 p OnePoint.infty w (HI • matrixLinearDef_1296) hχ
  rw [convex_measure_eq_lem_5064] at h1
  have h_eq_hyp_7638 := mul_le_mul_of_nonneg_left h_le_hyp_4070 hd.le
  have hG : ∑ v ∈ V, g v (submoduleDef_176 v) ≤ HI * tensorLiouvilleDef_126 (χ.convex_measure_eq_lem_120 w) matrixLinearDef_1296 - HI * sumDef_106 - δ * (HI * mY') + o + δ * o := by
    rw [hsum]
    linarith
  have hA := CoreArithmeticNs3666.convex_measure_le_lem_3684 (χ.convex_measure_eq_lem_120 w) matrixLinearDef_1296 (Fs w)
  rw [hFs w hw] at hA
  have hC := hT.convex_measure_iff_lem_230 (χ.convex_measure_eq_lem_120 w)
  have hD := ConvexMeasureNs1422.convex_measure_le_lem_186 χ (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ T') w
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_5472] at hD
  have hE := CoreArithmeticNs3666.convex_measure_le_lem_3684 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ T') ξ (δ • η)
  rw [← h_step_hyp_9744, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ T') ξ, convex_measure_eq_lem_500 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ T') η, convex_measure_eq_lem_500 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ T') χ] at hE
  have hB := ConvexMeasureNs1422.convex_measure_le_lem_3826 χ w (IsFinrankExistsPred28 • Fs w)
  rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_500 (Fs w)] at hB
  have h_step_hyp_46626 := (h_eq_hyp_7932 w).1
  rw [hg] at h_step_hyp_46626
  have core_arithmetic_eq_lem_9840 := mul_le_mul_of_nonneg_left (h_mem_hyp_4382 w hw) hd.le
  have h_mem_hyp_2510 : IsFinrankExistsPred28 * mvpolyPolyProdDef_8 - o + δ * (IsFinrankExistsPred28 * mX' - o) - g w (submoduleDef_176 w) ≤ IsFinrankExistsPred28 * tensorLiouvilleDef_126 (χ.convex_measure_eq_lem_120 w) (Fs w) := by
    linarith [h_mem_hyp_4274 w hw]
  have h_eq_hyp_822 : tensorLiouvilleDef_126 (χ.convex_measure_eq_lem_120 w) matrixLinearDef_1296 ≤ -tensorLiouvilleDef_126 ξ (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ T') - δ * tensorLiouvilleDef_126 η (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ T') - tensorLiouvilleDef_126 (χ.convex_measure_eq_lem_120 w) (Fs w) := by
    linarith
  have witt_subspace_eq_lem_336 := mul_le_mul_of_nonneg_left hG hL.le
  have core_arithmetic_exists_lem_182 := mul_le_mul_of_nonneg_left h_eq_hyp_822 (mul_pos hL hH).le
  have matrix_linear_ne_zero_lem_334 := mul_le_mul_of_nonneg_left h_step_hyp_47998 hL.le
  have core_arithmetic_exists_lem_1208 := mul_le_mul_of_nonneg_left h_step_hyp_49250 (mul_pos hL hd).le
  have polynomial_rings_eq_lem_2634 := mul_le_mul_of_nonneg_left h_mem_hyp_2510 hH.le
  have h_eq_hyp_322 : (IsFinrankExistsPred28 : ℝ) * ∑ v ∈ V, g v (submoduleDef_176 v) ≤
      2 * (1 + δ) * o * IsFinrankExistsPred28 + HI * ((1 + δ) * o + g w (submoduleDef_176 w)) := by
    linarith
  have h_step_hyp_22396 : g w (submoduleDef_176 w) ≤ 10 * o :=
    combinatorics_graph_le_lem_2496 hL (by exact_mod_cast hq) h_card_le_hyp_296 hd.le core_arithmetic_eq_lem_3242 ho hqc h_eq_hyp_322
  have hgt := (h_eq_hyp_7932 w).2
  rw [hg] at hgt
  have ha := h_mem_hyp_3754 w hw
  push_cast at ha
  have hlip := ConvexMeasureNs1422.matrix_linear_le_lem_2242 η w (a₀ • u w) ((δ * a₀) • Φ w)
  have has_deriv_eq_lem_62 : dist (a₀ • u w) ((δ * a₀) • Φ w) ^ 2 ≤ (a₀ : ℝ) ^ 2 * U + ((δ : ℝ) * a₀) ^ 2 * N -
      2 * a₀ * (δ * a₀) * e := by
    rw [abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, convex_measure_le_lem_1476, mul_pow, mul_pow, hu w hw, hΦ w hw, convex_measure_eq_lem_500 (u w)]
    push_cast
    have := he w hw
    have h0 : (0 : ℝ) ≤ a₀ * (δ * a₀) := by positivity
    linarith [mul_le_mul_of_nonneg_left (he w hw) h0]
  have h_le_hyp_522 := sq_nonneg (dist (a₀ • u w) ((δ * a₀) • Φ w) - a₀ * norm_integral_eq_of_measurable_lem η)
  have r1 := mul_le_mul_of_nonneg_left hlip h_ne_zero_hyp_1368.le
  have r2 := mul_le_mul_of_nonneg_left (h_mem_hyp_884 w hw) h_ne_zero_hyp_1368.le
  have matrix_linear_le_lem_238 := mul_le_mul_of_nonneg_left h_step_hyp_27326 (sq_nonneg (a₀ : ℝ))
  have h_step_hyp_55330 : a₀ * (δ * a₀) * e - (δ * a₀) ^ 2 * N / 2 - a₀ * o - a₀ ^ 2 * o₁ / 2 ≤
      (a₀ : ℝ) * ConvexMeasureNs1422.convex_measure_le_lem_46 w ((δ * a₀) • Φ w) η := by
    linarith
  have hcf := ConvexMeasureNs1422.convex_measure_le_lem_3826 χ w ((δ * a₀) • Φ w)
  rw [convex_measure_eq_lem_1146] at hcf
  have hcs := (le_abs_self _).trans (abs_le_lem_606 (Φ w) (χ.convex_measure_eq_lem_120 w))
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_4080] at hcs
  have hQ : norm_integral_eq_of_measurable_lem χ ^ 2 = norm_integral_eq_of_measurable_lem ξ ^ 2 + (δ : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem η ^ 2 + 2 * δ * tensorLiouvilleDef_126 ξ η := by
    rw [h_step_hyp_9744, CoreArithmeticNs3666.convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064]
    ring
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ δ * a₀ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcs matrix_linear_exists_lem_1318
  have ham := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (norm_integral_eq_of_measurable_lem (Φ w)) (norm_integral_eq_of_measurable_lem χ)) matrix_linear_exists_lem_1318
  have h_step_hyp_42600 : ConvexMeasureNs1422.convex_measure_le_lem_46 w ((δ * a₀) • Φ w) χ ≤
      δ * a₀ * (N + (norm_integral_eq_of_measurable_lem ξ ^ 2 + δ ^ 2 * norm_integral_eq_of_measurable_lem η ^ 2 + 2 * δ * tensorLiouvilleDef_126 ξ η)) / 2 := by
    push_cast at hcf
    rw [hQ, hΦ w hw] at ham
    linarith
  exact combinatorics_graph_le_lem_1432 h_ne_zero_hyp_1368 hd core_arithmetic_eq_lem_3242 ho ho₁ ha h_step_hyp_55330 h_step_hyp_42600 (by linarith) h_step_hyp_17156 h_step_hyp_27326

end ArtinDedekindLSeries.ArtinGaloisNs66
