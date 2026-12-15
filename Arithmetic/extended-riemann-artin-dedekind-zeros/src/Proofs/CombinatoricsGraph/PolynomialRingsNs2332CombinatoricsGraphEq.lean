module
public import Proofs.CoreArithmetic.PolynomialRingsNs2332CoreArithmeticLePart2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem combinatorics_graph_eq_lem_2248 {Λ : ConvexMeasureNs412 K} {N : Finset (OnePoint K)} {s : OnePoint K} (hs : s ∉ N)
    (z : OnePoint K → M.F) (x : M.F) (ξ : ConvexMeasureNs1422 Λ M) [DecidableEq (OnePoint K)] :
    ConvexMeasureNs1422.PolynomialRingsLemmasNs (insert s N) (Function.update z s x) ξ = ConvexMeasureNs1422.PolynomialRingsLemmasNs N z ξ + ConvexMeasureNs1422.convex_measure_le_lem_46 s x ξ := by
  unfold ConvexMeasureNs1422.PolynomialRingsLemmasNs
  rw [Finset.sum_insert hs, Function.update_self]
  have h : ∑ w ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 w (Function.update z s x w) ξ = ∑ w ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 w (z w) ξ :=
    Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hs)]
  rw [h]
  ring

theorem combinatorics_graph_le_lem_2496 {L H q δ o G c : ℝ} (hL : 0 < L) (hq : 1 ≤ q) (hH : H ≤ q * L / 2) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ho : 0 ≤ o) (hqc : q * c ≤ G) (hG : L * G ≤ 2 * (1 + δ) * o * L + H * ((1 + δ) * o + c)) : c ≤ 10 * o := by
  by_contra hc
  push_neg at hc
  have polynomial_rings_eq_lem_1442 : 0 < q := by linarith
  have h1 : q * (10 * o) < q * c := mul_lt_mul_of_pos_left hc polynomial_rings_eq_lem_1442
  have h2 : 0 ≤ (q - 1) * o := mul_nonneg (by linarith) ho
  have h3 : 0 ≤ (1 - δ) * o := mul_nonneg (by linarith) ho
  have h4 : 0 ≤ q * ((1 - δ) * o) := mul_nonneg polynomial_rings_eq_lem_1442.le h3
  have hX : 0 < q * c / 2 - 2 * (1 + δ) * o - q * (1 + δ) * o / 2 := by nlinarith
  have h_le_hyp_13994 := mul_pos hL hX
  have h5 : L * (q * c) ≤ L * G := mul_le_mul_of_nonneg_left hqc hL.le
  have core_arithmetic_eq_lem_23628 : H * ((1 + δ) * o + c) ≤ q * L / 2 * ((1 + δ) * o + c) :=
    mul_le_mul_of_nonneg_right hH (by nlinarith)
  nlinarith

theorem combinatorics_graph_le_lem_1432 {L δ o o₁ N U e P h_eq_hyp_7210 h_step_hyp_31456 h_step_hyp_12720 S h_step_hyp_12522 : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ho : 0 ≤ o)
    (ho₁ : 0 ≤ o₁) (ha : δ * L * N - o ≤ h_step_hyp_12720)
    (hb : L * (δ * L) * e - (δ * L) ^ 2 * N / 2 - L * o - L ^ 2 * o₁ / 2 ≤ L * S)
    (hc : h_step_hyp_12522 ≤ δ * L * (N + (h_eq_hyp_7210 + δ ^ 2 * h_step_hyp_31456 + 2 * δ * P)) / 2) (hd : h_step_hyp_12720 + δ * S - h_step_hyp_12522 ≤ 10 * o)
    (he : h_eq_hyp_7210 ≤ N + o₁) (hf : h_step_hyp_31456 ≤ U + o₁) :
    e ≤ P + δ * (N + U) / 2 + 12 * o / (δ ^ 2 * L) + 2 * o₁ / δ := by
  have p1 := mul_le_mul_of_nonneg_left hd hL.le
  have p2 := mul_le_mul_of_nonneg_left ha hL.le
  have core_arithmetic_ne_zero_lem_70 := mul_le_mul_of_nonneg_left hb hδ.le
  have matrix_linear_le_lem_512 := mul_le_mul_of_nonneg_left hc hL.le
  have core_arithmetic_iff_lem_736 := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ δ * L * L / 2)
  have matrix_linear_eq_lem_10522 := mul_le_mul_of_nonneg_left hf (by positivity : (0 : ℝ) ≤ δ ^ 3 * L ^ 2 / 2)
  have val_fld_5902 : 0 ≤ (1 - δ) * o * L := mul_nonneg (mul_nonneg (by linarith) ho) hL.le
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have core_arithmetic_le_lem_5828 : 0 ≤ δ * L ^ 2 * o₁ * (1 - δ ^ 2 / 2) := mul_nonneg (by positivity) (by linarith)
  have key : L * (δ ^ 2 * L * e) ≤ L * (δ ^ 2 * L * (P + δ * (N + U) / 2) + 12 * o + 2 * δ * L * o₁) := by
    nlinarith
  have artin_galois_eq_lem_4406 := le_of_mul_le_mul_left key hL
  have hpos : 0 < δ ^ 2 * L := by positivity
  have h_eq_hyp_7502 : 12 * o / (δ ^ 2 * L) + 2 * o₁ / δ = (12 * o + 2 * δ * L * o₁) / (δ ^ 2 * L) := by
    field_simp
  rw [add_assoc, h_eq_hyp_7502]
  have : e - (P + δ * (N + U) / 2) ≤ (12 * o + 2 * δ * L * o₁) / (δ ^ 2 * L) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  linarith

set_option maxHeartbeats 800000 in
theorem combinatorics_graph_prop_of_card_lem_24 (V : Finset (OnePoint K)) (hV : (OnePoint.infty : OnePoint K) ∉ V) (hq : 1 ≤ V.card)
    (IsFinrankExistsPred28 HI δ : ℝ≥0) (h_step_hyp_52242 : 0 < IsFinrankExistsPred28) (h_prod_mem_hyp_26 : 0 < HI) (h_card_le_hyp_296 : (HI : ℝ) ≤ V.card * IsFinrankExistsPred28 / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {o o₁ : ℝ} (ho : 0 ≤ o) (ho₁ : 0 ≤ o₁) {T T' matrixLinearDef_1296 : M.F} (hT : FilteredRingGrading.ConvexMeasureShiftNs T T') (Fs Φ u : OnePoint K → M.F)
    (hFs : ∀ v ∈ V, matrixLinearDef_1296 ⊞₂ Fs v = T) (mvpolyPolyProdDef_8 sumDef_106 N U e : ℝ)
    (hΦ : ∀ v ∈ V, norm_integral_eq_of_measurable_lem (Φ v) ^ 2 = N) (hu : ∀ v ∈ V, norm_integral_eq_of_measurable_lem (u v) ^ 2 = U) (he : ∀ v ∈ V, e ≤ tensorLiouvilleDef_126 (Φ v) (u v))
    {ξ η : CurveReduction p M} (hξ : ξ.ConvexMeasureNs310) (hη : η.ConvexMeasureNs310) (h_step_hyp_17156 : norm_integral_eq_of_measurable_lem ξ ^ 2 ≤ N + o₁) (h_step_hyp_27326 : norm_integral_eq_of_measurable_lem η ^ 2 ≤ U + o₁)
    (h_le_hyp_9140 : HI * sumDef_106 - o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (HI • matrixLinearDef_1296) ξ - ξ.matrix_linear_le_lem_12)
    (h_le_hyp_4070 : -o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (HI • matrixLinearDef_1296) η - η.matrix_linear_le_lem_12)
    (h_mem_hyp_4274 : ∀ v ∈ V, IsFinrankExistsPred28 * mvpolyPolyProdDef_8 - o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 v (IsFinrankExistsPred28 • Fs v) ξ)
    (h_mem_hyp_4382 : ∀ v ∈ V, IsFinrankExistsPred28 * U - o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 v (IsFinrankExistsPred28 • Fs v) η)
    (h_mem_hyp_3754 : ∀ v ∈ V, (δ * IsFinrankExistsPred28 : ℝ≥0) * N - o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 v ((δ * IsFinrankExistsPred28) • Φ v) ξ)
    (h_mem_hyp_884 : ∀ v ∈ V, IsFinrankExistsPred28 * U - o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 v (IsFinrankExistsPred28 • u v) η)
    (h_step_hyp_47998 : -HI * (mvpolyPolyProdDef_8 + sumDef_106) - o ≤ HI * tensorLiouvilleDef_126 ξ (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ T'))
    (h_step_hyp_49250 : -HI * U - o ≤ HI * tensorLiouvilleDef_126 η (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ T')) :
    e ≤ tensorLiouvilleDef_126 ξ η + δ * (N + U) / 2 + 12 * o / (δ ^ 2 * IsFinrankExistsPred28) + 2 * o₁ / δ := by
  classical
  have hL : (0 : ℝ) < IsFinrankExistsPred28 := by exact_mod_cast h_step_hyp_52242
  have hH : (0 : ℝ) < HI := by exact_mod_cast h_prod_mem_hyp_26
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  have core_arithmetic_eq_lem_3242 : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
  obtain ⟨χ, h_step_hyp_9744⟩ : ∃ χ : CurveReduction p M, χ = ξ ⊞₂ δ • η := ⟨_, rfl⟩
  have hχ : χ.ConvexMeasureNs310 := h_step_hyp_9744 ▸ hξ.box (hη.smul δ)
  obtain ⟨g, hg⟩ : ∃ g : OnePoint K → M.F → ℝ,
      ∀ v z, g v z = ConvexMeasureNs1422.convex_measure_le_lem_46 v z ξ + δ * ConvexMeasureNs1422.convex_measure_le_lem_46 v z η - ConvexMeasureNs1422.convex_measure_le_lem_46 v z χ := ⟨_, fun _ _ => rfl⟩
  obtain ⟨submoduleDef_176, h_eq_hyp_7932⟩ : ∃ submoduleDef_176 : OnePoint K → M.F, ∀ v,
      g v (IsFinrankExistsPred28 • Fs v) ≤ g v (submoduleDef_176 v) ∧ g v ((δ * IsFinrankExistsPred28) • Φ v) ≤ g v (submoduleDef_176 v) :=
    ⟨fun v => if g v (IsFinrankExistsPred28 • Fs v) ≤ g v ((δ * IsFinrankExistsPred28) • Φ v) then (δ * IsFinrankExistsPred28) • Φ v else IsFinrankExistsPred28 • Fs v, fun v => by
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
  have hG : ∑ v ∈ V, g v (submoduleDef_176 v) ≤ HI * tensorLiouvilleDef_126 (χ.convex_measure_eq_lem_120 w) matrixLinearDef_1296 - HI * sumDef_106 + o + δ * o := by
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
  have h_mem_hyp_2510 : IsFinrankExistsPred28 * mvpolyPolyProdDef_8 - o + δ * (IsFinrankExistsPred28 * U - o) - g w (submoduleDef_176 w) ≤ IsFinrankExistsPred28 * tensorLiouvilleDef_126 (χ.convex_measure_eq_lem_120 w) (Fs w) := by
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
  have hlip := ConvexMeasureNs1422.matrix_linear_le_lem_2242 η w (IsFinrankExistsPred28 • u w) ((δ * IsFinrankExistsPred28) • Φ w)
  have has_deriv_eq_lem_62 : dist (IsFinrankExistsPred28 • u w) ((δ * IsFinrankExistsPred28) • Φ w) ^ 2 ≤ (IsFinrankExistsPred28 : ℝ) ^ 2 * U + ((δ : ℝ) * IsFinrankExistsPred28) ^ 2 * N -
      2 * IsFinrankExistsPred28 * (δ * IsFinrankExistsPred28) * e := by
    rw [abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, convex_measure_le_lem_1476, mul_pow, mul_pow, hu w hw, hΦ w hw, convex_measure_eq_lem_500 (u w)]
    push_cast
    have := he w hw
    have h0 : (0 : ℝ) ≤ IsFinrankExistsPred28 * (δ * IsFinrankExistsPred28) := by positivity
    linarith [mul_le_mul_of_nonneg_left (he w hw) h0]
  have h_le_hyp_522 := sq_nonneg (dist (IsFinrankExistsPred28 • u w) ((δ * IsFinrankExistsPred28) • Φ w) - IsFinrankExistsPred28 * norm_integral_eq_of_measurable_lem η)
  have r1 := mul_le_mul_of_nonneg_left hlip hL.le
  have r2 := mul_le_mul_of_nonneg_left (h_mem_hyp_884 w hw) hL.le
  have matrix_linear_le_lem_238 := mul_le_mul_of_nonneg_left h_step_hyp_27326 (sq_nonneg (IsFinrankExistsPred28 : ℝ))
  have h_step_hyp_55330 : IsFinrankExistsPred28 * (δ * IsFinrankExistsPred28) * e - (δ * IsFinrankExistsPred28) ^ 2 * N / 2 - IsFinrankExistsPred28 * o - IsFinrankExistsPred28 ^ 2 * o₁ / 2 ≤
      (IsFinrankExistsPred28 : ℝ) * ConvexMeasureNs1422.convex_measure_le_lem_46 w ((δ * IsFinrankExistsPred28) • Φ w) η := by
    linarith
  have hcf := ConvexMeasureNs1422.convex_measure_le_lem_3826 χ w ((δ * IsFinrankExistsPred28) • Φ w)
  rw [convex_measure_eq_lem_1146] at hcf
  have hcs := (le_abs_self _).trans (abs_le_lem_606 (Φ w) (χ.convex_measure_eq_lem_120 w))
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_4080] at hcs
  have hQ : norm_integral_eq_of_measurable_lem χ ^ 2 = norm_integral_eq_of_measurable_lem ξ ^ 2 + (δ : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem η ^ 2 + 2 * δ * tensorLiouvilleDef_126 ξ η := by
    rw [h_step_hyp_9744, CoreArithmeticNs3666.convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064]
    ring
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ δ * IsFinrankExistsPred28 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcs matrix_linear_exists_lem_1318
  have ham := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (norm_integral_eq_of_measurable_lem (Φ w)) (norm_integral_eq_of_measurable_lem χ)) matrix_linear_exists_lem_1318
  have h_step_hyp_42600 : ConvexMeasureNs1422.convex_measure_le_lem_46 w ((δ * IsFinrankExistsPred28) • Φ w) χ ≤
      δ * IsFinrankExistsPred28 * (N + (norm_integral_eq_of_measurable_lem ξ ^ 2 + δ ^ 2 * norm_integral_eq_of_measurable_lem η ^ 2 + 2 * δ * tensorLiouvilleDef_126 ξ η)) / 2 := by
    push_cast at hcf
    rw [hQ, hΦ w hw] at ham
    linarith
  exact combinatorics_graph_le_lem_1432 hL hd core_arithmetic_eq_lem_3242 ho ho₁ ha h_step_hyp_55330 h_step_hyp_42600 (by linarith) h_step_hyp_17156 h_step_hyp_27326

end AnalyticZeroFree.Field.PolynomialRingsNs2332
