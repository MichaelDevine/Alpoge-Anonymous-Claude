module
public import Proofs.ConvexMeasure.FilterConvexMeasure206
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasure428
public import Proofs.CoreArithmetic.CoreArithmeticNs1810LogSumLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeMvpolyPolySum
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs470

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem convex_measure_prop_lem_280 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {x : w.A.M.F} {R D e : ℝ} (h : w.ConvexMeasureNs14 x R D e) (c : ℝ≥0) :
    w.ConvexMeasureNs14 (c • x) (c * R) (c * D) (c * e) := by
  obtain ⟨y, hy, hd⟩ := h
  refine ⟨c • y, IsRat.smul w.witt_subspace_eq_of_mvpoly_poly_lem_350 hy c, ?_⟩
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  exact mul_le_mul_of_nonneg_left hd c.2

theorem convex_measure_prop_of_card_lem_10 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] (x : σ → w.A.M.F) (c : σ → ℝ≥0)
    (K : ℝ≥0) (hK : 1 ≤ K) (hc : ∀ i, c i ≤ K) (ω : ConvexMeasureNs10) {G e₀ : ℝ} (hG : 1 ≤ G) (he₀ : 0 < e₀)
    (witt_subspace_eq_lem_1574 : (K : ℝ) * e₀ ≤ 1) (hx0 : ∀ i, (x i).integrable_integral_eq_of_tendsto_lem = 0) (hx : ∀ i, w.ConvexMeasureNs14 (x i) G G e₀)
    (hΛ : 8 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) * ((Fintype.card σ + 1 : ℕ) : ℝ) ^ 3 *
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) / (K * e₀))) / 1 ^ 3 ≤ ω.Λ) :
    w.ConvexMeasureNs14 (core_arithmetic_prop_lem_1546 Finset.univ fun i => c i • x i)
      (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)))
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) / (K * e₀)))
      (20 * ((Fintype.card σ + 1 : ℕ) : ℝ) * (K * e₀)) := by
  have hK0 : (0 : ℝ≥0) < K := lt_of_lt_of_le one_pos hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hcx : (fun i => c i • x i) = fun i => (c i / K) • (K • x i) := by
    funext i
    rw [smul_smul, div_mul_cancel₀ _ hK0.ne']
  rw [hcx]
  refine (AnalyticZeroFree.CombinatoricsGraphNs232.convex_measure_eq_of_log_card_lem_10 w Finset.univ (N := Fintype.card σ + 1) (by simp) (by omega)
    (fun i => K • x i) (fun i => c i / K) ω (R₀ := K * G) (B₀ := K * G) (e₀ := K * e₀) (e₁ := 1)
    (fun i _ => by rw [FilteredRingGrading.integral_le_lem_12, hx0 i, mul_zero])
    (fun i _ => convex_measure_prop_lem_280 (hx i) K)
    (fun i _ => by rw [div_le_one hK0]; exact hc i)
    (by nlinarith) (by positivity) (by positivity) witt_subspace_eq_lem_1574 one_pos rfl hΛ).1

theorem convex_measure_prop_of_card_lem_6 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) a) (c : σ → ℝ≥0) (K : ℝ≥0) (hK : 1 ≤ K)
    (hc : ∀ i, c i ≤ K) {e₀ : ℝ} (he₀ : 0 < e₀) (hee : sc.e ≤ e₀) (witt_subspace_eq_lem_1574 : (K : ℝ) * e₀ ≤ 1)
    (hΛ : 8 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) * ((Fintype.card σ + 1 : ℕ) : ℝ) ^ 3 *
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) / (K * e₀))) / 1 ^ 3 ≤ sc.ω.Λ) :
    PolynomialRingsNs52.WittSubspaceNs42 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.smul (c α) (J α).toArtinGaloisNs814.toConvexMeasureNs1988)
      (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)))
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) / (K * e₀)))
      (20 * ((Fintype.card σ + 1 : ℕ) : ℝ) * (K * e₀)) := by
  intro X hX
  have h_step_hyp_5936 : ∀ α, MatrixLinearNs1134 (fun o => X o α) := AnalyticZeroFree.convex_measure_prop_of_zmod_lem_206 (X := fun α o => X o α) hX
  have hG : (1 : ℝ) ≤ sc.G := by linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844]
  exact convex_measure_prop_of_card_lem_10 (fun α => (J α).Y fun o => X o α) c K hK hc sc.ω hG he₀ witt_subspace_eq_lem_1574
    (fun α => (J α).mean _ (h_step_hyp_5936 α)) (fun α => CombinatoricsGraphNs232.ConvexMeasureNs14.mono w ((J α).approx _ (h_step_hyp_5936 α)) le_rfl le_rfl hee) hΛ

open PlacedTensorLiouville.ConvexMeasureNs2026 in
theorem sum_le_lem_432 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (hasDerivDef_8 : Fin 3 → w.A.M.F) (R₀ : ℕ)
    (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (hasDerivDef_8 v) R₀), (∀ v, w.A.ConvexMeasureReductionNs2 (hasDerivDef_8 v)) → 1 ≤ R₀ →
    w.d.D ((PolynomialRingsNs52.injDef_72 inj_eq_lem_582 hasDerivDef_8 R₀ hz).matrixLinearDef_38.convex_measure_eq_lem_120 ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) ≤
      ∑ v, w.d.D (hasDerivDef_8 v) + C * (R₀ : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950.log_inj_abs_le_lem_4
  refine ⟨45 * max C 0, by positivity, fun w hasDerivDef_8 R₀ hz hfin hR => ?_⟩
  let E : MatrixLinearNs110.WittSubspaceNs624 w.A 3 := AnalyticZeroFree.matrixDetDef_88 (fun v => PolynomialRingsNs52.matrixDef_26 ((![0, 1, 2] : Fin 3 → ℤ) v))
    (fun v => PolynomialRingsNs52.det_inj_ne_zero_lem_2 _) (PolynomialRingsNs52.convex_measure_ne_of_inj_lem inj_eq_lem_582) hasDerivDef_8 R₀ hz hfin
    (Finset.univ.sup fun v => matrixMatrixDef_2 (PolynomialRingsNs52.matrixDef_26 ((![0, 1, 2] : Fin 3 → ℤ) v)))
    (fun v => Finset.le_sup (f := fun v => matrixMatrixDef_2 (PolynomialRingsNs52.matrixDef_26 ((![0, 1, 2] : Fin 3 → ℤ) v)))
      (Finset.mem_univ v))
  have hoff : E.MatrixLinearNs2764 ((1 : ℚ), (0 : ℚ)) := by
    refine ⟨by simp, fun v => ?_⟩
    rw [convex_measure_eq_of_matrix_lem_70 E.toData2 (fun v => E.cast v)]
    simp [mvpolyPolySumDef_34, E, AnalyticZeroFree.matrixDetDef_88, PolynomialRingsNs52.matrixDef_26]
  have key := hC w.A w.d 3 E ![0, 1, 2] 2 R₀ (by norm_num) inj_eq_lem_582 (by norm_num)
    (fun v => by fin_cases v <;> simp) (fun v => rfl) (fun v => rfl) hR
  have hE : PolynomialRingsNs52.injDef_72 inj_eq_lem_582 hasDerivDef_8 R₀ hz = E.toData2 := rfl
  simp only [Int.cast_one, Int.cast_zero]
  rw [hE, ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 E.toData2 hoff]
  have hn : ∀ v, norm_integral_eq_of_measurable_lem (E.z v) ≤ R₀ := fun v =>
    ConvexMeasureNs2096.convex_measure_le_lem_708 w.A.mass (by positivity) (AnalyticZeroFree.matrix_linear_le_lem_470 (hz v))
  have hS2 : ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 ≤ 3 * (R₀ : ℝ) ^ 2 := by
    calc ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 ≤ ∑ _v : Fin 3, (R₀ : ℝ) ^ 2 :=
          Finset.sum_le_sum fun v _ => pow_le_pow_left₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (hn v) 2
      _ = 3 * (R₀ : ℝ) ^ 2 := by simp
  have hS0 : 0 ≤ ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => by positivity
  have hR1 : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR
  have h_lt_hyp_74 : Real.log (2 * ((2 : ℕ) : ℝ)) ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * ((2 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢
    linarith
  have h_log_le_hyp_830 : 0 ≤ Real.log (2 * ((2 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
  have h_le_hyp_9492 : Real.log (2 * ((3 : ℕ) : ℝ) * R₀) ≤ 6 * R₀ := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * ((3 : ℕ) : ℝ) * R₀ by positivity)
    norm_num at this ⊢
    linarith
  have h_log_le_hyp_1126 : 0 ≤ Real.log (2 * ((3 : ℕ) : ℝ) * R₀) := Real.log_nonneg (by push_cast; nlinarith)
  have val_fld_5594 : 0 ≤ max C 0 := le_max_right _ _
  have t1 : C * ((3 : ℕ) : ℝ) * Real.log (2 * ((2 : ℕ) : ℝ)) * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 ≤
      max C 0 * 3 * 3 * (3 * (R₀ : ℝ) ^ 2) := by
    calc C * ((3 : ℕ) : ℝ) * Real.log (2 * ((2 : ℕ) : ℝ)) * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2
        ≤ max C 0 * ((3 : ℕ) : ℝ) * Real.log (2 * ((2 : ℕ) : ℝ)) * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 := by
          gcongr
          exact le_max_left _ _
      _ ≤ max C 0 * 3 * 3 * (3 * (R₀ : ℝ) ^ 2) := by
          push_cast
          gcongr
          have := h_lt_hyp_74
          norm_num at this ⊢
          linarith
  have t2 : C * ((3 : ℕ) : ℝ) * R₀ * Real.log (2 * ((3 : ℕ) : ℝ) * R₀) ≤
      max C 0 * 3 * R₀ * (6 * R₀) := by
    calc C * ((3 : ℕ) : ℝ) * R₀ * Real.log (2 * ((3 : ℕ) : ℝ) * R₀)
        ≤ max C 0 * ((3 : ℕ) : ℝ) * R₀ * Real.log (2 * ((3 : ℕ) : ℝ) * R₀) := by
          gcongr
          exact le_max_left _ _
      _ ≤ max C 0 * 3 * R₀ * (6 * R₀) := by
          push_cast
          gcongr
          simpa using h_le_hyp_9492
  have hsum : ∑ v, w.d.D (E.z v) = ∑ v, w.d.D (hasDerivDef_8 v) := rfl
  have artin_galois_eq_lem_4406 := key
  rw [hsum] at artin_galois_eq_lem_4406
  change w.d.D (E.convex_measure_eq_lem_120 (1, 0)) ≤ _
  nlinarith [artin_galois_eq_lem_4406, t1, t2]

theorem abelian_heights_le_lem_248 {A T G N K : ℝ} (hA : 100 ≤ A) (h_le_hyp_1160 : A ^ 40 ≤ T) (h_step_hyp_47444 : T ≤ G) (hN1 : 1 ≤ N)
    (hN : N ≤ 3 * A ^ 2) (hK1 : 1 ≤ K) (hK : K ≤ A) :
    K * (T ^ 2)⁻¹ ≤ 1 ∧ N * (K * G + 2) ≤ G ^ 2 / 100 ∧
      N * (K * G) + 2000 * N * (N * (K * G + 2)) * Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤
        G ^ 8 ∧
      8 * (N * (K * G + 2)) * N ^ 3 * (N * (K * G) + 2000 * N * (N * (K * G + 2)) *
        Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹))) / 1 ^ 3 ≤ G ^ 14 ∧
      100 * A * N * (K * (T ^ 2)⁻¹) ≤ 1 / T ∧
      0 ≤ Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) := by
  have hA1 : (1 : ℝ) ≤ A := by linarith
  have h_step_hyp_5882 : ∀ k : ℕ, k ≤ 40 → A ^ k ≤ T := fun k hk => (pow_le_pow_right₀ hA1 hk).trans h_le_hyp_1160
  have h_le_hyp_15290 := h_step_hyp_5882 6 (by norm_num)
  have val_fld_918 := h_step_hyp_5882 5 (by norm_num)
  have val_fld_2980 := h_step_hyp_5882 3 (by norm_num)
  have hA2 : A ^ 2 ≥ 10000 := by nlinarith
  have h_le_hyp_13692 : 100 ≤ T := le_trans (by nlinarith [h_step_hyp_5882 1 (by norm_num)]) (h_step_hyp_5882 1 (by norm_num))
  have val_fld_2864 : 0 < T := by linarith
  have h_le_hyp_64 : 100 ≤ G := by linarith
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have hKG : K ≤ G := by nlinarith [h_step_hyp_5882 1 (by norm_num)]
  have h_le_hyp_11976 : N ≤ A ^ 3 := by nlinarith
  have h_dvd_hyp_186 : N ≤ G := by linarith
  have val_fld_4070 : 0 < N := by linarith
  have hK0 : 0 < K := by linarith
  have hS : N * (K * G + 2) ≤ G ^ 2 / 100 := by
    have h1 : K * G + 2 ≤ 2 * A * G := by nlinarith
    have h2 : N * (K * G + 2) ≤ 3 * A ^ 2 * (2 * A * G) :=
      mul_le_mul hN h1 (by positivity) (by positivity)
    have h_le_hyp_1270 : 0 < A ^ 3 := pow_pos (by linarith) 3
    have h3 : 600 * A ^ 3 ≤ A ^ 5 := by
      have : A ^ 5 = A ^ 2 * A ^ 3 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_1270.le
    have h4 : A ^ 5 ≤ G := val_fld_918.trans h_step_hyp_47444
    have h5 : 600 * A ^ 3 * G ≤ G * G := mul_le_mul_of_nonneg_right (h3.trans h4) h_ne_zero_hyp_1506.le
    have core_arithmetic_eq_lem_23628 : 3 * A ^ 2 * (2 * A * G) = 6 * A ^ 3 * G := by ring
    rw [core_arithmetic_eq_lem_23628] at h2
    have h7 : G ^ 2 / 100 = G * G / 100 := by ring
    rw [h7, le_div_iff₀ (by norm_num)]
    nlinarith
  have hS0 : 0 < N * (K * G + 2) := by positivity
  have diff_on_diff_exists_lem_8 : Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤ G ^ 4 := by
    have hx : 0 < 2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹) := by positivity
    refine (Real.log_le_sub_one_of_pos hx).trans ?_
    have he : 2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹) = 2 * (N * (K * G + 2)) * T ^ 2 / K := by
      field_simp
    rw [he, sub_le_iff_le_add, div_le_iff₀ hK0]
    have val_fld_6406 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ val_fld_2864.le h_step_hyp_47444 2
    have : 2 * (N * (K * G + 2)) * T ^ 2 ≤ 2 * (G ^ 2 / 100) * G ^ 2 := by gcongr
    nlinarith [pow_pos h_ne_zero_hyp_1506 4]
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    have : K * (T ^ 2)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith
    have h_le_hyp_3458 : 0 ≤ K * G := by positivity
    have h2 : 1 * (K * G + 2) ≤ N * (K * G + 2) := mul_le_mul_of_nonneg_right hN1 (by linarith)
    linarith
  have hH : N * (K * G) + 2000 * N * (N * (K * G + 2)) *
      Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤ G ^ 8 := by
    have h1 : N * (K * G) ≤ G ^ 3 := by
      calc N * (K * G) ≤ G * (G * G) := by gcongr
        _ = G ^ 3 := by ring
    have h2 : 2000 * N * (N * (K * G + 2)) * Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤
        2000 * G * (G ^ 2 / 100) * G ^ 4 := by gcongr
    have h3 : G ^ 3 + 2000 * G * (G ^ 2 / 100) * G ^ 4 ≤ G ^ 8 := by
      have e1 : 2000 * G * (G ^ 2 / 100) * G ^ 4 = 20 * G ^ 7 := by ring
      have e2 : G ^ 8 = G * G ^ 7 := by ring
      have h_dvd_hyp_30 : G ^ 3 ≤ G ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h_dvd_hyp_98 : 100 * G ^ 7 ≤ G * G ^ 7 := mul_le_mul_of_nonneg_right h_le_hyp_64 (by positivity)
      have h_eq_hyp_32 : 0 ≤ G ^ 7 := by positivity
      rw [e1, e2]
      linarith
    linarith
  refine ⟨?_, hS, hH, ?_, ?_, h_log_le_hyp_998⟩
  · rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith
  · have prop_fld_854 : N ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ val_fld_4070.le h_dvd_hyp_186 3
    have h_ne_zero_hyp_280 : 0 ≤ N * (K * G) + 2000 * N * (N * (K * G + 2)) *
        Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) := by positivity
    rw [one_pow, div_one]
    calc 8 * (N * (K * G + 2)) * N ^ 3 * (N * (K * G) + 2000 * N * (N * (K * G + 2)) *
          Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)))
        ≤ 8 * (G ^ 2 / 100) * G ^ 3 * G ^ 8 := by gcongr
      _ ≤ G ^ 14 := by
          have e1 : 8 * (G ^ 2 / 100) * G ^ 3 * G ^ 8 = 8 / 100 * G ^ 13 := by ring
          have e2 : G ^ 14 = G * G ^ 13 := by ring
          have h_dvd_hyp_98 : 100 * G ^ 13 ≤ G * G ^ 13 := mul_le_mul_of_nonneg_right h_le_hyp_64 (by positivity)
          have : 0 ≤ G ^ 13 := by positivity
          rw [e1, e2]
          linarith
  · have h1 : 100 * A * N * K ≤ 300 * A ^ 4 := by
      have : 100 * A * N * K ≤ 100 * A * (3 * A ^ 2) * A := by gcongr
      have e : 100 * A * (3 * A ^ 2) * A = 300 * A ^ 4 := by ring
      linarith
    have h2 : 300 * A ^ 4 ≤ T := by
      have e : A ^ 6 = A ^ 2 * A ^ 4 := by ring
      have h : 300 * A ^ 4 ≤ A ^ 2 * A ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    calc 100 * A * N * (K * (T ^ 2)⁻¹) = (100 * A * N * K) * (T ^ 2)⁻¹ := by ring
      _ ≤ T * (T ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = 1 / T := by
          rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ val_fld_2864.ne', one_mul, one_div]

end ArtinDedekindLSeries.ConvexMeasureNs470
