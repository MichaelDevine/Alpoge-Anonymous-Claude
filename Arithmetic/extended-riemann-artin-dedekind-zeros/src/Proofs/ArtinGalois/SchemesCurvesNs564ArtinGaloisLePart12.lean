module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois652
public import Proofs.ArtinGalois.ArtinGaloisNs1270ArtinGalois248
public import Proofs.ArtinGalois.ArtinGaloisNs2634ArtinGaloisLe
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ArtinGalois.ArtinGaloisNs1098MatrixMatrix250
public import Proofs.ArtinGalois.ArtinGaloisNs2814ArtinGaloisLt
public import Proofs.ArtinGalois.ArtinGaloisNs868ArtinGaloisLe
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeDefect
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart61
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.SchemesCurvesNs564

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem artin_galois_le_lem_2744 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ inf_place_fld_8 k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (core_arithmetic_eq_lem_17920 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → towerBound → convexMeasureDef_696 E.w.D q) (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q'),
      E.IsArtinGaloisPropPred136 inf_place_fld_8 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 →
    ∀ (r : ℕ) (t : ℝ), 0 ≤ t → t ≤ E.A → E.P ^ r ∣ q' → (r : ℝ) ≤ E.Z ^ 3 →
    ∀ (a : ConvexMeasureNs884 L) (k₁ : κ), E.ArtinGaloisNs1154 m a q →
      E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q (X k₁)) (E.S.nu_2 (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r (X k₁)))) - E.g.β * (E.Z ^ k)⁻¹ ≤
          E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q (X k₁)) (E.S.nu_2 (t.toNNReal • E.artinGaloisDef_602 core_arithmetic_eq_lem_17920 (E.P ^ r) X artinGaloisDef_1172)) ∧
        -(E.g.β * (E.Z ^ k)⁻¹) ≤ E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q (X k₁)) (E.S.nu_2 (t.toNNReal • E.artinGaloisDef_602 core_arithmetic_eq_lem_17920 (E.P ^ r) X artinGaloisDef_1172)) := by
  intro inf_place_fld_8 k
  obtain ⟨k', c₁, h_mem_hyp_3566⟩ := artin_galois_eq_zero_lem_104 (L := L) (inf_place_fld_8 + 5) (k + 1)
  obtain ⟨c₂, h_step_hyp_16176⟩ := artin_galois_le_lem_2974 (L := L)
  refine ⟨max (max c₁ c₂) (inf_place_fld_8 + k + 10), ?_⟩
  intro E hE ι κ _ _ _ _ core_arithmetic_eq_lem_17920 m q q' _ _ X artinGaloisDef_1172 hF r t matrix_linear_exists_lem_1318 htA hr h_lin_indep_hyp_70 a k₁ h_eq_hyp_5914
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_eq_hyp_5152 : E.ConvexMeasureSitesNs2 (inf_place_fld_8 + k + 10) := hE.mono (le_max_right _ _)
  have hcR : inf_place_fld_8 + k + 10 ≤ E.matrixDef_284 := h_eq_hyp_5152.1
  have hZT : E.Z ^ (inf_place_fld_8 + k + 10) ≤ E.sc.T := h_eq_hyp_5152.2.1
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : 0 < E.Z := by linarith
  have val_fld_588 : 1 ≤ E.Z := by linarith
  have val_fld_5822 : 1 ≤ E.sc.T := by linarith [E.sc.artin_galois_le_lem_1846]
  have val_fld_2864 : 0 < E.sc.T := by linarith
  have h_ne_zero_hyp_1696 : 0 < E.g.β := E.g.val_fld_5168
  have he0 : 0 < E.sc.e := E.sc.polynomial_rings_lt_lem_40
  have h_le_hyp_8702 : 0 < E.sc.τ := E.sc.core_arithmetic_lt_lem_244
  have hc1 : 1 ≤ E.matrixDef_284 := by omega
  have h_le_hyp_9874 : ∀ j, j ≤ inf_place_fld_8 + k + 10 → E.Z ^ j ≤ E.sc.T := fun j hj =>
    (pow_le_pow_right₀ val_fld_588 hj).trans hZT
  have h_prod_le_hyp_14 : E.Z ≤ E.sc.T := by simpa using h_le_hyp_9874 1 (by omega)
  have hε : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 3))⁻¹ := by
    have h1 : E.sc.e ≤ (E.sc.T ^ (k + 5))⁻¹ :=
      E.exp_eventually_lem_18.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega)))
    have h2 : (E.sc.T ^ (k + 5))⁻¹ * E.sc.T ^ 2 = (E.sc.T ^ (k + 3))⁻¹ := by
      rw [show k + 5 = (k + 3) + 2 by omega, pow_add E.sc.T (k + 3) 2, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity),
        mul_one]
    have h3 : (E.sc.T ^ (k + 3))⁻¹ ≤ (E.Z ^ (k + 3))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ h_diff_hyp.le h_prod_le_hyp_14 _)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (k + 5))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (E.sc.T ^ (k + 3))⁻¹ := h2
      _ ≤ _ := h3
  have h_le_hyp_11620 : E.sc.e ≤ (E.Z ^ (k + 3))⁻¹ :=
    (le_mul_of_one_le_right he0.le (one_le_pow₀ val_fld_5822)).trans hε
  set ρ : ℝ := (E.Z ^ (k + 1))⁻¹ with hρ
  set σ : ℝ := (E.Z ^ k)⁻¹ with hσ
  have h_lt_hyp_894 : 0 ≤ ρ := by positivity
  have h_step_hyp_45958 : E.Z ^ 2 * (E.Z ^ (k + 3))⁻¹ = ρ := by
    rw [hρ, show k + 3 = (k + 1) + 2 by omega, pow_add E.Z (k + 1) 2, mul_inv]
    field_simp
  have h_step_hyp_6632 : E.Z * (E.Z ^ (k + 3))⁻¹ ≤ ρ := by
    rw [← h_step_hyp_45958]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  have h_le_hyp_7802 : 6 * ρ ≤ σ := by
    rw [hρ, hσ, pow_succ, mul_inv]
    have hi : 6 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_diff_hyp]; linarith
    have := inv_nonneg.2 (pow_nonneg h_diff_hyp.le k)
    nlinarith
  have h_step_hyp_14992 : MatrixLinearNs1134 (fun o k => X k o) := convex_measure_eq_lem_6298 hF.2.2.1
  have h_step_hyp_7792 : MatrixLinearNs1134 (X k₁) := (convex_measure_iff_lem_316.1 h_step_hyp_14992).1 k₁
  set y := E.ℛ.matrix_linear_exists_lem_470 a q (X k₁) with h_step_hyp_12596
  have hy0 : y.integrable_integral_eq_of_tendsto_lem = 0 :=
    (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X k₁, h_eq_hyp_5914.1, h_eq_hyp_5914.2.1, h_eq_hyp_5914.2.2.2.1, h_eq_hyp_5914.2.2.2.1,
      h_eq_hyp_5914.2.2.2.2, h_step_hyp_7792, rfl⟩).1.1
  have h_step_hyp_18182 : norm_integral_eq_of_measurable_lem y ≤ E.Z := by
    have h := h_step_hyp_16176 E h_step_hyp_29610 m q a (X k₁) h_eq_hyp_5914 h_step_hyp_7792
    have := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 y
    nlinarith
  have h_step_hyp_36928 := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1098.artin_galois_prop_lem_3100 E h_eq_hyp_5914
  obtain ⟨hU, hpr, hG, h_step_hyp_51672, h_finrank_log_le_hyp_2, h_log_hyp_274⟩ :=
    ArtinDedekindLSeries.ArtinGaloisNs1270.coreArithmeticDef_646 E core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 inf_place_fld_8 hF r hr h_lin_indep_hyp_70 k₁
  set h_mvpoly_poly_hyp_118 := ArtinDedekindLSeries.ArtinGaloisNs1270.artinGaloisDef_248 E core_arithmetic_eq_lem_17920 r X artinGaloisDef_1172 k₁ with h_step_hyp_52162
  set V := ArtinDedekindLSeries.ArtinGaloisNs1270.zmodDef_220 E core_arithmetic_eq_lem_17920 r X artinGaloisDef_1172 k₁ with h_step_hyp_56340
  obtain ⟨h_step_hyp_42946, hUV, h_step_hyp_26658⟩ := convex_measure_iff_lem_102.1 hU
  obtain ⟨h_step_hyp_22508, h_step_hyp_9950⟩ := convex_measure_eq_zero_lem_1022 (W := E.w.W) h_step_hyp_26658
  have h_eq_hyp_4288 := (ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_eq_zero_lem_452 E.S hU).2
  set G := E.artinGaloisDef_602 core_arithmetic_eq_lem_17920 (E.P ^ r) X artinGaloisDef_1172 with h_step_hyp_17858
  have h_step_hyp_60434 : G = IsMvpolyPolyIdealEqZeroPred12 E.w.W h_mvpoly_poly_hyp_118 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W V := hG.symm.trans h_step_hyp_22508
  have h_eq_zero_hyp_16 : (IsMvpolyPolyIdealEqZeroPred12 E.w.W h_mvpoly_poly_hyp_118).integrable_integral_eq_of_tendsto_lem = 0 := (E.w.W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 h_step_hyp_42946.1)).1
  have h_eq_zero_hyp : (IsMvpolyPolyIdealEqZeroPred12 E.w.W V).integrable_integral_eq_of_tendsto_lem = 0 := (E.w.W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 hUV.1)).1
  have h_measurable_hyp_90 : G.integrable_integral_eq_of_tendsto_lem = 0 := by rw [← hG]; exact (E.w.W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 hU.1)).1
  have h_eq_zero_hyp_70 : (IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r (X k₁))).integrable_integral_eq_of_tendsto_lem = 0 := (E.w.W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 h_step_hyp_51672)).1
  have h_log_le_hyp_178 : 0 ≤ Real.log (Fintype.card (convexMeasureDef_696 E.w.D (E.P ^ r))) := Real.log_natCast_nonneg _
  have h_log_le_hyp_1106 : 0 ≤ Real.log (Fintype.card ((κ → convexMeasureDef_696 E.w.D q) × ({b : ι // b ≠ core_arithmetic_eq_lem_17920 k₁} → convexMeasureDef_696 E.w.D (E.P ^ r)))) :=
    Real.log_natCast_nonneg _
  have hsum : Real.log (Fintype.card (convexMeasureDef_696 E.w.D (E.P ^ r))) +
      Real.log (Fintype.card ((κ → convexMeasureDef_696 E.w.D q) × ({b : ι // b ≠ core_arithmetic_eq_lem_17920 k₁} → convexMeasureDef_696 E.w.D (E.P ^ r)))) ≤
        E.sc.T := by
    have a1 : E.Z ^ 4 ≤ E.Z ^ (inf_place_fld_8 + 4) := pow_le_pow_right₀ val_fld_588 (by omega)
    have a3 : (3 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have a2 : 3 * E.Z ^ (inf_place_fld_8 + 4) ≤ E.Z ^ (inf_place_fld_8 + 6) := by
      rw [show inf_place_fld_8 + 6 = (inf_place_fld_8 + 4) + 2 by omega, pow_add E.Z (inf_place_fld_8 + 4) 2]
      have := mul_le_mul_of_nonneg_left a3 (pow_pos h_diff_hyp (inf_place_fld_8 + 4)).le
      linarith
    linarith [h_le_hyp_9874 (inf_place_fld_8 + 6) (by omega)]
  have h_step_hyp_26376 : E.sc.T ≤ E.sc.T ^ 2 := by nlinarith
  have val_fld_5230 : H V ≤ E.sc.T ^ 2 := by rw [MatrixLinearNs1134.H hUV]; linarith
  have hHp : H (mvpoly_poly_eq_lem_28 h_mvpoly_poly_hyp_118 V) ≤ E.sc.T ^ 2 := by
    rw [MatrixLinearNs1134.H hU, Fintype.card_prod, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    linarith
  have h_log_hyp_18 : Real.log (Fintype.card (convexMeasureDef_696 E.w.D (E.P ^ r))) ≤ E.sc.T ^ 2 := by linarith
  have h_step_hyp_10226 : -(E.sc.e * E.sc.T ^ 2) ≤ tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) :=
    ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2814.convex_measure_le_of_zmod_lem_148 E.ℛ hc1 h_step_hyp_36928 h_eq_hyp_5914.2.2.2.2 h_step_hyp_7792 hUV.1 val_fld_5230
  have hPG : -(E.sc.e * E.sc.T ^ 2) ≤ tensorLiouvilleDef_126 y G := by
    rw [← hG]; exact ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2814.convex_measure_le_of_zmod_lem_148 E.ℛ hc1 h_step_hyp_36928 h_eq_hyp_5914.2.2.2.2 h_step_hyp_7792 hU.1 hHp
  set core_arithmetic_eq_lem_25240 : ℝ≥0 := t.toNNReal with h_eq_hyp_1834
  have h_eq_hyp_214 : (core_arithmetic_eq_lem_25240 : ℝ) = t := Real.coe_toNNReal t matrix_linear_exists_lem_1318
  have h_sum_mem_hyp_72 : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := by
    unfold SchemesCurvesNs564.A
    rw [Real.coe_toNNReal _ (by positivity)]
  have h_step_hyp_22192 : t ≤ E.g.β * E.Z := by rw [← h_sum_mem_hyp_72]; exact htA
  have h_eq_zero_hyp_156 : (core_arithmetic_eq_lem_25240 • G).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, h_measurable_hyp_90, mul_zero]
  have core_arithmetic_prop_lem_3428 : tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 (core_arithmetic_eq_lem_25240 • G).matrix_linear_eq_lem_3254 ≤ E.S.b y (E.S.nu_2 (core_arithmetic_eq_lem_25240 • G)) :=
    (PlacedTensorLiouville.Place.convex_measure_eq_zero_lem_526 E.S.norm_iff_lem y (core_arithmetic_eq_lem_25240 • G)).1
  rw [AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 hy0, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 h_eq_zero_hyp_156, CoreArithmeticNs3666.convex_measure_eq_lem_5064, h_eq_hyp_214] at core_arithmetic_prop_lem_3428
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : -(E.g.β * ρ) ≤ t * tensorLiouvilleDef_126 y G := by
    have e1 : -(t * (E.sc.e * E.sc.T ^ 2)) ≤ t * tensorLiouvilleDef_126 y G := by
      have := mul_le_mul_of_nonneg_left hPG matrix_linear_exists_lem_1318
      linarith
    have e2 : t * (E.sc.e * E.sc.T ^ 2) ≤ E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ :=
      mul_le_mul h_step_hyp_22192 hε (by positivity) (by positivity)
    have matrix_linear_eq_lem_9940 : E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ ≤ E.g.β * ρ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h_step_hyp_6632 h_ne_zero_hyp_1696.le
    linarith
  have h_step_hyp_18782 : E.g.β * ρ ≤ E.g.β * σ := mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_hyp_1696.le
  refine ⟨?_, by linarith⟩
  have hdist : dist (IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r (X k₁))) (IsMvpolyPolyIdealEqZeroPred12 E.w.W h_mvpoly_poly_hyp_118) ≤ 4 * E.sc.e :=
    (ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs868.sqrt_le_of_log_card_lem_2 E.w E.sc h_step_hyp_51672 h_step_hyp_42946.1 hpr (by nlinarith) h_log_hyp_18).trans
      (div_le_self (by positivity) (Real.one_le_sqrt.2 val_fld_5822))
  have hm1 : (core_arithmetic_eq_lem_25240 • IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r (X k₁))).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, h_eq_zero_hyp_70, mul_zero]
  have matrix_linear_eq_zero_lem_508 : (core_arithmetic_eq_lem_25240 • IsMvpolyPolyIdealEqZeroPred12 E.w.W h_mvpoly_poly_hyp_118).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, h_eq_zero_hyp_16, mul_zero]
  have hbF := AnalyticZeroFree.abs_le_lem_1186 E.S.norm_iff_lem hy0 hy0 hm1 matrix_linear_eq_zero_lem_508
  rw [dist_self, zero_mul, add_zero, CoreArithmeticNs3666.convex_measure_eq_zero_lem, h_eq_hyp_214] at hbF
  have val_fld_1424 : norm_integral_eq_of_measurable_lem y * (t * dist (IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r (X k₁))) (IsMvpolyPolyIdealEqZeroPred12 E.w.W h_mvpoly_poly_hyp_118)) ≤
      E.Z * (E.g.β * E.Z * (4 * E.sc.e)) :=
    mul_le_mul h_step_hyp_18182 (mul_le_mul h_step_hyp_22192 hdist dist_nonneg (by positivity)) (by positivity) h_diff_hyp.le
  have val_fld_2760 : E.Z * (E.g.β * E.Z * (4 * E.sc.e)) ≤ 4 * (E.g.β * ρ) := by
    have : E.Z * (E.g.β * E.Z * (4 * E.sc.e)) = 4 * E.g.β * (E.Z ^ 2 * E.sc.e) := by ring
    rw [this, ← h_step_hyp_45958, mul_assoc 4]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ h_ne_zero_hyp_1696.le
    exact mul_le_mul_of_nonneg_left h_le_hyp_11620 (by positivity)
  have h_ne_zero_hyp_1938 : (0 : ℝ≥0) < E.A := by
    rw [← NNReal.coe_pos, h_sum_mem_hyp_72]; positivity
  set t' : ℝ≥0 := core_arithmetic_eq_lem_25240 / E.A with h_step_hyp_34364
  have h_step_hyp_50212 : E.A * t' = core_arithmetic_eq_lem_25240 := mul_div_cancel₀ core_arithmetic_eq_lem_25240 h_ne_zero_hyp_1938.ne'
  have h_le_hyp_13002 : t' ≤ 1 := by
    rw [h_step_hyp_34364, div_le_one h_ne_zero_hyp_1938, h_eq_hyp_1834]
    exact Real.toNNReal_le_iff_le_coe.2 htA
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ x : E.w.W.M.F, E.A • (t' • x) = core_arithmetic_eq_lem_25240 • x := fun x => by rw [smul_smul, h_step_hyp_50212]
  have h_step_hyp_21344 : ((E.A : ℝ≥0) : ℝ) * (t' : ℝ) = t := by rw [← NNReal.coe_mul, h_step_hyp_50212, h_eq_hyp_214]
  have hu0 : (t' • IsMvpolyPolyIdealEqZeroPred12 E.w.W h_mvpoly_poly_hyp_118).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, h_eq_zero_hyp_16, mul_zero]
  have hw0 : (t' • IsMvpolyPolyIdealEqZeroPred12 E.w.W V).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, h_eq_zero_hyp, mul_zero]
  have h_sqrt_le_hyp_14 : E.Z ≤ E.Z ^ (inf_place_fld_8 + 5) := le_self_pow₀ val_fld_588 (by omega)
  have h_le_hyp_6690 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W h_mvpoly_poly_hyp_118) ≤ E.Z ^ (inf_place_fld_8 + 5) := by
    have h := log_card_eq_lem_40 E h_mvpoly_poly_hyp_118 h_step_hyp_42946
    have h2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W h_mvpoly_poly_hyp_118) ^ 2 ≤ (E.Z ^ 2) ^ 2 := by rw [h]; nlinarith [h_finrank_log_le_hyp_2]
    have h3 := (pow_le_pow_iff_left₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (by positivity) two_ne_zero).1 h2
    exact h3.trans (pow_le_pow_right₀ val_fld_588 (by omega))
  have h_supp_subset_hyp_32 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) ≤ E.Z ^ (inf_place_fld_8 + 5) := by
    have h := log_card_eq_lem_40 E V hUV
    have a1 : 2 * E.Z ^ (inf_place_fld_8 + 4) ≤ (E.Z ^ (inf_place_fld_8 + 5)) ^ 2 := by
      rw [← pow_mul]
      calc 2 * E.Z ^ (inf_place_fld_8 + 4) ≤ E.Z * E.Z ^ (inf_place_fld_8 + 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = E.Z ^ (inf_place_fld_8 + 5) := by ring
        _ ≤ E.Z ^ ((inf_place_fld_8 + 5) * 2) := pow_le_pow_right₀ val_fld_588 (by omega)
    have h2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) ^ 2 ≤ (E.Z ^ (inf_place_fld_8 + 5)) ^ 2 := by rw [h]; linarith
    exact (pow_le_pow_iff_left₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (by positivity) two_ne_zero).1 h2
  have h_nat_deg_hyp_74 : norm_integral_eq_of_measurable_lem (t' • IsMvpolyPolyIdealEqZeroPred12 E.w.W h_mvpoly_poly_hyp_118) ≤ E.Z ^ (inf_place_fld_8 + 5) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884]
    exact (mul_le_of_le_one_left (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) h_le_hyp_13002).trans h_le_hyp_6690
  have hwn : norm_integral_eq_of_measurable_lem (t' • IsMvpolyPolyIdealEqZeroPred12 E.w.W V) ≤ E.Z ^ (inf_place_fld_8 + 5) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884]
    exact (mul_le_of_le_one_left (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) h_le_hyp_13002).trans h_supp_subset_hyp_32
  have h_step_hyp_26672 : tensorLiouvilleDef_126 (E.S.zmodZmodDef (t' • IsMvpolyPolyIdealEqZeroPred12 E.w.W h_mvpoly_poly_hyp_118)) (E.S.zmodZmodDef (t' • IsMvpolyPolyIdealEqZeroPred12 E.w.W V)) -
      tensorLiouvilleDef_126 (t' • IsMvpolyPolyIdealEqZeroPred12 E.w.W h_mvpoly_poly_hyp_118) (t' • IsMvpolyPolyIdealEqZeroPred12 E.w.W V) ≤ (E.Z ^ k')⁻¹ := by
    have e1 : E.S.zmodZmodDef (t' • IsMvpolyPolyIdealEqZeroPred12 E.w.W h_mvpoly_poly_hyp_118) = t' • E.S.CoreArithmeticNs2796 h_mvpoly_poly_hyp_118 := AnalyticZeroFree.Field.CoreArithmeticNs2216.convex_measure_eq_lem_6320 _ _ _
    have e2 : E.S.zmodZmodDef (t' • IsMvpolyPolyIdealEqZeroPred12 E.w.W V) = t' • E.S.CoreArithmeticNs2796 V := AnalyticZeroFree.Field.CoreArithmeticNs2216.convex_measure_eq_lem_6320 _ _ _
    rw [e1, e2, CoreArithmeticNs3666.convex_measure_le_lem_1476, CoreArithmeticNs3666.convex_measure_le_lem_1476, h_eq_hyp_4288, h_step_hyp_9950]
    simp only [mul_zero, sub_self]
    positivity
  have hR := h_mem_hyp_3566 E h_step_hyp_23638 y (t' • IsMvpolyPolyIdealEqZeroPred12 E.w.W h_mvpoly_poly_hyp_118) (t' • IsMvpolyPolyIdealEqZeroPred12 E.w.W V) hy0 hu0 hw0 (h_step_hyp_18182.trans h_sqrt_le_hyp_14) h_nat_deg_hyp_74 hwn h_step_hyp_26672
  rw [← CoreArithmeticNs3666.convex_measure_eq_lem_5054, polynomial_rings_eq_of_mvpoly_poly_lem_560, polynomial_rings_eq_of_mvpoly_poly_lem_560, ← h_step_hyp_60434, CoreArithmeticNs3666.convex_measure_eq_lem_5064, ← mul_assoc, h_step_hyp_21344] at hR
  have h_step_hyp_24252 : -(E.g.β * ρ) ≤ t * tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) := by
    have e1 : -(t * (E.sc.e * E.sc.T ^ 2)) ≤ t * tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) := by
      have := mul_le_mul_of_nonneg_left h_step_hyp_10226 matrix_linear_exists_lem_1318
      linarith
    have e2 : t * (E.sc.e * E.sc.T ^ 2) ≤ E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ :=
      mul_le_mul h_step_hyp_22192 hε (by positivity) (by positivity)
    have matrix_linear_eq_lem_9940 : E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ ≤ E.g.β * ρ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h_step_hyp_6632 h_ne_zero_hyp_1696.le
    linarith
  have core_arithmetic_eq_lem_23628 : 6 * (E.g.β * ρ) ≤ E.g.β * σ := by
    have := mul_le_mul_of_nonneg_left h_le_hyp_7802 h_ne_zero_hyp_1696.le
    linarith
  have h_mem_hyp_2494 := (abs_sub_le_iff.1 hbF).1
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564

end
