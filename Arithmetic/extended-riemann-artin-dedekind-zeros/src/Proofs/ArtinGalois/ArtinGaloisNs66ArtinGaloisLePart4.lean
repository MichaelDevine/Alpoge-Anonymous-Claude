module
public import Proofs.ArtinGalois.ArtinGaloisNs66SchemesCurves666

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2442

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ArtinGaloisStruct10 w.toExt} {p : CoreArithmeticNs226 L}
  {S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p}


set_option maxHeartbeats 800000 in
theorem artin_galois_le_of_exp_lem_8 (Q : ArtinGaloisNs2042 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S)
    (hb : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo)) :
    tensorLiouvilleDef_126 Q.artinGaloisDef_196 Q.IsArtinGaloisExistsPred100 ≤ tensorLiouvilleDef_126 (S.zmodZmodDef (Q.xs Q.D.c₀)) (S.zmodZmodDef Q.u') +
      1000 * Q.MvpolyPolyStruct30 ^ (1000 : ℝ) * (Q.val_fld_6330 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_lt_hyp_388 : 0 < sc.T⁻¹ := inv_pos.mpr val_fld_2864
  have h_le_hyp_13038 : sc.T⁻¹ ≤ 1 := by nlinarith [mul_inv_cancel₀ val_fld_2864.ne']
  have h_eq_hyp_7790 : sc.T ^ (-8 : ℤ) ≤ sc.T⁻¹ := artin_galois_le_lem_1616 val_fld_5822 (by norm_num)
  have h_le_hyp_3066 : (0 : ℝ) ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg val_fld_2864.le _
  have val_fld_588 := Q.prop_fld_1400
  have h_diff_hyp : (0 : ℝ) < Q.MvpolyPolyStruct30 := by linarith
  have h_le_hyp_2972 : 1 ≤ g.β := artin_galois_le_lem_1694 Q.D
  have h_ne_zero_hyp_1696 : (0 : ℝ) < g.β := by linarith
  have h_card_le_hyp_64 : ∀ k : ℕ, k ≤ 1000 → Q.MvpolyPolyStruct30 ^ k ≤ Q.MvpolyPolyStruct30 ^ (1000 : ℝ) := fun k hk => by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le val_fld_588 (by exact_mod_cast hk)
  have h_le_hyp_9470 : (0 : ℝ) ≤ Q.MvpolyPolyStruct30 ^ (1000 : ℝ) := Real.rpow_nonneg h_diff_hyp.le _
  have hZ2 : Q.MvpolyPolyStruct30 ≤ Q.MvpolyPolyStruct30 ^ 2 := by nlinarith
  have h_le_hyp_5378 : Q.MvpolyPolyStruct30 ^ 2 ≤ Q.MvpolyPolyStruct30 ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hZ2 h_diff_hyp.le]
  have h_le_hyp_6814 : Q.MvpolyPolyStruct30 ^ 3 ≤ Q.MvpolyPolyStruct30 ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_5378 h_diff_hyp.le]
  obtain ⟨hy2, -, hu2⟩ := Q.abs_le_lem_2132
  have val_fld_2760 := Q.matrix_linear_eq_lem_3124.1
  have hy0 := convex_measure_eq_zero_lem_728 (S.zmodZmodDef (Q.xs Q.D.c₀))
  have hu0 := convex_measure_eq_zero_lem_728 (S.zmodZmodDef Q.u')
  have hF0 := convex_measure_eq_zero_lem_728 (S.CoreArithmeticNs2796 Q.D.MatrixLinearNs2022.X)
  have h_step_hyp_43908 : norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) ≤ Q.MvpolyPolyStruct30 := exp_le_lem_396 hy0 h_diff_hyp.le (by linarith)
  have h_step_hyp_54954 : norm_integral_eq_of_measurable_lem (S.zmodZmodDef Q.u') ≤ Q.MvpolyPolyStruct30 := exp_le_lem_396 hu0 h_diff_hyp.le (by linarith)
  have h_step_hyp_45158 : norm_integral_eq_of_measurable_lem (S.CoreArithmeticNs2796 Q.D.MatrixLinearNs2022.X) ≤ Q.MvpolyPolyStruct30 := exp_le_lem_396 hF0 h_diff_hyp.le (by linarith)
  have hh : Real.log (1 + NumberField.house ((Q.D.ul Q.D.c₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [Q.D.val_fld_3358, h0, add_zero, Real.log_one]; positivity
  obtain ⟨V₀, h_step_hyp_53970, hpr, hx⟩ := Q.prop_fld_620 Q.D.c₀
  have h_step_hyp_56478 := Q.D.artin_galois_le_of_log_lem_2 (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh V₀ h_step_hyp_53970 hpr _ hx
  have h_step_hyp_33804 := Q.E.artin_galois_le_lem_62 Q.u' Q.val_fld_6248
  have hyT : (norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) ≤ 2 * Q.MvpolyPolyStruct30 * sc.T⁻¹ :=
    mul_le_mul (by linarith) h_eq_hyp_7790 h_le_hyp_3066 (by linarith)
  have h_step_hyp_4510 : (norm_integral_eq_of_measurable_lem (S.zmodZmodDef Q.u') + 1) * sc.T ^ (-8 : ℤ) ≤ 2 * Q.MvpolyPolyStruct30 * sc.T⁻¹ :=
    mul_le_mul (by linarith) h_eq_hyp_7790 h_le_hyp_3066 (by linarith)
  have h_le_hyp_10418 := mul_le_mul_of_nonneg_left h_le_hyp_13038 (by linarith : (0 : ℝ) ≤ 2 * Q.MvpolyPolyStruct30)
  have h_le_hyp_184 : norm_integral_eq_of_measurable_lem Q.artinGaloisDef_196 ≤ 2 * Q.MvpolyPolyStruct30 := by
    rw [(Q.artin_galois_eq_lem_8462 (S.zmodZmodDef Q.u')).1]
    exact exp_le_lem_396 (convex_measure_eq_zero_lem_728 _) (by linarith) (by nlinarith)
  have h_le_hyp_10638 : norm_integral_eq_of_measurable_lem Q.IsArtinGaloisExistsPred100 ≤ 2 * Q.MvpolyPolyStruct30 := by
    rw [(Q.artin_galois_eq_lem_8462 (S.zmodZmodDef Q.u')).2.1]
    exact exp_le_lem_396 (convex_measure_eq_zero_lem_728 _) (by linarith) (by nlinarith)
  rcases le_or_gt 1 (Q.val_fld_6330 + sc.T⁻¹) with hδ | hδ
  · have hc1 := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_186 Q.artinGaloisDef_196 Q.IsArtinGaloisExistsPred100 OnePoint.infty
    have norm_le_lem_26 := (abs_le.mp (abs_le_lem_606 (Q.artinGaloisDef_196.convex_measure_eq_lem_120 OnePoint.infty) (Q.IsArtinGaloisExistsPred100.convex_measure_eq_lem_120 OnePoint.infty))).2
    rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_4080, ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_4080] at norm_le_lem_26
    have hc3 := mul_le_mul h_le_hyp_184 h_le_hyp_10638 (convex_measure_eq_zero_lem_728 _) (by linarith)
    have h_eq_hyp_1426 := (abs_le.mp (abs_le_lem_606 (S.zmodZmodDef (Q.xs Q.D.c₀)) (S.zmodZmodDef Q.u'))).1
    have h_eq_hyp_3754 := mul_le_mul h_step_hyp_43908 h_step_hyp_54954 hu0 h_diff_hyp.le
    have h_step_hyp_53056 : (1 : ℝ) ≤ (Q.val_fld_6330 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := Real.one_le_rpow hδ (by norm_num)
    have h_le_hyp_11080 := mul_le_mul_of_nonneg_left h_step_hyp_53056 (mul_nonneg (by norm_num) h_le_hyp_9470 : (0 : ℝ) ≤ 1000 * Q.MvpolyPolyStruct30 ^ (1000 : ℝ))
    have h_le_hyp_2116 := h_card_le_hyp_64 2 (by norm_num)
    linarith
  obtain ⟨δ, h_step_hyp_18116⟩ : ∃ d : ℝ, d = Q.val_fld_6330 + sc.T⁻¹ := ⟨_, rfl⟩
  rw [← h_step_hyp_18116] at hδ ⊢
  have h_ne_zero_hyp_2022 := Q.prop_fld_2312
  have prop_fld_1244 : 0 < δ := by rw [h_step_hyp_18116]; linarith
  have h_step_hyp_50992 : Q.val_fld_6330 ≤ δ := by rw [h_step_hyp_18116]; linarith
  have h_step_hyp_42658 : sc.T⁻¹ ≤ δ := by rw [h_step_hyp_18116]; linarith
  obtain ⟨r, hrd⟩ : ∃ x : ℝ, x = √δ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; exact Real.sqrt_nonneg _
  have norm_le_lem_480 : r ^ 2 = δ := by rw [hrd]; exact Real.sq_sqrt prop_fld_1244.le
  have hr1 : r ≤ 1 := by nlinarith only [norm_le_lem_480, hδ, hr0]
  have hδr : δ ≤ r := by nlinarith only [norm_le_lem_480, hr1, hr0]
  have h_step_hyp_8184 : r ≤ δ ^ ((1 : ℝ) / 8) := by
    rw [hrd, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge prop_fld_1244 hδ.le (by norm_num)
  have h_lt_hyp_1032 : 0 < g.η := g.val_fld_6058
  obtain ⟨e, hed⟩ : ∃ x : ℝ, x = Real.exp (-g.η) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [hed]; exact Real.exp_pos _
  have he1 : e ≤ 1 := by
    rw [hed]; have h := Real.exp_le_exp.mpr (show -g.η ≤ 0 by linarith); rwa [Real.exp_zero] at h
  have h_dvd_hyp_70 : e * (1 + g.η) ≤ 1 := by
    rw [hed]
    calc Real.exp (-g.η) * (1 + g.η) ≤ Real.exp (-g.η) * Real.exp g.η :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp g.η]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have h_mem_hyp_58 : 1 ≤ g.η * Q.MvpolyPolyStruct30 := by
    have h := mul_le_mul_of_nonneg_left Q.prop_fld_1314 h_lt_hyp_1032.le
    rwa [mul_inv_cancel₀ h_lt_hyp_1032.ne'] at h
  have h_ne_zero_hyp_236 : g.η ≤ 2 * (1 - e) := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - e) (by linarith [Q.convex_measure_le_lem_2342] : (0 : ℝ) ≤ 1 - g.η)]
  have val_fld_4140 : 1 ≤ 2 * Q.MvpolyPolyStruct30 * (1 - e) := by linarith [mul_le_mul_of_nonneg_left h_ne_zero_hyp_236 h_diff_hyp.le]
  have h_le_hyp_11608 : 0 < 1 - e := by nlinarith only [val_fld_4140, h_diff_hyp]
  obtain ⟨PolynomialRingsNs1260, h_step_hyp_51788⟩ : ∃ x : ℝ, x = ((p.1.P : ℕ) : ℝ) ^ Q.b := ⟨_, rfl⟩
  have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have h_le_hyp_9728 : 1 ≤ PolynomialRingsNs1260 := by rw [h_step_hyp_51788]; exact one_le_pow₀ hP1
  have h_eq_hyp_4192 := Q.pow_le.2
  have h_le_hyp_4522 : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := by positivity
  obtain ⟨M, h_log_hyp_324⟩ : ∃ x : ℝ, x = PolynomialRingsNs1260 * g.β := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [h_log_hyp_324]; exact one_le_mul_of_one_le_of_one_le h_le_hyp_9728 h_le_hyp_2972
  have prop_fld_1538 : 0 ≤ M := by linarith
  have h_step_hyp_23850 : g.β ≤ M := by rw [h_log_hyp_324]; exact le_mul_of_one_le_left h_ne_zero_hyp_1696.le h_le_hyp_9728
  have h_step_hyp_24152 : expDef_46 Q = (1 - e) * M := by unfold expDef_46; rw [← hed, ← h_step_hyp_51788, h_log_hyp_324]
  have artin_galois_eq_lem_4258 : schemesCurvesDef_666 Q = e * (PolynomialRingsNs1260 * Q.D.lo) := by unfold schemesCurvesDef_666; rw [← hed, ← h_step_hyp_51788]
  have h_lt_hyp_2054 : 0 < expDef_46 Q := by rw [h_step_hyp_24152]; exact mul_pos h_le_hyp_11608 (by linarith)
  have h_le_hyp_10118 : expDef_46 Q ≤ M := by rw [h_step_hyp_24152]; exact mul_le_of_le_one_left prop_fld_1538 (by linarith)
  have h_step_hyp_58622 : M ≤ 2 * Q.MvpolyPolyStruct30 * expDef_46 Q := by rw [h_step_hyp_24152]; linarith [mul_le_mul_of_nonneg_right val_fld_4140 prop_fld_1538]
  have h_exp_hyp_76 : Q.D.lo ≤ g.β * Q.MvpolyPolyStruct30 := Q.D.lo_le.trans Q.sum_le_lem_802.1
  have h_le_hyp_15048 : 0 < Q.D.lo := by linarith [Q.D.convex_measure_le_lem_1784]
  have h_le_hyp_10046 : 0 ≤ schemesCurvesDef_666 Q := by rw [artin_galois_eq_lem_4258]; exact mul_nonneg he0.le (mul_nonneg (by linarith) h_le_hyp_15048.le)
  have h_le_hyp_5778 : schemesCurvesDef_666 Q ≤ M * Q.MvpolyPolyStruct30 := by
    rw [artin_galois_eq_lem_4258]
    have a := mul_le_mul_of_nonneg_left h_exp_hyp_76 (by linarith : (0 : ℝ) ≤ PolynomialRingsNs1260)
    have b : 0 ≤ PolynomialRingsNs1260 * Q.D.lo := mul_nonneg (by linarith) h_le_hyp_15048.le
    have c := mul_le_of_le_one_left b he1
    rw [h_log_hyp_324]; linarith
  have h_le_hyp_3806 : schemesCurvesDef_666 Q ≤ M * Q.MvpolyPolyStruct30 ^ 3 :=
    h_le_hyp_5778.trans (mul_le_mul_of_nonneg_left (hZ2.trans h_le_hyp_5378) prop_fld_1538)
  have h_le_hyp_12366 : sc.T ^ (-20 : ℤ) ≤ δ := (artin_galois_le_lem_1616 val_fld_5822 (by norm_num)).trans h_step_hyp_42658
  have h_le_hyp_1528 : sc.T ^ (-9 : ℤ) ≤ δ := (artin_galois_le_lem_1616 val_fld_5822 (by norm_num)).trans h_step_hyp_42658
  have h_le_hyp_12614 : (0 : ℝ) ≤ sc.T ^ (-20 : ℤ) := zpow_nonneg val_fld_2864.le _
  have h_le_hyp_3416 : (0 : ℝ) ≤ sc.T ^ (-9 : ℤ) := zpow_nonneg val_fld_2864.le _
  have h_step_hyp_48892 : Q.D.o ≤ 20 * g.β * δ := by
    unfold ArtinGaloisNs750.o; exact mul_le_mul_of_nonneg_left h_le_hyp_12366 (by linarith)
  have h_step_hyp_57148 : Q.E.o ≤ 20 * g.β * δ := by
    unfold ArtinGaloisNs750.o; exact mul_le_mul_of_nonneg_left h_le_hyp_12366 (by linarith)
  have h_ne_zero_hyp_1678 : 0 ≤ Q.D.o := by unfold ArtinGaloisNs750.o; exact mul_nonneg (by linarith) h_le_hyp_12614
  have h_le_hyp_4572 : 0 ≤ Q.E.o := by unfold ArtinGaloisNs750.o; exact mul_nonneg (by linarith) h_le_hyp_12614
  have h_le_hyp_13796 : Q.D.artinGaloisDef_346 ≤ 4 * δ := by
    unfold ArtinGaloisNs750.artinGaloisDef_346; exact mul_le_mul_of_nonneg_left h_le_hyp_1528 (by norm_num)
  have h_le_hyp_12848 : Q.E.artinGaloisDef_346 ≤ 4 * δ := by
    unfold ArtinGaloisNs750.artinGaloisDef_346; exact mul_le_mul_of_nonneg_left h_le_hyp_1528 (by norm_num)
  have h_le_hyp_8468 : 0 ≤ Q.D.artinGaloisDef_346 := by unfold ArtinGaloisNs750.artinGaloisDef_346; exact mul_nonneg (by norm_num) h_le_hyp_3416
  have h_le_hyp_1830 : artinGaloisDef_1348 Q ≤ 2 * Q.MvpolyPolyStruct30 * δ := by
    unfold artinGaloisDef_1348; exact hyT.trans (mul_le_mul_of_nonneg_left h_step_hyp_42658 (by linarith))
  have h_le_hyp_2380 : artinGaloisDef_206 Q ≤ 23 * M * Q.MvpolyPolyStruct30 * δ := by
    unfold artinGaloisDef_206
    rw [← h_step_hyp_51788]
    have hX : Q.D.o + Q.D.lo * Q.val_fld_6330 + g.β * (norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) ≤
        23 * g.β * Q.MvpolyPolyStruct30 * δ := by
      have a := mul_le_mul h_exp_hyp_76 h_step_hyp_50992 h_ne_zero_hyp_2022 (mul_nonneg h_ne_zero_hyp_1696.le h_diff_hyp.le)
      have b : g.β * ((norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) ≤ g.β * (2 * Q.MvpolyPolyStruct30 * δ) :=
        mul_le_mul_of_nonneg_left (hyT.trans (mul_le_mul_of_nonneg_left h_step_hyp_42658 (by linarith))) h_ne_zero_hyp_1696.le
      have c := mul_le_mul_of_nonneg_left val_fld_588 (by positivity : (0 : ℝ) ≤ 20 * g.β * δ)
      linarith
    have := mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ PolynomialRingsNs1260)
    rw [h_log_hyp_324]; linarith
  have h_step_hyp_46588 : artinGaloisDef_1610 Q ≤ 27 * M * Q.MvpolyPolyStruct30 ^ 2 * δ := by
    unfold artinGaloisDef_1610
    have a := mul_le_mul h_le_hyp_5778 h_step_hyp_45158 hF0 (mul_nonneg prop_fld_1538 h_diff_hyp.le)
    have b := mul_le_mul a h_le_hyp_13796 h_le_hyp_8468 (mul_nonneg (mul_nonneg prop_fld_1538 h_diff_hyp.le) h_diff_hyp.le)
    have c := mul_le_mul_of_nonneg_left hZ2 (by positivity : (0 : ℝ) ≤ 23 * M * δ)
    linarith
  have h_step_hyp_43854 : primeDef_204 Q ≤ 6 * Q.MvpolyPolyStruct30 * r := by
    unfold primeDef_204
    have h_measurable_hyp_14 := Q.E.MatrixLinearNs2022.prop_fld_398
    have h_le_hyp_13260 : 0 < Q.E.MatrixLinearNs2022.MatrixLinearNs298 := by linarith
    have h_le_hyp_3016 : 0 ≤ Q.E.hi := by linarith [Q.E.convex_measure_le_lem_1784, Q.E.lo_le]
    have h_step_hyp_61424 : 0 ≤ Q.E.hi * Q.val_fld_6330 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ) :=
      add_nonneg (mul_nonneg h_le_hyp_3016 h_ne_zero_hyp_2022) (mul_nonneg (mul_nonneg h_ne_zero_hyp_1696.le (sq_nonneg _)) h_le_hyp_3066)
    have h_le_hyp_11880 : Q.E.hi * Q.val_fld_6330 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ) ≤ 2 * g.β * Q.MvpolyPolyStruct30 ^ 2 * δ := by
      have a := mul_le_mul Q.sum_le_lem_802.2 h_step_hyp_50992 h_ne_zero_hyp_2022 (mul_nonneg h_ne_zero_hyp_1696.le h_diff_hyp.le)
      have b := mul_le_mul_of_nonneg_left (artin_galois_ne_zero_lem_792 val_fld_5822) h_ne_zero_hyp_1696.le
      have polynomial_rings_eq_lem_4406 := mul_le_mul_of_nonneg_left h_step_hyp_42658 h_ne_zero_hyp_1696.le
      have c := mul_le_mul_of_nonneg_left hZ2 (by positivity : (0 : ℝ) ≤ g.β * δ)
      have d := mul_le_mul_of_nonneg_left (val_fld_588.trans hZ2) (by positivity : (0 : ℝ) ≤ g.β * δ)
      linarith
    have h_step_hyp_60384 : 2 * Q.E.witt_subspace_eq_lem_2268 Q.val_fld_6330 / (Q.E.cur.k : ℝ) ≤
        2 * Q.E.MatrixLinearNs2022.MatrixLinearNs298 * (Q.E.hi * Q.val_fld_6330 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ)) := by
      unfold ArtinGaloisNs750.witt_subspace_eq_lem_2268
      rcases eq_or_ne (Q.E.cur.k : ℝ) 0 with hk | hk
      · rw [hk, div_zero]; exact mul_nonneg (by linarith) h_step_hyp_61424
      · exact le_of_eq (by rw [div_eq_iff hk]; ring)
    have core_arithmetic_prop_lem_2620 : 2 * Q.E.MatrixLinearNs2022.MatrixLinearNs298 * (Q.E.hi * Q.val_fld_6330 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ)) ≤
        (2 * Q.MvpolyPolyStruct30 * r * Q.E.MatrixLinearNs2022.MatrixLinearNs298) ^ 2 := by
      have a := mul_le_mul_of_nonneg_left h_le_hyp_11880 (by linarith : (0 : ℝ) ≤ 2 * Q.E.MatrixLinearNs2022.MatrixLinearNs298)
      have b := mul_le_mul_of_nonneg_left h_measurable_hyp_14 (by positivity : (0 : ℝ) ≤ 4 * Q.E.MatrixLinearNs2022.MatrixLinearNs298 * Q.MvpolyPolyStruct30 ^ 2 * δ)
      have e : (2 * Q.MvpolyPolyStruct30 * r * Q.E.MatrixLinearNs2022.MatrixLinearNs298) ^ 2 = 4 * Q.E.MatrixLinearNs2022.MatrixLinearNs298 * Q.MvpolyPolyStruct30 ^ 2 * δ * Q.E.MatrixLinearNs2022.MatrixLinearNs298 := by
        rw [← norm_le_lem_480]; ring
      linarith
    have hsq : √(2 * Q.E.witt_subspace_eq_lem_2268 Q.val_fld_6330 / (Q.E.cur.k : ℝ)) ≤ 2 * Q.MvpolyPolyStruct30 * r * Q.E.MatrixLinearNs2022.MatrixLinearNs298 :=
      (Real.sqrt_le_sqrt (h_step_hyp_60384.trans core_arithmetic_prop_lem_2620)).trans_eq
        (Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h_diff_hyp.le) hr0) h_le_hyp_13260.le))
    have log_height_le_lem_26 : √(2 * Q.E.witt_subspace_eq_lem_2268 Q.val_fld_6330 / (Q.E.cur.k : ℝ)) / Q.E.MatrixLinearNs2022.MatrixLinearNs298 ≤ 2 * Q.MvpolyPolyStruct30 * r := by
      rw [div_le_iff₀ h_le_hyp_13260]; exact hsq
    have h3 := mul_le_mul_of_nonneg_right val_fld_588 hr0
    linarith
  have h_exp_hyp_36 : expDef_46 Q ^ 2 * artinGaloisDef_1348 Q + 2 * expDef_46 Q * artinGaloisDef_1610 Q ≤ (11 * Q.MvpolyPolyStruct30 ^ 2 * r * expDef_46 Q) ^ 2 := by
    have hε0 := h_lt_hyp_2054.le
    have a := mul_le_mul_of_nonneg_left h_le_hyp_1830 (sq_nonneg (expDef_46 Q))
    have b := mul_le_mul_of_nonneg_left h_step_hyp_46588 (by linarith : 0 ≤ 2 * expDef_46 Q)
    have c := mul_le_mul_of_nonneg_left h_step_hyp_58622 (by positivity : (0 : ℝ) ≤ 2 * expDef_46 Q * 27 * Q.MvpolyPolyStruct30 ^ 2 * δ)
    have hq : (0 : ℝ) ≤ δ * expDef_46 Q ^ 2 := by positivity
    have d1 := mul_le_mul_of_nonneg_right ((hZ2.trans h_le_hyp_5378).trans h_le_hyp_6814) hq
    have d2 := mul_le_mul_of_nonneg_right h_le_hyp_6814 hq
    have d3 : (0 : ℝ) ≤ Q.MvpolyPolyStruct30 ^ 4 * (δ * expDef_46 Q ^ 2) := by positivity
    have e : (11 * Q.MvpolyPolyStruct30 ^ 2 * r * expDef_46 Q) ^ 2 = 121 * (Q.MvpolyPolyStruct30 ^ 4 * (δ * expDef_46 Q ^ 2)) := by rw [← norm_le_lem_480]; ring
    linarith
  have h_le_hyp_15132 : √(expDef_46 Q ^ 2 * artinGaloisDef_1348 Q + 2 * expDef_46 Q * artinGaloisDef_1610 Q) ≤ 11 * Q.MvpolyPolyStruct30 ^ 2 * r * expDef_46 Q :=
    (Real.sqrt_le_sqrt h_exp_hyp_36).trans_eq (Real.sqrt_sq (by positivity))
  have core_arithmetic_exists_lem_630 := artin_galois_le_of_exp_lem_2 Q hb
  have t1 : schemesCurvesDef_666 Q * Q.val_fld_6330 ≤ M * Q.MvpolyPolyStruct30 ^ 3 * r :=
    mul_le_mul h_le_hyp_3806 (h_step_hyp_50992.trans hδr) h_ne_zero_hyp_2022 (by positivity)
  have t2 : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.o ≤ 20 * (M * Q.MvpolyPolyStruct30 ^ 3 * r) := by
    have a := mul_le_mul h_eq_hyp_4192 h_step_hyp_57148 h_le_hyp_4572 (by positivity)
    have b := mul_le_mul h_step_hyp_23850 hδr prop_fld_1244.le prop_fld_1538
    have c := mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ 20 * Q.MvpolyPolyStruct30 ^ 3)
    linarith
  have hA : schemesCurvesDef_666 Q * norm_integral_eq_of_measurable_lem (S.CoreArithmeticNs2796 Q.D.MatrixLinearNs2022.X) + expDef_46 Q * norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) ≤ 2 * M * Q.MvpolyPolyStruct30 ^ 2 := by
    have a := mul_le_mul h_le_hyp_5778 h_step_hyp_45158 hF0 (mul_nonneg prop_fld_1538 h_diff_hyp.le)
    have b := mul_le_mul h_le_hyp_10118 h_step_hyp_43908 hy0 prop_fld_1538
    have c := mul_le_mul_of_nonneg_left hZ2 prop_fld_1538
    linarith
  have h_ne_zero_hyp_1368 : 0 ≤ schemesCurvesDef_666 Q * norm_integral_eq_of_measurable_lem (S.CoreArithmeticNs2796 Q.D.MatrixLinearNs2022.X) + expDef_46 Q * norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) :=
    add_nonneg (mul_nonneg h_le_hyp_10046 hF0) (mul_nonneg h_lt_hyp_2054.le hy0)
  have matrix_linear_le_lem_2088 := mul_le_mul h_step_hyp_43854 hA h_ne_zero_hyp_1368 (by positivity : (0 : ℝ) ≤ 6 * Q.MvpolyPolyStruct30 * r)
  have matrix_linear_lt_lem_352 := mul_le_mul h_le_hyp_10638 h_le_hyp_15132 (Real.sqrt_nonneg _) (by linarith : (0 : ℝ) ≤ 2 * Q.MvpolyPolyStruct30)
  have u1 := mul_le_mul_of_nonneg_right h_step_hyp_58622 (by positivity : (0 : ℝ) ≤ Q.MvpolyPolyStruct30 ^ 3 * r)
  have core_arithmetic_eq_lem_20322 := mul_le_mul_of_nonneg_right h_le_hyp_6814 (mul_nonneg hr0 h_lt_hyp_2054.le)
  have key : expDef_46 Q * tensorLiouvilleDef_126 Q.artinGaloisDef_196 Q.IsArtinGaloisExistsPred100 ≤ expDef_46 Q * (tensorLiouvilleDef_126 (S.zmodZmodDef (Q.xs Q.D.c₀)) (S.zmodZmodDef Q.u') + 88 * (Q.MvpolyPolyStruct30 ^ 4 * r)) := by
    linarith only [core_arithmetic_exists_lem_630, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, u1, core_arithmetic_eq_lem_20322]
  have hfin := le_of_mul_le_mul_left key h_lt_hyp_2054
  have f1 := mul_le_mul (h_card_le_hyp_64 4 (by norm_num)) h_step_hyp_8184 hr0 h_le_hyp_9470
  have f2 : (0 : ℝ) ≤ Q.MvpolyPolyStruct30 ^ (1000 : ℝ) * δ ^ ((1 : ℝ) / 8) := mul_nonneg h_le_hyp_9470 (Real.rpow_nonneg prop_fld_1244.le _)
  linarith only [hfin, f1, f2]

end ArtinGaloisNs2442

theorem exp_le_lem_240 : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (h_step_hyp_47426 h_step_hyp_44734 : Type) [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] (N : ℕ) [NeZero N]
    (AlgebraicNumbers : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : ArtinGaloisStruct10 w.toExt)
    (p : CoreArithmeticNs226 L) (S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p) (Q : ArtinGaloisNs2042 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S),
    ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo) →
    tensorLiouvilleDef_126 Q.artinGaloisDef_196 Q.IsArtinGaloisExistsPred100 ≤ tensorLiouvilleDef_126 (S.zmodZmodDef (Q.xs Q.D.c₀)) (S.zmodZmodDef Q.u') + K * Q.MvpolyPolyStruct30 ^ K * (Q.val_fld_6330 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  refine ⟨1000, by norm_num, ?_⟩
  intro w sc g c σ₀ _ _ h_step_hyp_47426 h_step_hyp_44734 _ _ _ _ N _ AlgebraicNumbers _ C _ _ cp p S Q hb
  exact ArtinGaloisNs2442.artin_galois_le_of_exp_lem_8 Q hb

end ArtinDedekindLSeries.ArtinGaloisNs66
