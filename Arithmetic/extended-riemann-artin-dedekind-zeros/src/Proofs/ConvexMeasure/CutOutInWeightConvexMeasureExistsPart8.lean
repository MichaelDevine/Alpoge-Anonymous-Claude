module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs1382ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs976ConvexMeasureLog
public import Proofs.CoreArithmetic.CoreArithmeticNs2586LogAbsNe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasure428
public import Proofs.ConvexMeasure.ConvexMeasureNs158LogLe716

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

def IsConvexMeasureExistsPred60 : Prop :=
  ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e mvpolyPolyDef_184 S₁ h_step_hyp_30626 z : ℝ} {R₀ : ℕ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs1482.IsTendstoEqPred20 sc → 1 ≤ h →
    ∀ s : CoreArithmeticNs130.CoreArithmeticNs3078 w sc h η β r Φ q q₁ h_step_hyp_58240 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    PolynomialRingsNs52.ConvexMeasureStruct30 mvpolyPolyDef_184 S₁ h_step_hyp_30626 → Real.log q ≤ z → 1 ≤ z →
    convexMeasureDef_756 h * convexMeasureDef_276 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (convexMeasureDef_68 β r + 1) + C * Real.sqrt (convexMeasureDef_68 β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * convexMeasureDef_276 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (convexMeasureDef_68 β r + 1) ≤ S₁ → convexMeasureDef_276 β r * (convexMeasureDef_68 β r + 1) ^ 2 * D ≤ mvpolyPolyDef_184 / 10 ^ 10 → 0 ≤ R → 0 ≤ o →
    WittSubspaceNs42 (convexMeasureDef_618 h q' R₀ (artinGaloisDef_42 (β := β) s.y)) (R₀ / (convexMeasureDef_756 h * convexMeasureDef_276 β r) + C * (Real.sqrt (convexMeasureDef_68 β r + 1) * o + h_step_hyp_30626 + 1))
      ((∑ l, (convexMeasureDef_380 β r l : ℝ)) * D + C * convexMeasureDef_756 h * convexMeasureDef_276 β r * (convexMeasureDef_68 β r + 1) * (ν + o + 1) ^ 2 +
        C * R₀ * Real.log (2 * R₀) / (convexMeasureDef_756 h * convexMeasureDef_276 β r) + C * (convexMeasureDef_68 β r + 1) ^ 2 * S₁ ^ 6 * Real.log mvpolyPolyDef_184)
      (C * (Real.sqrt (convexMeasureDef_68 β r + 1) * o + h_step_hyp_30626 + 1 / (convexMeasureDef_756 h * convexMeasureDef_276 β r)))

theorem convex_measure_eq_lem_5928 : IsConvexMeasureExistsPred60 := by
  obtain ⟨MatrixLinearNs730, hCf⟩ := CoreArithmeticNs2586.log_abs_ne_zero_of_inj_lem
  refine ⟨10 ^ 40 * (|MatrixLinearNs730| + 1), ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ h_step_hyp_58240 k₀ D R o ν lo U δ δ₁ S Λ e mvpolyPolyDef_184 S₁ h_step_hyp_30626 z R₀ hnum _ h_step_hyp_26740 s _ _
    h_card_lt_hyp hlq matrix_linear_eq_lem_13028 hR₀ _ hS₁ h_mem_hyp_3828 h_step_hyp_14068 h_le_hyp_1724
  have h_le_hyp_14542 : (10 : ℝ) ^ 40 ≤ 10 ^ 40 * (|MatrixLinearNs730| + 1) := by linarith [abs_nonneg MatrixLinearNs730]
  have hK0 : (0 : ℝ) ≤ 10 ^ 40 * (|MatrixLinearNs730| + 1) := by linarith
  have hr1 : 1 ≤ r := hnum.prop_fld_2116
  have h_le_hyp_11036 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have h_le_hyp_2242 : (0 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) := Nat.cast_nonneg _
  have h_le_hyp_5268 : (2 : ℝ) ≤ (convexMeasureDef_276 β r : ℝ) := by unfold convexMeasureDef_276; push_cast; linarith
  have ha : 7 / 5 ≤ convexMeasureDef_756 h := by unfold convexMeasureDef_756; linarith
  have core_arithmetic_eq_lem_1284 : 1 ≤ convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) := by
    have := mul_le_mul ha h_le_hyp_5268 (by norm_num) (by linarith); linarith
  have hnn : 0 ≤ convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) := by linarith
  have htc : ((Real.toNNReal (convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ)) : ℝ≥0) : ℝ) = convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) :=
    Real.coe_toNNReal _ hnn
  have h_ne_hyp_304 : (1 : ℝ≥0) ≤ Real.toNNReal (convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ)) := by
    rw [← NNReal.coe_le_coe, htc]; simpa using core_arithmetic_eq_lem_1284
  have hδ1 := h_card_lt_hyp.prop_fld_2226
  have h_le_hyp_4056 := h_card_lt_hyp.prop_fld_2148
  have prop_fld_1244 : 0 < h_step_hyp_30626 := lt_of_lt_of_le (one_div_pos.mpr (by linarith)) h_card_lt_hyp.prop_fld_1112
  have h_log_le_hyp_826 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have h_log_le_hyp_450 : 0 ≤ Real.log mvpolyPolyDef_184 := Real.log_nonneg (by linarith [h_card_lt_hyp.prop_fld_1016])
  have val_fld_4070 : (0 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) := Nat.cast_nonneg _
  have h_ne_zero_hyp_1368 := Real.sqrt_nonneg ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1)
  have h_step_hyp_61424 : 0 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁ := mul_nonneg h_ne_zero_hyp_1368 h_log_le_hyp_826
  have hB1 : 1 ≤ Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have h_prod_ne_zero_hyp_6 : 0 ≤ ∑ l, (convexMeasureDef_380 β r l : ℝ) := Finset.sum_nonneg fun l _ => NNReal.coe_nonneg _
  obtain ⟨hw1, core_arithmetic_exists_lem_718, hσ1, h_log_height_hyp_40, h_mem_hyp_3278, hRS, h_le_hyp_10214, h_le_hyp_1704, h_step_hyp_41104⟩ := ConvexMeasureNs158.log_sqrt_le_lem_58 h_le_hyp_14542 h_le_hyp_5268 h_le_hyp_2242 val_fld_4070 matrix_linear_eq_lem_13028 h_step_hyp_14068 h_prod_ne_zero_hyp_6
    (ConvexMeasureNs158.sum_le_lem_1260 β r) h_card_lt_hyp hS₁ h_mem_hyp_3828
  have h_mem_hyp_874 := ConvexMeasureNs1382.convex_measure_prop_of_log_lem_60 (β := β) h_card_lt_hyp hw1 core_arithmetic_exists_lem_718 s.rat
  have hH : Real.log (∏ _α : ArtinGaloisNs1314 Φ β r, (q : ℝ)) ≤
      Real.sqrt (((convexMeasureDef_68 β r : ℝ) + 1) * ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1)) ^ 2 := by
    have hc : Fintype.card (ArtinGaloisNs1314 Φ β r) = Fintype.card (Φ × Fin (r + 1)) * (convexMeasureDef_68 β r + 1) := by
      show Fintype.card ((Φ × Fin (r + 1)) × Fin (convexMeasureDef_68 β r + 1)) = _
      rw [Fintype.card_prod, Fintype.card_fin]
    have h_step_hyp_62912 : 0 ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1 := by
      have := mul_nonneg val_fld_4070 (by linarith : (0 : ℝ) ≤ z); linarith
    rw [Finset.prod_const, Finset.card_univ, hc, Real.log_pow, Real.sq_sqrt (mul_nonneg (by linarith) h_step_hyp_62912)]
    push_cast
    have := mul_le_mul_of_nonneg_left hlq (mul_nonneg val_fld_4070 (by linarith : (0 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 1))
    linarith
  have h_step_hyp_4362 := fun i : Fin 3 =>
    ConvexMeasureNs976.convex_measure_prop_of_log_prod_lem_6 h_card_lt_hyp (some (primeDef_168 i)) q' hr1 hσ1 h_log_height_hyp_40 hH h_mem_hyp_3278 hRS h_le_hyp_10214 h_le_hyp_1704 h_mem_hyp_874
  by_cases hX : ∃ X₀ : towerBound → CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => q'), MatrixLinearNs1134 X₀
  swap
  · intro X h_det_hyp_82
    exact absurd ⟨X, h_det_hyp_82⟩ hX
  obtain ⟨X₀, h_step_hyp_40824⟩ := hX
  have hX1 : 1 ≤ R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁ := by linarith
  obtain ⟨hasDerivDef_8, hz, hfin, hDz, hdist, h_mem_hyp_2010⟩ := PolynomialRingsNs52.convex_measure_prop_of_inj_lem_6 (k := 3) (by norm_num) inj_eq_lem_68 h_ne_hyp_304
    (R₀ := R₀) h_step_hyp_4362 (by
      rw [htc]
      linarith [ConvexMeasureNs158.convex_measure_le_lem_702 (R := R) core_arithmetic_eq_lem_1284 h_le_hyp_14542 h_le_hyp_2242 hX1 hB1 h_le_hyp_1724 hδ1 (by linarith) h_step_hyp_41104 hR₀]) X₀ h_step_hyp_40824
  have hcp : IsInjNeZeroPred primeDef_168 ((0 : ℤ), (1 : ℤ)) := ⟨by norm_num, fun v => by fin_cases v <;> simp [primeDef_168]⟩
  have matrix_eq_zero_lem_168 : 0 ≤ convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) * (10 ^ 40 * (|MatrixLinearNs730| + 1) *
      (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁) * ((convexMeasureDef_68 β r : ℝ) + 1) +
      10 ^ 40 * (|MatrixLinearNs730| + 1) * Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * (o + 1)) :=
    mul_nonneg hnn (add_nonneg (mul_nonneg (mul_nonneg hK0 (by linarith)) (by linarith))
      (mul_nonneg (mul_nonneg hK0 (by linarith)) (by linarith)))
  have h_le_hyp_446 : (2 : ℝ) ≤ R₀ := by linarith
  have h_le_hyp_6202 : 1 ≤ R₀ := by exact_mod_cast (show (1 : ℝ) ≤ R₀ by linarith)
  have hF := hCf w inj_eq_lem_68 hasDerivDef_8 R₀ hz hfin (by norm_num) h_le_hyp_6202 2 (by norm_num)
    (fun v => by fin_cases v <;> simp [primeDef_168]) (fun v => by fin_cases v <;> simp [primeDef_168])
  obtain ⟨M, h_step_hyp_22732⟩ : ∃ M : ℝ, M = convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) * (Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * ν +
      (Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * o + h_step_hyp_30626 + 6 * h_step_hyp_30626)) + 4 := ⟨_, rfl⟩
  have h_lt_hyp_468 : 0 ≤ ν := le_trans (by unfold coreArithmeticDef_414; split_ifs; exacts [dist_nonneg, le_rfl]) s.abs_le_lem_2132
  have hnz : ∀ v, dist (hasDerivDef_8 v) 0 ≤ M := by
    intro v
    have h1 : dist (hasDerivDef_8 v) (_ • (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 v)) q' (artinGaloisDef_42 (β := β) s.y)).Y X₀) ≤ _ := hdist v
    rw [htc] at h1
    have hY := CoreArithmeticNs3666.abs_eq_fld (Real.toNNReal (convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ))) 0
      ((convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 v)) q' (artinGaloisDef_42 (β := β) s.y)).Y X₀)
    rw [CoreArithmeticNs3666.zero_smul', NNReal.coe_zero, sub_zero, htc, abs_of_nonneg hnn] at hY
    have core_arithmetic_eq_lem_23628 : coreArithmeticDef_414 (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 v)) q' (artinGaloisDef_42 (β := β) s.y)) =
        dist ((convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 v)) q' (artinGaloisDef_42 (β := β) s.y)).Y X₀) 0 := matrix_linear_exists_lem_1344 _ X₀ h_step_hyp_40824
    have h3 : coreArithmeticDef_414 (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 v)) q' (artinGaloisDef_42 (β := β) s.y)) ≤ Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * ν :=
      (ConvexMeasureNs158.convex_measure_prop_lem_410 hr1 _ q' _).trans ((ConvexMeasureNs1382.convex_measure_prop_lem_534 (β := β) s.y).trans
        (mul_le_mul_of_nonneg_left s.abs_le_lem_2132 (Real.sqrt_nonneg _)))
    have h4 := dist_triangle (hasDerivDef_8 v)
      ((Real.toNNReal (convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ))) • (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 v)) q' (artinGaloisDef_42 (β := β) s.y)).Y X₀) 0
    have h5 := mul_le_mul_of_nonneg_left h3 hnn
    rw [core_arithmetic_eq_lem_23628] at h5
    rw [h_step_hyp_22732]
    linarith
  have prop_fld_1538 : 0 ≤ M := le_trans dist_nonneg (hnz 0)
  have h_le_hyp_9800 : ∑ v, norm_integral_eq_of_measurable_lem (hasDerivDef_8 v) ^ 2 ≤ 3 * M ^ 2 := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun v => norm_integral_eq_of_measurable_lem (hasDerivDef_8 v) ^ 2) (M ^ 2) (fun v _ => by
      show dist (hasDerivDef_8 v) 0 ^ 2 ≤ M ^ 2
      rw [sq, sq]; exact mul_self_le_mul_self dist_nonneg (hnz v))
    simpa using this
  have h_sum_le_hyp_52 : 0 ≤ ∑ v, norm_integral_eq_of_measurable_lem (hasDerivDef_8 v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have h_step_hyp_56438 := Finset.sum_le_card_nsmul Finset.univ (fun v => w.d.D (hasDerivDef_8 v)) _ (fun v _ => hDz v)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, htc] at h_step_hyp_56438
  have h_le_hyp_7432 : 0 ≤ Real.log (2 * ((2 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
  have val_fld_1586 : Real.log (2 * ((2 : ℕ) : ℝ)) ≤ 7 / 5 := by
    have e : Real.log (2 * ((2 : ℕ) : ℝ)) = Real.log 2 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [e]; linarith [Real.log_two_lt_d9]
  have h_log_le_hyp_662 : 0 ≤ Real.log (2 * ((3 : ℕ) : ℝ) * R₀) := Real.log_nonneg (by push_cast; linarith)
  have val_fld_2546 : Real.log (2 * ((3 : ℕ) : ℝ) * R₀) ≤ 2 * Real.log (2 * R₀) := by
    have e : (2 : ℝ) * ((3 : ℕ) : ℝ) * R₀ = 3 * (2 * R₀) := by push_cast; ring
    rw [e, Real.log_mul (by norm_num) (ne_of_gt (by linarith))]
    have := Real.log_le_log (by norm_num) (show (3 : ℝ) ≤ 2 * R₀ by linarith)
    linarith
  have h_step_hyp_54720 : 0 ≤ S₁ ^ 6 * Real.log mvpolyPolyDef_184 := mul_nonneg (by positivity) h_log_le_hyp_450
  have key := ConvexMeasureNs158.convex_measure_prop_of_log_abs_lem_4 (t := convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ)) (r' := (convexMeasureDef_68 β r : ℝ))
    (ConvexMeasureNs670 := (∑ l, (convexMeasureDef_380 β r l : ℝ)) * D) (MatrixLinearNs1324 := S₁ ^ 6 * Real.log mvpolyPolyDef_184) (by norm_num) core_arithmetic_eq_lem_1284 le_rfl hB1
    (Real.sq_sqrt (by linarith)) h_lt_hyp_468 h_le_hyp_1724 hδ1 h_le_hyp_446 h_step_hyp_54720 h_le_hyp_7432 val_fld_1586 h_log_le_hyp_662 val_fld_2546 h_sum_le_hyp_52 prop_fld_1538 h_step_hyp_22732.le h_le_hyp_9800
    (by linarith) hF
  have abs_eq_lem_1044 : convexMeasureDef_618 h q' R₀ (artinGaloisDef_42 (β := β) s.y) = PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_68 (0, 1)
      (Real.toNNReal (convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ))) R₀ (fun i => convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) q' (artinGaloisDef_42 (β := β) s.y)) :=
    rfl
  rw [abs_eq_lem_1044]
  have hc := h_mem_hyp_2010 (0, 1) hcp
  simp only [Int.cast_zero, Int.cast_one, htc] at hc
  have h_step_hyp_1302 : 0 ≤ Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * o := mul_nonneg (by linarith) h_le_hyp_1724
  have h1t : 0 ≤ 1 / (convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ)) := by positivity
  refine witt_subspace_prop_lem_1006 hc ?_ ?_ ?_
  · have := div_le_self (by norm_num : (0 : ℝ) ≤ 5) core_arithmetic_eq_lem_1284
    have := mul_le_mul_of_nonneg_right (show (7 : ℝ) ≤ 10 ^ 40 * (|MatrixLinearNs730| + 1) by linarith)
      (show 0 ≤ Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * o + h_step_hyp_30626 + 1 by linarith)
    linarith
  · linarith
  · have e : 10 / (convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ)) = 10 * (1 / (convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ))) := by ring
    have := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ 10 ^ 40 * (|MatrixLinearNs730| + 1) by linarith)
      (show 0 ≤ Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * o + h_step_hyp_30626 + 1 / (convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ)) by linarith)
    linarith

end ArtinDedekindLSeries.CutOutInWeight
