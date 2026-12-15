import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace CoreArithmeticNs3340

theorem core_arithmetic_eq_of_sum_lem_70 (k : ℕ) : ∑ v : Fin (k + 2), (tendstoCardNcardDef v : ℝ) = 2 + k / 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [tendstoCardNcardDef, Fin.val_succ]
  ring

end CoreArithmeticNs3340

theorem core_arithmetic_eq_lem_19848 : CoreArithmeticNs3340 := by
  intro K A d C n j s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hs hj h_le_hyp_11480 h_le_hyp_440
  have ok := hs.ok
  obtain ⟨C', rfl, prod_prop_lem⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2242 (C₀ := 10) hA le_rfl 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  have prod_prop_lem := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 prod_prop_lem s ok
  have hw := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3912 s ok
  have h_dvd_hyp_98 := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 8 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))
    (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))) s ok
  obtain ⟨ht, core_arithmetic_prop_lem_1342, h_le_hyp_4776⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518 s ok
  rw [pow_one] at h_dvd_hyp_98
  have hlo : 0 ≤ lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam := by linarith [hw.convex_measure_le_lem_1784]
  have e : (zmodDef_76 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam : ℝ) = lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam := Real.coe_toNNReal _ hlo
  have matrix_eq_zero_lem_168 : 1 ≤ s.J := by linarith
  obtain ⟨w, hw₀, -, h_step_hyp_26672⟩ := prod_prop_lem U.y₁ U.y₂ _ _ _ _ U.val_fld_1484 U.val_fld_2850 (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  set c := zmodDef_76 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam
  have hz := hw₀.smul hA c
  set R := ⌈(c : ℝ) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s + 1 + (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s + 1) + 1) + 2⌉₊
  have round : ∀ v : Fin (sum_exists_lem_32 (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + 2), ∃ u, A.ConvexMeasureReductionNs2 u ∧ IsConvexMeasureEqPred84 u 1 R ∧
      d.D u ≤ tendstoCardNcardDef v * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) ∧ dist u (tendstoCardNcardDef v • c • w) ≤ 2 ∧ |u.integrable_integral_eq_of_tendsto_lem| ≤ 2 := by
    intro v
    have core_arithmetic_eq_lem_15176 : (tendstoCardNcardDef v : ℝ) ≤ 1 := by unfold tendstoCardNcardDef; split_ifs <;> norm_num
    obtain ⟨u, fin, IsConvexMeasureLePred64, hD, sum_ne_zero_of_abs_lem, mean⟩ := (hz.smul hA (tendstoCardNcardDef v)).convex_measure_prop_lem hA one_pos
      (R' := R) (by
        refine le_trans ?_ (Nat.le_ceil _)
        have : 0 ≤ (c : ℝ) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s + 1 + (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s + 1) + 1) := by positivity
        nlinarith [(tendstoCardNcardDef v).2])
    exact ⟨u, fin, IsConvexMeasureLePred64, hD, by simpa using sum_ne_zero_of_abs_lem, by simpa using mean⟩
  choose u fin IsConvexMeasureLePred64 hD sum_ne_zero_of_abs_lem mean using round
  have h_eq_hyp_8354 : ∀ v, (tendstoCardNcardDef v • U.g v • c • w).integrable_integral_eq_of_tendsto_lem = 0 := fun v => by
    rw [FilteredRingGrading.integral_le_lem_12, (convex_measure_eq_lem_924 _ _).2, hz.mean, mul_zero]
  have h_step_hyp_47996 : ∀ v, dist (U.g v • u v) (tendstoCardNcardDef v • U.g v • c • w) ≤ 2 := fun v => by
    rw [← smul_comm (U.g v) (tendstoCardNcardDef v), _root_.dist_smul]
    exact sum_ne_zero_of_abs_lem v
  refine ⟨fun v => U.g v • c • w, fun v => U.g v • u v, R, norm_integral_eq_of_measurable_lem (c • w), ?_, fun v => ⟨(fin v).matrix_linear_eq_lem_120 _,
    convex_measure_iff_lem_166.1 ((convex_measure_prop_lem_1528 (U.g v)).2 (IsConvexMeasureLePred64 v)), by rw [(convex_measure_eq_lem_924 _ _).2]; exact mean v, by rw [norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, ← _root_.dist_smul (U.g v) (c • w) 0, convex_measure_eq_zero_lem_972], h_step_hyp_47996 v,
    (abs_le_lem_1176 (convex_measure_eq_lem_2252 A) _ (h_eq_hyp_8354 v)).1.trans (h_step_hyp_47996 v)⟩, ?_, ?_⟩
  · have hc : (c : ℝ) ≤ s.lam := e ▸ hw.lo_le
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    nlinarith
  · calc ∑ v, d.D (U.g v • u v) = ∑ v, d.D (u v) := Finset.sum_congr rfl fun v _ => d.convex_measure_eq_lem_2552 _ (fin v)
      _ ≤ ∑ v, (tendstoCardNcardDef v : ℝ) * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) := Finset.sum_le_sum fun v _ => hD v
      _ = _ := by
        rw [← Finset.sum_mul, CoreArithmeticNs3340.core_arithmetic_eq_of_sum_lem_70, e, matrix_linear_eq_lem_60]
        push_cast
        ring
  · have hti : lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * s.convexMeasureDef_126 1 ≤ 1 := by
      rw [Sc.convexMeasureDef_126, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    refine ((U.core_arithmetic_eq_lem_3856.core_arithmetic_eq_lem_264 U.lift₂).core_arithmetic_eq_lem_264 h_step_hyp_26672).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [convex_measure_eq_lem_3732]
    refine ConvexMeasureNs64.matrix_linear_le_of_zmod_lem (𝒮 p) hj ⟨zero_le_one, le_rfl⟩ U.val_fld_108 U.val_fld_3066 (fun E E' hE h_exp_le_hyp_114 => ?_) _ (U.hat p v).1
      (U.hat p v).2
    rw [ConvexMeasureNs64.convexMeasureDef_462, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566, ConvexMeasureIncNs.convex_measure_eq_lem_510, MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem, e]
    have h₄ := (dist_triangle _ _ _).trans (add_le_add h₃ (convex_measure_eq_lem_7224 _ _ ((𝒮 p).convexMeasureDef_4 ((𝒮 p).T.PolynomialRingsNs2238 j 1 E))
      ((𝒮 p).convexMeasureDef_4 ((𝒮 p).T.G j E'))))
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo, h₁ E hE, h₂ E' h_exp_le_hyp_114]

end Arithmetic2.E.CoreArithmeticNs3914
