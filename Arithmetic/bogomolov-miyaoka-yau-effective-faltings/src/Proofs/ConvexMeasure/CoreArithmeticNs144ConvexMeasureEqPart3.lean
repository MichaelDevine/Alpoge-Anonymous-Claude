import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace ConvexMeasureNs1822

open MeasureTheory Filter Hyperbolic

theorem convex_measure_eq_lem_30 : IsCoreArithmeticEqPred822 := by
  intro matrix_linear_eq_lem_7804 prod_eq_of_matrix_sum_lem ap ws polynomial_rings_eq_lem_3886 n Y _ _ C φ F s v hC hpc hφ hs hs0 core_arithmetic_eq_lem_15176 hF h_step_hyp_38258
  have hG : C.ConvexMeasureStruct48 := matrix_linear_eq_lem_7804.germ n Y C hC
  have hM : C.ContCompactStruct := matrix_linear_eq_lem_7804.mass n Y C hC
  have h_step_hyp_39002 : C.WittSubspaceWeightsNs4 := matrix_linear_eq_lem_7804.form n Y C hC
  have artin_galois_eq_lem_3870 : ∀ y ∈ C.base, ContDiffAt ℝ 2 s y := fun y hy =>
    (hs.contDiffAt (hC.isOpen.mem_nhds hy)).of_le (WithTop.coe_le_coe.mpr le_top)
  have h_mem_hyp_4058 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => 3 - s z - Real.exp (s z)) C.base :=
    (contDiffOn_const.sub hs).sub hs.exp
  have h_step_hyp_34548 : ContinuousOn (fun z => 4 * Real.exp (-s z)) C.base :=
    continuousOn_const.mul hs.continuousOn.neg.rexp
  have hpos : ∀ y ∈ C.base, 0 < 3 - s y - Real.exp (s y) ∧ 0 < 4 * Real.exp (-s y) := by
    intro y hy
    have h1 := hs0 y hy
    have h2 : Real.exp (s y) ≤ 1 := Real.exp_le_one_iff.mpr h1
    exact ⟨by linarith, by positivity⟩
  have h_diff_on_diff_eventually_hyp : ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, 0 ≤ F x ∧ ∀ a,
      0 ≤ (3 - s (C.p x) - Real.exp (s (C.p x))) * C.core_arithmetic_eq_of_matrix_lem_476 φ x a
        - derivDef_60 (fun z => 3 - s z - Real.exp (s z)) (C.p x) a
        - ‖diffDerivDef (fun z => 3 - s z - Real.exp (s z)) (C.p x) a‖ ^ 2 / (4 * Real.exp (-s (C.p x))) ∧
      ‖mvpoly_poly_eq_lem_28 (v x) a‖ ^ 2 ≤ F x * ((3 - s (C.p x) - Real.exp (s (C.p x))) * C.core_arithmetic_eq_of_matrix_lem_476 φ x a
        - derivDef_60 (fun z => 3 - s z - Real.exp (s z)) (C.p x) a
        - ‖diffDerivDef (fun z => 3 - s z - Real.exp (s z)) (C.p x) a‖ ^ 2
          / (4 * Real.exp (-s (C.p x)))) := by
    intro x hx
    obtain ⟨hF0, hFa⟩ := h_step_hyp_38258 x hx
    refine ⟨hF0, fun a => ?_⟩
    obtain ⟨h0, hle⟩ := hFa a
    have key := (prod_eq_of_matrix_sum_lem n s (C.p x) a (C.core_arithmetic_eq_of_matrix_lem_476 φ x a) (artin_galois_eq_lem_3870 _ hx) (hs0 _ hx)).2 (hφ.2 x hx a) h0
    exact ⟨h0.trans key, hle.trans (mul_le_mul_of_nonneg_left key hF0)⟩
  have h_exp_eq_hyp_6 := ap n Y C φ F (fun z => 3 - s z - Real.exp (s z)) (fun z => 4 * Real.exp (-s z)) v
    hC hpc hφ h_mem_hyp_4058 h_step_hyp_34548 hpos core_arithmetic_eq_lem_15176 hF h_diff_on_diff_eventually_hyp
  have hφc : ContinuousOn φ C.matrix_linear_prop_of_mvpoly_poly_lem_2 := (hG.smooth ℝ φ hφ.1).1
  have h_cont_hyp_62 : ContinuousOn (fun x => s (C.p x)) C.matrix_linear_prop_of_mvpoly_poly_lem_2 :=
    hs.continuousOn.comp hC.cont.continuousOn (fun x hx => hx)
  have hwc : ContinuousOn (fun x => ((3 - s (C.p x) - Real.exp (s (C.p x)))
      + 4 * Real.exp (-s (C.p x)))
      * Real.exp (φ x)) C.matrix_linear_prop_of_mvpoly_poly_lem_2 :=
    (((continuousOn_const.sub h_cont_hyp_62).sub h_cont_hyp_62.rexp).add
      (continuousOn_const.mul h_cont_hyp_62.neg.rexp)).mul hφc.rexp
  have h_lt_hyp_888 : ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, 0 < ((3 - s (C.p x) - Real.exp (s (C.p x))) + 4 * Real.exp (-s (C.p x)))
      * Real.exp (φ x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hpos _ hx
    positivity
  have prop_fld_1538 : 0 ≤ ∫ x, F x * Real.exp (-φ x) ∂C.μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hM.prop_fld_1678] with x hx
    exact mul_nonneg (h_step_hyp_38258 x hx).1 (Real.exp_pos _).le
  obtain ⟨u, hu, h_log_height_hyp_54⟩ := ws n Y C _ v _ hC hwc h_lt_hyp_888 (h_step_hyp_39002.exact v core_arithmetic_eq_lem_15176).1 prop_fld_1538 h_exp_eq_hyp_6
  obtain ⟨u', h_exists_hyp_20, hae⟩ := polynomial_rings_eq_lem_3886 n Y C u v hC core_arithmetic_eq_lem_15176 h_log_height_hyp_54
  refine ⟨u', h_exists_hyp_20, ?_⟩
  calc ∫⁻ x, wt u' (fun x => φ x - s (C.p x)) x ∂C.μ
      ≤ ∫⁻ x, 8 * ENNReal.ofReal (‖u x‖ ^ 2 / (((3 - s (C.p x) - Real.exp (s (C.p x)))
          + 4 * Real.exp (-s (C.p x))) * Real.exp (φ x))) ∂C.μ := by
        apply lintegral_mono_ae
        filter_upwards [hM.prop_fld_1678, hae] with x hx hxu
        rw [wt, hxu, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        obtain ⟨val_fld_5822, val_fld_6406⟩ := hpos _ hx
        have h_dvd_hyp_98 := (prod_eq_of_matrix_sum_lem n s (C.p x) 0 0 (artin_galois_eq_lem_3870 _ hx) (hs0 _ hx)).1
        have hT : 0 < (3 - s (C.p x) - Real.exp (s (C.p x))) + 4 * Real.exp (-s (C.p x)) := by
          linarith
        have he : Real.exp (s (C.p x)) ≤ 8 / ((3 - s (C.p x) - Real.exp (s (C.p x)))
            + 4 * Real.exp (-s (C.p x))) := by
          rw [le_div_iff₀ hT]; linarith
        have hE := Real.exp_pos (φ x)
        rw [show -(φ x - s (C.p x)) = s (C.p x) - φ x by ring, Real.exp_sub]
        calc ‖u x‖ ^ 2 * (Real.exp (s (C.p x)) / Real.exp (φ x))
            ≤ ‖u x‖ ^ 2 * ((8 / ((3 - s (C.p x) - Real.exp (s (C.p x)))
                + 4 * Real.exp (-s (C.p x)))) / Real.exp (φ x)) := by gcongr
          _ = 8 * (‖u x‖ ^ 2 / (((3 - s (C.p x) - Real.exp (s (C.p x)))
                + 4 * Real.exp (-s (C.p x))) * Real.exp (φ x))) := by
              rw [div_div, mul_div_assoc', mul_div_assoc', mul_comm (‖u x‖ ^ 2) 8]
    _ = 8 * ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2 / (((3 - s (C.p x) - Real.exp (s (C.p x)))
          + 4 * Real.exp (-s (C.p x))) * Real.exp (φ x))) ∂C.μ :=
        lintegral_const_mul' _ _ (by simp)
    _ ≤ 8 * ENNReal.ofReal (∫ x, F x * Real.exp (-φ x) ∂C.μ) := by gcongr
    _ = ENNReal.ofReal (8 * ∫ x, F x * Real.exp (-φ x) ∂C.μ) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

end ConvexMeasureNs1822

theorem ConvexMeasureNs1822 : IsCoreArithmeticEqPred822 := by
  exact ConvexMeasureNs1822.convex_measure_eq_lem_30

end Arithmetic2.MilnorWood.CoreArithmeticNs144
