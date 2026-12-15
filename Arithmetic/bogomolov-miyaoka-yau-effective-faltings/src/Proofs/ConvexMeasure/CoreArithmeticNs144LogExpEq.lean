import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate
open Hyperbolic (Space2 matrixNormSumDef derivDef_60)

theorem log_exp_eq_lem_8 (φ α L A : ℝ) (hL : 0 < L) (hA : 0 < A) :
    Real.exp (-(φ + 2 * α)) * L = A * Real.exp (-(φ + α - (Real.log L - α - Real.log A))) := by
  have h : -(φ + α - (Real.log L - α - Real.log A)) =
      -(φ + 2 * α) + Real.log L - Real.log A := by
    ring
  rw [h, Real.exp_sub, Real.exp_add, Real.exp_log hL, Real.exp_log hA]
  field_simp

theorem convex_measure_le_lem_450 {m : ℕ} (z : Space2 m) : 0 ≤ matrixNormSumDef z :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem convex_measure_eq_lem_1122 : IsCoreArithmeticEqPred2876 := by
  intro matrix_linear_eq_lem_7804 primePrimeDef_28 val_fld_5296 convex_measure_exists_lem_262 matrixDef_922
  obtain ⟨c0, h_step_hyp_36890⟩ := convex_measure_exists_lem_262
  refine ⟨Real.toNNReal (2 + 32 * max c0 0), ?_⟩
  intro n Y _ _ C a φ g ε M hC hpc hφ hε0 prop_fld_734 hg h_sum_hyp_258
  haveI := hC.borel
  haveI := hC.second
  haveI := hC.t2
  have hG : C.ConvexMeasureStruct48 := matrix_linear_eq_lem_7804.germ (n + 1) Y C hC
  have hM : C.ContCompactStruct := matrix_linear_eq_lem_7804.mass (n + 1) Y C hC
  have hF : C.WittSubspaceWeightsNs4 := matrix_linear_eq_lem_7804.form (n + 1) Y C hC
  have polynomial_rings_eq_lem_5442 := primePrimeDef_28 n a
  have h_step_hyp_45518 : ∀ z, AnalyticAt ℂ (coeffAbsSumDef a) z := fun z => (polynomial_rings_eq_lem_5442.1 z).1
  have hlc : Continuous (coeffAbsSumDef a) := continuous_iff_continuousAt.2 fun z => (h_step_hyp_45518 z).continuousAt
  have h_poly_hyp_90 : 0 ≤ max c0 0 := le_max_right _ _
  have hε2 : 0 < ε ^ 2 := by positivity
  have h_ne_zero_hyp_1368 : 0 ≤ matrixNormSumDef a := convex_measure_le_lem_450 a
  set S : Set (Space2 (n + 1)) := C.base ∩ {z | ‖coeffAbsSumDef a z‖ < ε} with hS
  have hSo : IsOpen S := hC.isOpen.inter (isOpen_lt (continuous_norm.comp hlc) continuous_const)
  have h_nat_deg_hyp_62 : S ⊆ C.base := inter_subset_left
  have h_step_hyp_57186 : MeasurableSet (C.p ⁻¹' S) := (hSo.preimage hC.cont).measurableSet
  have hCS : (C.core_arithmetic_prop_of_inj_lem S).CoreArithmeticNs3170 := hG.restrict S hSo h_nat_deg_hyp_62
  have h_step_hyp_45194 : (C.core_arithmetic_prop_of_inj_lem S).ConvexMeasureStruct48 := matrix_linear_eq_lem_7804.germ (n + 1) Y _ hCS
  have val_fld_1746 : (C.core_arithmetic_prop_of_inj_lem S).ContCompactStruct := matrix_linear_eq_lem_7804.mass (n + 1) Y _ hCS
  obtain ⟨G, v, h_step_hyp_19346, h_exists_hyp_20, h_step_hyp_25874⟩ := h_step_hyp_36890 n Y C a g ε hC hε0 hg
  set κ : Space2 (n + 1) → ℝ := fun z => Real.log (1 + matrixNormSumDef z) with hκ
  set f : Space2 (n + 1) → ℝ := fun z => Real.log (ε ^ 2 + ‖coeffAbsSumDef a z‖ ^ 2) with hf
  set K0 : ℝ := Real.log (2 * (1 + matrixNormSumDef a)) with hK0
  set s : Space2 (n + 1) → ℝ := fun z => (f z - κ z) - K0 with hs
  have h_step_hyp_60974 : ∀ z, ContDiffAt ℝ ∞ κ z ∧ ∀ w, 0 ≤ derivDef_60 κ z w := fun z =>
    (val_fld_5296 (n + 1) z 1 one_pos).1 (Fin (n + 1)) (fun z => z) fun i =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt z
  have hfd : ∀ z, ContDiffAt ℝ ∞ f z ∧
      ∀ w, derivDef_60 f z w =
        ε ^ 2 * ‖fderiv ℂ (coeffAbsSumDef a) z w‖ ^ 2 / (ε ^ 2 + ‖coeffAbsSumDef a z‖ ^ 2) ^ 2 :=
    fun z => (val_fld_5296 (n + 1) z (ε ^ 2) hε2).2 (coeffAbsSumDef a) (h_step_hyp_45518 z)
  have hfl : ∀ z w, 0 ≤ derivDef_60 f z w := fun z w => by rw [(hfd z).2 w]; positivity
  have artin_galois_eq_lem_3870 : ∀ z, ContDiffAt ℝ ∞ s z := fun z =>
    ((hfd z).1.sub (h_step_hyp_60974 z).1).sub contDiffAt_const
  have h_le_hyp_790 : ∀ z w, derivDef_60 s z w = derivDef_60 f z w - derivDef_60 κ z w := by
    intro z w
    have h2 : ∀ {q : Space2 (n + 1) → ℝ}, ContDiffAt ℝ ∞ q z → ContDiffAt ℝ 2 q z :=
      fun h => h.of_le (by exact WithTop.coe_le_coe.mpr le_top)
    have e1 := matrix_linear_eq_lem_7804.second.prop_fld_200 (n + 1) (fun z => f z - κ z) (fun _ => K0) K0 z w
      (h2 ((hfd z).1.sub (h_step_hyp_60974 z).1)) contDiffAt_const
    have e2 := matrix_linear_eq_lem_7804.second.prop_fld_200 (n + 1) f κ 0 z w (h2 (hfd z).1) (h2 (h_step_hyp_60974 z).1)
    calc derivDef_60 s z w = derivDef_60 (fun z => f z - κ z) z w - derivDef_60 (fun _ => K0) z w := e1.2.1
      _ = derivDef_60 f z w - derivDef_60 κ z w := by rw [e1.2.2.2.1, sub_zero]; exact e2.2.1
  have hs0 : ∀ z, s z ≤ 0 := by
    intro z
    have hz := convex_measure_le_lem_450 z
    have hl := (polynomial_rings_eq_lem_5442.1 z).2.1
    have h_le_hyp_7492 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le prop_fld_734
    have key : ε ^ 2 + ‖coeffAbsSumDef a z‖ ^ 2 ≤ (1 + matrixNormSumDef z) * (2 * (1 + matrixNormSumDef a)) := by
      nlinarith [mul_nonneg h_ne_zero_hyp_1368 hz]
    have : f z ≤ κ z + K0 := by
      simp only [hf, hκ, hK0]
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) key
    simp only [hs]; linarith
  set φ' : Y → ℝ := fun x => φ x + κ (C.p x) with hφ'
  have h_step_hyp_9796 : ContDiffOn ℝ ∞ κ C.base := fun z _ => (h_step_hyp_60974 z).1.contDiffWithinAt
  have h_step_hyp_24042 := hF.core_arithmetic_eq_of_matrix_lem_476 φ κ hφ.1 h_step_hyp_9796
  have h_step_hyp_57654 : C.AnalyticLogStruct φ' :=
    ⟨h_step_hyp_24042.1, fun x hx w => by
      rw [h_step_hyp_24042.2 x hx w]; exact add_nonneg (hφ.2 x hx w) ((h_step_hyp_60974 _).2 w)⟩
  set F : Y → ℝ := (C.p ⁻¹' S).indicator (fun x => max c0 0 / ε ^ 2 * ‖g x‖ ^ 2)
    with h_step_hyp_33128
  set h : Y → ℝ := fun x => max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 * Real.exp (-φ' x) with hh
  have h_eq_hyp_8116 : (fun x => F x * Real.exp (-φ' x)) = (C.p ⁻¹' S).indicator h := by
    funext x
    exact (Set.indicator_mul_left (C.p ⁻¹' S) (fun x => max c0 0 / ε ^ 2 * ‖g x‖ ^ 2)
      (fun x => Real.exp (-φ' x))).symm
  have matrix_linear_mem_lem_2216 : ContinuousOn g (C.p ⁻¹' S) := (h_step_hyp_45194.smooth ℂ g (h_step_hyp_45194.artin_galois_prop_lem_1672 g hg).1).1
  have hφc : ContinuousOn φ' C.matrix_linear_prop_of_mvpoly_poly_lem_2 := (hG.smooth ℝ φ' h_step_hyp_57654.1).1
  have h_subset_hyp_52 : C.p ⁻¹' S ⊆ C.matrix_linear_prop_of_mvpoly_poly_lem_2 := preimage_mono h_nat_deg_hyp_62
  have h_step_hyp_17194 : ContinuousOn h (C.p ⁻¹' S) :=
    (continuousOn_const.mul (matrix_linear_mem_lem_2216.norm.pow 2)).mul (hφc.mono h_subset_hyp_52).neg.rexp
  have h_step_hyp_53824 : AEStronglyMeasurable h (C.μ.restrict (C.p ⁻¹' S)) := (val_fld_1746.cont ℝ h h_step_hyp_17194).1
  have infPlaceFinPlaceDiscrDef : ∀ x, 0 ≤ h x := fun x =>
    mul_nonneg (mul_nonneg (div_nonneg h_poly_hyp_90 hε2.le) (sq_nonneg _)) (Real.exp_pos _).le
  have matrixLinearDef_1242 : ∫⁻ x in C.p ⁻¹' S, ENNReal.ofReal (h x) ∂C.μ ≤
      ENNReal.ofReal (max c0 0) * M := by
    have e : ∀ x, ENNReal.ofReal (h x) =
        ENNReal.ofReal (max c0 0 / ε ^ 2) * wt g (φ + C.α) x := by
      intro x
      rw [wt, ← ENNReal.ofReal_mul (div_nonneg h_poly_hyp_90 hε2.le)]
      congr 1
      simp only [hh, mul_assoc]
      rfl
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (max c0 0 / ε ^ 2) * ∫⁻ x in C.p ⁻¹' S, wt g (φ + C.α) x ∂C.μ
        ≤ ENNReal.ofReal (max c0 0 / ε ^ 2) * (ENNReal.ofReal (ε ^ 2) * M) := by gcongr
      _ = ENNReal.ofReal (max c0 0) * M := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg h_poly_hyp_90 hε2.le),
          div_mul_cancel₀ _ hε2.ne']
  have hhi : IntegrableOn h (C.p ⁻¹' S) C.μ := by
    refine ⟨h_step_hyp_53824, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall infPlaceFinPlaceDiscrDef)]
    exact lt_of_le_of_lt matrixLinearDef_1242 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
  have hint : Integrable (fun x => F x * Real.exp (-φ' x)) C.μ := by
    rw [h_eq_hyp_8116, integrable_indicator_iff h_step_hyp_57186]; exact hhi
  have matrix_linear_exists_lem_288 : ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, 0 ≤ F x ∧ ∀ w, 0 ≤ C.core_arithmetic_eq_of_matrix_lem_476 φ' x w + derivDef_60 s (C.p x) w ∧
      ‖mvpoly_poly_eq_lem_28 (v x) w‖ ^ 2 ≤ F x * (C.core_arithmetic_eq_of_matrix_lem_476 φ' x w + derivDef_60 s (C.p x) w) := by
    intro x hx
    have hsum : ∀ w, C.core_arithmetic_eq_of_matrix_lem_476 φ' x w + derivDef_60 s (C.p x) w = C.core_arithmetic_eq_of_matrix_lem_476 φ x w + derivDef_60 f (C.p x) w := by
      intro w; rw [h_step_hyp_24042.2 x hx w, h_le_hyp_790]; ring
    have hF0 : 0 ≤ F x :=
      Set.indicator_nonneg (fun y _ => mul_nonneg (div_nonneg h_poly_hyp_90 hε2.le) (sq_nonneg _)) x
    refine ⟨hF0, fun w => ?_⟩
    rw [hsum w]
    have hpos : 0 ≤ C.core_arithmetic_eq_of_matrix_lem_476 φ x w + derivDef_60 f (C.p x) w := add_nonneg (hφ.2 x hx w) (hfl _ w)
    refine ⟨hpos, ?_⟩
    obtain ⟨-, -, h_norm_le_hyp_172, hb⟩ := h_step_hyp_25874 x hx
    by_cases hxS : x ∈ C.p ⁻¹' S
    · have h_ne_zero_hyp_1302 : F x = max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 := Set.indicator_of_mem hxS _
      rw [h_ne_zero_hyp_1302]
      calc ‖mvpoly_poly_eq_lem_28 (v x) w‖ ^ 2 ≤ c0 / ε ^ 2 * ‖g x‖ ^ 2 * derivDef_60 f (C.p x) w := hb w
        _ ≤ max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 * derivDef_60 f (C.p x) w :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_max_left _ _) hε2.le) (sq_nonneg _)) (hfl _ w)
        _ ≤ max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 * (C.core_arithmetic_eq_of_matrix_lem_476 φ x w + derivDef_60 f (C.p x) w) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (div_nonneg h_poly_hyp_90 hε2.le) (sq_nonneg _))
          linarith [hφ.2 x hx w]
    · have h_step_hyp_61312 : ε ≤ ‖coeffAbsSumDef a (C.p x)‖ := by
        by_contra hlt
        exact hxS ⟨hx, lt_of_not_ge hlt⟩
      have hp0 : mvpoly_poly_eq_lem_28 (0 : Space2 (n + 1)) w = 0 := by simp [mvpoly_poly_eq_lem_28]
      rw [(h_norm_le_hyp_172 h_step_hyp_61312).2, hp0, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg hF0 hpos
  obtain ⟨u, hu, combinatoricsGraphDef_132⟩ := matrixDef_922 (n + 1) Y C φ' F s v hC hpc h_step_hyp_57654
    (fun z _ => (artin_galois_eq_lem_3870 z).contDiffWithinAt) (fun z _ => hs0 z) h_step_hyp_19346 hint matrix_linear_exists_lem_288
  have h_finite_hyp_74 : ENNReal.ofReal (8 * ∫ x, F x * Real.exp (-φ' x) ∂C.μ) ≤
      8 * (ENNReal.ofReal (max c0 0) * M) := by
    rw [ENNReal.ofReal_mul (by norm_num), h_eq_hyp_8116, integral_indicator h_step_hyp_57186,
      ofReal_integral_eq_lintegral_ofReal hhi (Eventually.of_forall infPlaceFinPlaceDiscrDef), ENNReal.ofReal_ofNat]
    gcongr
  refine ⟨fun x => G x - coeffAbsSumDef a (C.p x) * u x, h_exists_hyp_20 u hu, fun x hx h0 => ?_, ?_⟩
  · obtain ⟨-, hon, -, -⟩ := h_step_hyp_25874 x hx
    simp only [h0, zero_mul, sub_zero]
    exact hon h0
  have mvpoly_poly_supp_mem_lem_114 : Continuous s := continuous_iff_continuousAt.2 fun z => (artin_galois_eq_lem_3870 z).continuousAt
  have huc : ContinuousOn u C.matrix_linear_prop_of_mvpoly_poly_lem_2 := (hG.smooth ℂ u hu.1).1
  set h2 : Y → ℝ := fun x => ‖u x‖ ^ 2 * Real.exp (-(φ' x - s (C.p x))) with h_log_height_hyp
  have h_cont_hyp_266 : ContinuousOn h2 C.matrix_linear_prop_of_mvpoly_poly_lem_2 :=
    (huc.norm.pow 2).mul (hφc.sub (mvpoly_poly_supp_mem_lem_114.comp hC.cont).continuousOn).neg.rexp
  have h_measurable_hyp_96 : AEMeasurable (fun x => ENNReal.ofReal (h2 x)) C.μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hM.cont ℝ h2 h_cont_hyp_266).1.aemeasurable
  have val_fld_5760 : 0 ≤ 4 * (1 + matrixNormSumDef a) := by linarith
  have h_step_hyp_48480 : ∀ᵐ x ∂C.μ, wt (fun x => G x - coeffAbsSumDef a (C.p x) * u x) (φ + 2 • C.α) x ≤
      2 * (C.p ⁻¹' S).indicator (wt g (φ + C.α)) x +
        ENNReal.ofReal (4 * (1 + matrixNormSumDef a)) * ENNReal.ofReal (h2 x) := by
    filter_upwards [hM.prop_fld_1678] with x hx
    obtain ⟨h_le_hyp_724, -, h_norm_le_hyp_172, -⟩ := h_step_hyp_25874 x hx
    have hαx : 0 ≤ C.α x :=
      Real.log_nonneg (by linarith [convex_measure_le_lem_450 (C.p x)])
    have h_step_hyp_46412 : (φ + 2 • C.α) x = φ x + 2 * C.α x := by
      simp only [Pi.add_apply, Pi.smul_apply, two_nsmul]; ring
    set e := Real.exp (-(φ + 2 • C.α) x) with he
    have he0 : 0 < e := Real.exp_pos _
    have hL : 0 < ε ^ 2 + ‖coeffAbsSumDef a (C.p x)‖ ^ 2 := by positivity
    have coreArithmeticDef_2274 : e * (ε ^ 2 + ‖coeffAbsSumDef a (C.p x)‖ ^ 2) =
        2 * (1 + matrixNormSumDef a) * Real.exp (-(φ' x - s (C.p x))) := by
      rw [he, h_step_hyp_46412]
      exact log_exp_eq_lem_8 _ _ _ _ hL (by linarith)
    have hr : ‖G x - coeffAbsSumDef a (C.p x) * u x‖ ^ 2 * e ≤
        2 * (‖G x‖ ^ 2 * e) + 4 * (1 + matrixNormSumDef a) * h2 x := by
      have e1 : ‖G x - coeffAbsSumDef a (C.p x) * u x‖ ≤ ‖G x‖ + ‖coeffAbsSumDef a (C.p x)‖ * ‖u x‖ :=
        (norm_sub_le _ _).trans (by rw [norm_mul])
      have e2 : ‖G x - coeffAbsSumDef a (C.p x) * u x‖ ^ 2 ≤
          2 * ‖G x‖ ^ 2 + 2 * (‖coeffAbsSumDef a (C.p x)‖ ^ 2 * ‖u x‖ ^ 2) := by
        nlinarith [norm_nonneg (G x - coeffAbsSumDef a (C.p x) * u x), norm_nonneg (G x),
          mul_nonneg (norm_nonneg (coeffAbsSumDef a (C.p x))) (norm_nonneg (u x)),
          sq_nonneg (‖G x‖ - ‖coeffAbsSumDef a (C.p x)‖ * ‖u x‖)]
      calc ‖G x - coeffAbsSumDef a (C.p x) * u x‖ ^ 2 * e
          ≤ (2 * ‖G x‖ ^ 2 + 2 * (‖coeffAbsSumDef a (C.p x)‖ ^ 2 * ‖u x‖ ^ 2)) * e :=
            mul_le_mul_of_nonneg_right e2 he0.le
        _ = 2 * (‖G x‖ ^ 2 * e) + 2 * ‖u x‖ ^ 2 * (e * ‖coeffAbsSumDef a (C.p x)‖ ^ 2) := by ring
        _ ≤ 2 * (‖G x‖ ^ 2 * e) +
              2 * ‖u x‖ ^ 2 * (e * (ε ^ 2 + ‖coeffAbsSumDef a (C.p x)‖ ^ 2)) := by
            gcongr; linarith
        _ = 2 * (‖G x‖ ^ 2 * e) + 4 * (1 + matrixNormSumDef a) * h2 x := by rw [coreArithmeticDef_2274, h_log_height_hyp]; ring
    have h_step_hyp_26470 : ENNReal.ofReal (‖G x‖ ^ 2 * e) ≤ (C.p ⁻¹' S).indicator (wt g (φ + C.α)) x := by
      by_cases hxS : x ∈ C.p ⁻¹' S
      · rw [Set.indicator_of_mem hxS, wt]
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h_le_hyp_724 2) _ he0.le (sq_nonneg _)
        rw [he, h_step_hyp_46412, Real.exp_le_exp, Pi.add_apply]
        linarith
      · have h_step_hyp_61312 : ε ≤ ‖coeffAbsSumDef a (C.p x)‖ := by
          by_contra hlt
          exact hxS ⟨hx, lt_of_not_ge hlt⟩
        rw [Set.indicator_of_notMem hxS, (h_norm_le_hyp_172 h_step_hyp_61312).1, norm_zero, zero_pow two_ne_zero,
          zero_mul, ENNReal.ofReal_zero]
    calc wt (fun x => G x - coeffAbsSumDef a (C.p x) * u x) (φ + 2 • C.α) x
        = ENNReal.ofReal (‖G x - coeffAbsSumDef a (C.p x) * u x‖ ^ 2 * e) := rfl
      _ ≤ ENNReal.ofReal (2 * (‖G x‖ ^ 2 * e) + 4 * (1 + matrixNormSumDef a) * h2 x) :=
          ENNReal.ofReal_le_ofReal hr
      _ = 2 * ENNReal.ofReal (‖G x‖ ^ 2 * e) +
            ENNReal.ofReal (4 * (1 + matrixNormSumDef a)) * ENNReal.ofReal (h2 x) := by
          rw [ENNReal.ofReal_add (by positivity) (mul_nonneg val_fld_5760 (by positivity)),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul val_fld_5760, ENNReal.ofReal_ofNat]
      _ ≤ _ := by gcongr
  have hE : ENNReal.ofReal (ε ^ 2) ≤ 1 := ENNReal.ofReal_le_one.2 (pow_le_one₀ hε0.le prop_fld_734)
  calc ∫⁻ x, wt (fun x => G x - coeffAbsSumDef a (C.p x) * u x) (φ + 2 • C.α) x ∂C.μ
      ≤ ∫⁻ x, 2 * (C.p ⁻¹' S).indicator (wt g (φ + C.α)) x +
          ENNReal.ofReal (4 * (1 + matrixNormSumDef a)) * ENNReal.ofReal (h2 x) ∂C.μ := lintegral_mono_ae h_step_hyp_48480
    _ = 2 * ∫⁻ x in C.p ⁻¹' S, wt g (φ + C.α) x ∂C.μ +
          ENNReal.ofReal (4 * (1 + matrixNormSumDef a)) *
            ∫⁻ x, wt u (fun x => φ' x - s (C.p x)) x ∂C.μ := by
        rw [lintegral_add_right' _ (h_measurable_hyp_96.const_mul _), lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator h_step_hyp_57186]
        rfl
    _ ≤ 2 * (1 * M) +
          ENNReal.ofReal (4 * (1 + matrixNormSumDef a)) * (8 * (ENNReal.ofReal (max c0 0) * M)) := by
        gcongr
        · exact h_sum_hyp_258.trans (by gcongr)
        · exact combinatoricsGraphDef_132.trans h_finite_hyp_74
    _ = ENNReal.ofReal (2 + 4 * (1 + matrixNormSumDef a) * (8 * max c0 0)) * M := by
        rw [one_mul, ← ENNReal.ofReal_ofNat 8, ← mul_assoc (ENNReal.ofReal 8),
          ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc, ← ENNReal.ofReal_mul val_fld_5760,
          ← ENNReal.ofReal_ofNat 2, ← add_mul,
          ← ENNReal.ofReal_add (by norm_num) (mul_nonneg val_fld_5760 (by positivity))]
    _ ≤ ENNReal.ofReal (2 + 32 * max c0 0) * ENNReal.ofReal (1 + matrixNormSumDef a) * M := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        gcongr
        nlinarith
    _ = _ := rfl

end Arithmetic2.MilnorWood.CoreArithmeticNs144
