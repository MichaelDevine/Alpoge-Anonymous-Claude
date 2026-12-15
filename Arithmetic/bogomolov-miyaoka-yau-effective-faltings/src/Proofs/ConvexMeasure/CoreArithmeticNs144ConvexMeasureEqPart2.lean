import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace ConvexMeasureNs1852

open Hyperbolic (Space2 matrixNormSumDef derivDef_60 derivDef_8 derivDef_32 convexMeasureDef_898)
open MeasureTheory Metric Set Filter Topology
open scoped ComplexConjugate ContDiff

theorem convex_measure_eq_zero_of_diff_lem {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) (v : ℂ) :
    derivDef_32 f z v = 0 := by
  unfold Hyperbolic.derivDef_32
  rw [hf.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
  ring

theorem norm_eq_zero_lem_42 {m : ℕ} (c : ℂ) (y v : Space2 m) : derivDef_32 (fun _ => c) y v = 0 := by
  simp [Hyperbolic.derivDef_32]

theorem convex_measure_eq_zero_of_norm_lem_4 {h : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ z : ℂ, ε / 2 ≤ ‖z‖ → 1 + z * h z = 0) {z : ℂ} (hz' : ε / 2 < ‖z‖) :
    derivDef_32 h z 1 = 0 := by
  have h_step_hyp_21172 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz'
    linarith
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : h =ᶠ[𝓝 z] fun w => -w⁻¹ := by
    filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt hz'] with w hw
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hw
      linarith
    have := hz w hw.le
    field_simp
    linear_combination this
  have hd : DifferentiableAt ℂ (fun w : ℂ => -w⁻¹) z := (differentiableAt_inv h_step_hyp_21172).neg
  have := convex_measure_eq_zero_of_diff_lem hd 1
  unfold Hyperbolic.derivDef_32 at this ⊢
  rwa [matrix_linear_eq_of_mvpoly_poly_lem_12.fderiv_eq]

theorem convex_measure_eq_zero_of_diff_lem_2 (hF : DiffSumStruct) {m : ℕ} {f : Space2 m → ℂ} {y : Space2 m}
    (hf : DifferentiableAt ℂ f y) (j : Fin m) : derivDef_32 f y (convexMeasureDef_898 j) = 0 := by
  have := (hF.artin_galois_prop_lem_1672 m f y (hf.restrictScalars ℝ)).1 hf
  exact congrFun this j

theorem sum_eq_lem_450 {m : ℕ} (F : Space2 m →L[ℂ] ℂ) (w : Space2 m) :
    F w = ∑ j, w j * F (convexMeasureDef_898 j) := by
  conv_lhs => rw [show w = ∑ j, w j • convexMeasureDef_898 j by
    ext i
    simp [Hyperbolic.convexMeasureDef_898, Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, map_smul]

theorem ideal_exists_of_prime_lem : IsCoreArithmeticEqPred2062 := by
  intro K h_step_hyp_33582 h_step_hyp_5954 hLog
  obtain ⟨c0, hc0⟩ := h_step_hyp_5954
  refine ⟨4 * c0 ^ 2, ?_⟩
  intro n Y _ _ C a g ε hC hε hg
  obtain ⟨h, hh, h_step_hyp_52662⟩ := hc0 ε hε
  have hF : DiffSumStruct := K.first
  have h_step_hyp_25724 : ∀ z, AnalyticAt ℂ (coeffAbsSumDef a) z := fun z => ((h_step_hyp_33582 n a).1 z).1
  have h_le_hyp_15032 : ∀ z, DifferentiableAt ℂ (coeffAbsSumDef a) z := fun z => (h_step_hyp_25724 z).differentiableAt
  have h_eq_hyp_6198 : ∀ z, DifferentiableAt ℝ (coeffAbsSumDef a) z := fun z => (h_le_hyp_15032 z).restrictScalars ℝ
  have hlc : Continuous (coeffAbsSumDef a) := continuous_iff_continuousAt.2 fun z => (h_le_hyp_15032 z).continuousAt
  have h_ne_zero_hyp_908 : ∀ z, ContDiffAt ℝ ∞ (coeffAbsSumDef a) z := fun z => ((h_step_hyp_25724 z).contDiffAt).restrict_scalars ℝ
  have h_diff_hyp_40 : ∀ z, DifferentiableAt ℝ h z := fun z => hh.differentiable (by simp) z
  have h_step_hyp_59074 : ∀ z, ContDiffAt ℝ ∞ (fun z => h (coeffAbsSumDef a z)) z := fun z => hh.contDiffAt.comp z (h_ne_zero_hyp_908 z)
  have h_step_hyp_23864 : ∀ z, DifferentiableAt ℝ (fun z => h (coeffAbsSumDef a z)) z := fun z => (h_diff_hyp_40 _).comp z (h_eq_hyp_6198 z)
  have core_arithmetic_exists_lem_828 : ∀ z : ℂ, ε / 2 < ‖z‖ → derivDef_32 h z 1 = 0 :=
    fun z hz => convex_measure_eq_zero_of_norm_lem_4 hε (fun w hw => (h_step_hyp_52662 w).2.2 hw) hz
  have hchain : ∀ y (j : Fin (n + 1)), derivDef_32 (fun z => h (coeffAbsSumDef a z)) y (convexMeasureDef_898 j) =
      derivDef_32 h (coeffAbsSumDef a y) 1 * conj (fderiv ℂ (coeffAbsSumDef a) y (convexMeasureDef_898 j)) :=
    fun y j => hF.chain (n + 1) h (coeffAbsSumDef a) y (convexMeasureDef_898 j) (h_diff_hyp_40 _) (h_le_hyp_15032 y)
  have h_mem_hyp_3442 := K.germ (n + 1) Y C hC
  have hSo : IsOpen (C.base ∩ {z | ‖coeffAbsSumDef a z‖ < ε}) :=
    hC.isOpen.inter (isOpen_lt (continuous_norm.comp hlc) continuous_const)
  have h_step_hyp_45194 := K.germ (n + 1) Y _ (h_mem_hyp_3442.restrict _ hSo inter_subset_left)
  have hgA : ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, ‖coeffAbsSumDef a (C.p x)‖ < ε →
      AnalyticAt ℂ (fun z => g (C.sec x z)) (C.p x) :=
    fun x hx hlt => (h_step_hyp_45194.artin_galois_prop_lem_1672 g hg).2.1 x (show C.p x ∈ C.base ∩ {z | ‖coeffAbsSumDef a z‖ < ε} from ⟨hx, hlt⟩)
  have h_eq_hyp_4572 : ∀ y, ε ≤ ‖coeffAbsSumDef a y‖ → ∀ᶠ ξ in 𝓝 y, ε / 2 < ‖coeffAbsSumDef a ξ‖ := fun y hy =>
    continuousAt_const.eventually_lt (continuous_norm.comp hlc).continuousAt (by linarith)
  refine ⟨fun x => (1 + coeffAbsSumDef a (C.p x) * h (coeffAbsSumDef a (C.p x))) * g x,
    fun x j => g x * derivDef_32 h (coeffAbsSumDef a (C.p x)) 1 * conj (fderiv ℂ (coeffAbsSumDef a) (C.p x) (convexMeasureDef_898 j)),
    ?_, ?_, ?_⟩
  · intro x hx
    have hsn := h_mem_hyp_3442.prop_fld_126 x hx
    by_cases hlt : ‖coeffAbsSumDef a (C.p x)‖ < ε
    · refine ⟨fun z => g (C.sec x z) * h (coeffAbsSumDef a z), ?_⟩
      filter_upwards [(hgA x hx hlt).eventually_analyticAt, hsn] with ξ h_mem_hyp_3902 hξ
      refine ⟨(h_mem_hyp_3902.contDiffAt.restrict_scalars ℝ).mul (h_step_hyp_59074 ξ), ?_⟩
      funext j
      have hA : DifferentiableAt ℝ (fun z => g (C.sec x z)) ξ :=
        h_mem_hyp_3902.differentiableAt.restrictScalars ℝ
      show derivDef_32 _ ξ (convexMeasureDef_898 j) = g (C.sec x ξ) * derivDef_32 h (coeffAbsSumDef a (C.p (C.sec x ξ))) 1 *
        conj (fderiv ℂ (coeffAbsSumDef a) (C.p (C.sec x ξ)) (convexMeasureDef_898 j))
      rw [(hF.ring (n + 1) (fun z => g (C.sec x z)) (fun z => h (coeffAbsSumDef a z)) ξ (convexMeasureDef_898 j) hA
        (h_step_hyp_23864 ξ)).2.2.2.2.2, hchain, convex_measure_eq_zero_of_diff_lem_2 hF h_mem_hyp_3902.differentiableAt, hξ.2.1]
      ring
    · refine ⟨fun _ => 0, ?_⟩
      filter_upwards [h_eq_hyp_4572 _ (not_lt.1 hlt), hsn] with ξ hξ h_step_hyp_62314
      refine ⟨contDiffAt_const, ?_⟩
      funext j
      show derivDef_32 _ ξ (convexMeasureDef_898 j) = g (C.sec x ξ) * derivDef_32 h (coeffAbsSumDef a (C.p (C.sec x ξ))) 1 *
        conj (fderiv ℂ (coeffAbsSumDef a) (C.p (C.sec x ξ)) (convexMeasureDef_898 j))
      rw [norm_eq_zero_lem_42, h_step_hyp_62314.2.1, core_arithmetic_exists_lem_828 _ hξ]
      simp
  · intro u hu x hx
    have hsn := h_mem_hyp_3442.prop_fld_126 x hx
    have ideal_mem_lem_130 : C.sec x (C.p x) = x := h_mem_hyp_3442.prop_fld_1800 x hx
    have h_le_hyp_14798 : DifferentiableAt ℝ (fun z => u (C.sec x z)) (C.p x) :=
      (hu.1 x hx).differentiableAt (by simp)
    have h_step_hyp_30096 : ∀ j, derivDef_32 (fun z => u (C.sec x z)) (C.p x) (convexMeasureDef_898 j) =
        g x * derivDef_32 h (coeffAbsSumDef a (C.p x)) 1 * conj (fderiv ℂ (coeffAbsSumDef a) (C.p x) (convexMeasureDef_898 j)) :=
      fun j => congrFun (hu.2 x hx) j
    have hlu : ∀ j, derivDef_32 (fun z => coeffAbsSumDef a z * u (C.sec x z)) (C.p x) (convexMeasureDef_898 j) =
        coeffAbsSumDef a (C.p x) * (g x * derivDef_32 h (coeffAbsSumDef a (C.p x)) 1 *
          conj (fderiv ℂ (coeffAbsSumDef a) (C.p x) (convexMeasureDef_898 j))) := by
      intro j
      rw [(hF.ring (n + 1) (coeffAbsSumDef a) (fun z => u (C.sec x z)) (C.p x) (convexMeasureDef_898 j) (h_eq_hyp_6198 _)
        h_le_hyp_14798).2.2.2.2.2, h_step_hyp_30096, convex_measure_eq_zero_of_diff_lem_2 hF (h_le_hyp_15032 _)]
      ring
    show DifferentiableAt ℂ (fun z => (1 + coeffAbsSumDef a (C.p (C.sec x z)) * h (coeffAbsSumDef a (C.p (C.sec x z)))) *
      g (C.sec x z) - coeffAbsSumDef a (C.p (C.sec x z)) * u (C.sec x z)) (C.p x)
    by_cases hlt : ‖coeffAbsSumDef a (C.p x)‖ < ε
    · have hA := hgA x hx hlt
      have h_step_hyp_11562 : DifferentiableAt ℝ (fun z => g (C.sec x z)) (C.p x) :=
        hA.differentiableAt.restrictScalars ℝ
      have h1 : DifferentiableAt ℝ (fun z => 1 + coeffAbsSumDef a z * h (coeffAbsSumDef a z)) (C.p x) :=
        ((h_eq_hyp_6198 _).mul (h_step_hyp_23864 _)).const_add 1
      have hk : DifferentiableAt ℝ (fun z => (1 + coeffAbsSumDef a z * h (coeffAbsSumDef a z)) * g (C.sec x z) -
          coeffAbsSumDef a z * u (C.sec x z)) (C.p x) := (h1.mul h_step_hyp_11562).sub ((h_eq_hyp_6198 _).mul h_le_hyp_14798)
      refine DifferentiableAt.congr_of_eventuallyEq ((hF.artin_galois_prop_lem_1672 (n + 1) _ (C.p x) hk).2 ?_) ?_
      · funext j
        show derivDef_32 _ (C.p x) (convexMeasureDef_898 j) = 0
        rw [(hF.ring (n + 1) (fun z => (1 + coeffAbsSumDef a z * h (coeffAbsSumDef a z)) * g (C.sec x z))
            (fun z => coeffAbsSumDef a z * u (C.sec x z)) (C.p x) (convexMeasureDef_898 j) (h1.mul h_step_hyp_11562)
            ((h_eq_hyp_6198 _).mul h_le_hyp_14798)).2.2.2.1, hlu,
          (hF.ring (n + 1) (fun z => 1 + coeffAbsSumDef a z * h (coeffAbsSumDef a z)) (fun z => g (C.sec x z)) (C.p x)
            (convexMeasureDef_898 j) h1 h_step_hyp_11562).2.2.2.2.2,
          (hF.ring (n + 1) (fun _ => 1) (fun z => coeffAbsSumDef a z * h (coeffAbsSumDef a z)) (C.p x) (convexMeasureDef_898 j)
            (differentiableAt_const _) ((h_eq_hyp_6198 _).mul (h_step_hyp_23864 _))).2.1,
          (hF.ring (n + 1) (coeffAbsSumDef a) (fun z => h (coeffAbsSumDef a z)) (C.p x) (convexMeasureDef_898 j) (h_eq_hyp_6198 _)
            (h_step_hyp_23864 _)).2.2.2.2.2,
          norm_eq_zero_lem_42, convex_measure_eq_zero_of_diff_lem_2 hF hA.differentiableAt, convex_measure_eq_zero_of_diff_lem_2 hF (h_le_hyp_15032 _), hchain, ideal_mem_lem_130]
        ring
      · filter_upwards [hsn] with ξ hξ
        rw [hξ.2.1]
    · have hk : DifferentiableAt ℝ (fun z => 0 - coeffAbsSumDef a z * u (C.sec x z)) (C.p x) :=
        (differentiableAt_const _).sub ((h_eq_hyp_6198 _).mul h_le_hyp_14798)
      refine DifferentiableAt.congr_of_eventuallyEq ((hF.artin_galois_prop_lem_1672 (n + 1) _ (C.p x) hk).2 ?_) ?_
      · funext j
        show derivDef_32 _ (C.p x) (convexMeasureDef_898 j) = 0
        rw [(hF.ring (n + 1) (fun _ => 0) (fun z => coeffAbsSumDef a z * u (C.sec x z)) (C.p x) (convexMeasureDef_898 j)
          (differentiableAt_const _) ((h_eq_hyp_6198 _).mul h_le_hyp_14798)).2.2.2.1, hlu, norm_eq_zero_lem_42,
          core_arithmetic_exists_lem_828 _ (by linarith [not_lt.1 hlt])]
        ring
      · filter_upwards [hsn, h_eq_hyp_4572 _ (not_lt.1 hlt)] with ξ hξ h_step_hyp_35494
        rw [hξ.2.1, (h_step_hyp_52662 _).2.2 h_step_hyp_35494.le]
        ring
  · intro x hx
    have h_step_hyp_62280 := (hLog (n + 1) (C.p x) (ε ^ 2) (by positivity)).2 (coeffAbsSumDef a) (h_step_hyp_25724 _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ‖(1 + coeffAbsSumDef a (C.p x) * h (coeffAbsSumDef a (C.p x))) * g x‖ ≤ ‖g x‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (h_step_hyp_52662 _).1
    · intro h0
      show (1 + coeffAbsSumDef a (C.p x) * h (coeffAbsSumDef a (C.p x))) * g x = g x
      rw [h0]
      ring
    · intro hle
      have h1 := (h_step_hyp_52662 _).2.2 (by linarith : ε / 2 ≤ ‖coeffAbsSumDef a (C.p x)‖)
      refine ⟨show (1 + coeffAbsSumDef a (C.p x) * h (coeffAbsSumDef a (C.p x))) * g x = 0 by rw [h1, zero_mul], ?_⟩
      funext j
      show g x * derivDef_32 h (coeffAbsSumDef a (C.p x)) 1 * conj (fderiv ℂ (coeffAbsSumDef a) (C.p x) (convexMeasureDef_898 j)) = 0
      rw [core_arithmetic_exists_lem_828 _ (by linarith)]
      simp
    · intro w
      show ‖mvpoly_poly_eq_lem_28 (fun j => g x * derivDef_32 h (coeffAbsSumDef a (C.p x)) 1 *
        conj (fderiv ℂ (coeffAbsSumDef a) (C.p x) (convexMeasureDef_898 j))) w‖ ^ 2 ≤ _
      have h_step_hyp_18170 : mvpoly_poly_eq_lem_28 (fun j => g x * derivDef_32 h (coeffAbsSumDef a (C.p x)) 1 *
          conj (fderiv ℂ (coeffAbsSumDef a) (C.p x) (convexMeasureDef_898 j))) w =
          g x * derivDef_32 h (coeffAbsSumDef a (C.p x)) 1 * conj (fderiv ℂ (coeffAbsSumDef a) (C.p x) w) := by
        rw [sum_eq_lem_450 (fderiv ℂ (coeffAbsSumDef a) (C.p x)) w]
        simp only [mvpoly_poly_eq_lem_28, map_sum, map_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h_step_hyp_18170, h_step_hyp_62280.2 w, norm_mul, norm_mul, Complex.norm_conj]
      have hε2 : 0 < ε ^ 2 := by positivity
      by_cases hlt : ‖coeffAbsSumDef a (C.p x)‖ < ε
      · have hd := (h_step_hyp_52662 (coeffAbsSumDef a (C.p x))).2.1
        have h_le_hyp_4022 : 0 ≤ ‖coeffAbsSumDef a (C.p x)‖ := norm_nonneg _
        have hq : 0 < ε ^ 2 + ‖coeffAbsSumDef a (C.p x)‖ ^ 2 := by positivity
        have hL2 : ‖coeffAbsSumDef a (C.p x)‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ h_le_hyp_4022 hlt.le 2
        have norm_le_lem_540 : (ε ^ 2 + ‖coeffAbsSumDef a (C.p x)‖ ^ 2) ^ 2 ≤ 4 * (ε ^ 2) ^ 2 :=
          calc _ ≤ (2 * ε ^ 2) ^ 2 := pow_le_pow_left₀ hq.le (by linarith) 2
            _ = 4 * (ε ^ 2) ^ 2 := by ring
        have h_diff_on_diff_hyp_6 : ‖derivDef_32 h (coeffAbsSumDef a (C.p x)) 1‖ ^ 2 ≤ (c0 / ε ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hd 2
        have hc : (c0 / ε ^ 2) ^ 2 ≤ 4 * c0 ^ 2 / (ε ^ 2 + ‖coeffAbsSumDef a (C.p x)‖ ^ 2) ^ 2 := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left norm_le_lem_540 (sq_nonneg c0)]
        have heq : 4 * c0 ^ 2 / ε ^ 2 * ‖g x‖ ^ 2 * (ε ^ 2 * ‖fderiv ℂ (coeffAbsSumDef a) (C.p x) w‖ ^ 2 /
            (ε ^ 2 + ‖coeffAbsSumDef a (C.p x)‖ ^ 2) ^ 2) = ‖g x‖ ^ 2 *
            (4 * c0 ^ 2 / (ε ^ 2 + ‖coeffAbsSumDef a (C.p x)‖ ^ 2) ^ 2) *
            ‖fderiv ℂ (coeffAbsSumDef a) (C.p x) w‖ ^ 2 := by
          field_simp
        rw [heq, mul_pow, mul_pow]
        gcongr
        exact h_diff_on_diff_hyp_6.trans hc
      · rw [core_arithmetic_exists_lem_828 _ (by linarith [not_lt.1 hlt]), norm_zero, mul_zero, zero_mul,
          zero_pow two_ne_zero]
        positivity

end ConvexMeasureNs1852

theorem ConvexMeasureNs1852 : IsCoreArithmeticEqPred2062 := by
  exact Arithmetic2.MilnorWood.CoreArithmeticNs144.ConvexMeasureNs1852.ideal_exists_of_prime_lem

end Arithmetic2.MilnorWood.CoreArithmeticNs144
