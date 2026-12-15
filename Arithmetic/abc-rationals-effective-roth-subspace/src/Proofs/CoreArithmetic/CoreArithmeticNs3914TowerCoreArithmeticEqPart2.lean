import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50Part3
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

private theorem core_arithmetic_eq_of_inj_lem {p : ℕ} (K : Type*) [Ring K] [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ) + 1 : ℤ) : K) := fun v w h => by
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, add_left_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)

private theorem core_arithmetic_le_lem_204 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x y : X) : dist (primeDef_64 α x y) x ≤ α * dist y x := by
  have one : (1 - α).toNNReal + α.toNNReal = 1 := by
    rw [← Real.toNNReal_add (by linarith [hα.2]) hα.1, sub_add_cancel, Real.toNNReal_one]
  calc dist (primeDef_64 α x y) x
        = dist ((1 - α).toNNReal • x ⊞₂ α.toNNReal • y) ((1 - α).toNNReal • x ⊞₂ α.toNNReal • x) := by
        rw [convex_measure_mem_lem_142, one, one_smul, primeDef_64]
    _ ≤ dist ((1 - α).toNNReal • x) ((1 - α).toNNReal • x) + dist (α.toNNReal • y) (α.toNNReal • x) :=
        convex_measure_eq_lem_7224 _ _ _ _
    _ = α * dist y x := by rw [dist_self, zero_add, CoreArithmeticNs3666.convex_measure_eq_zero_lem, Real.coe_toNNReal _ hα.1]

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n j : ℕ} {t l η : ℝ} (T : TowerConstants W n l η) (hj : j < n)
  {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
include hj hE

private theorem core_arithmetic_eq_zero_lem_542 (hl : 0 ≤ lo η l) (σ : ℤ) :
    norm_integral_eq_of_measurable_lem (poly_eq_lem_2 T j E₁ E₂ σ) = coreArithmeticDef_2300 η l j ∧ (poly_eq_lem_2 T j E₁ E₂ σ).integrable_integral_eq_of_tendsto_lem = 0 := by
  have hL := ConvexMeasureNs64.convex_measure_eq_lem_7176 hE σ
  have h₂ := (convex_measure_iff_lem_102.1 hE).2.1
  have sq := CoreArithmeticNs2200.convex_measure_eq_lem_6354 (T.convex_measure_le_lem_3974 (j + 1) hj) (T.convex_measure_le_lem_3974 j hj.le).eqv hE σ
  rw [(T.prop_fld_1926 (j + 1) hj E₁ (convex_measure_iff_lem_102.1 hE).1).1, (T.prop_fld_1926 j hj.le E₂ h₂).1] at sq
  have hsq : norm_integral_eq_of_measurable_lem (T.G (j + 1) (mvpolyPolyDef_42 E₁ E₂ σ) ⊞₂ T.G j E₂) = √((2 * j + 1) * absDef_16 η) := by
    rw [show (2 * j + 1) * absDef_16 η = ((j + 1 : ℕ) : ℝ) * absDef_16 η + j * absDef_16 η by push_cast; ring, ← sq,
      Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
  have val_fld_5684 : poly_eq_lem_2 T j E₁ E₂ σ = zmodDef_76 η l • (T.G (j + 1) (mvpolyPolyDef_42 E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [poly_eq_lem_2, ConvexMeasureNs64.convexMeasureDef_462, ConvexMeasureNs64.convex_measure_lt_lem_374]
  refine ⟨by rw [val_fld_5684, convex_measure_eq_lem_6884, zmodDef_76, Real.coe_toNNReal _ hl, hsq, coreArithmeticDef_2300], ?_⟩
  rw [val_fld_5684, FilteredRingGrading.integral_le_lem_12, FilteredRingGrading.convex_measure_eq_lem_1062, convex_measure_eq_zero_lem_982 ((T.convex_measure_le_lem_3974 (j + 1) hj).coreArithmeticDef_824 _ hL),
    convex_measure_eq_zero_lem_982 ((T.convex_measure_le_lem_3974 j hj.le).coreArithmeticDef_824 _ h₂), add_zero, mul_zero]

private theorem mvpolyPolyAbsDef (exp_eventually_lem_18 : ConvexMeasureNs326 p n t η l) : IsZmodEqZeroPred2 W t η l (coreArithmeticDef_2300 η l j) (poly_eq_lem_2 T j E₁ E₂) := by
  have hw := ConvexMeasureNs64.coreArithmeticDef_804 exp_eventually_lem_18.par.val_fld_3528 exp_eventually_lem_18.par.val_fld_1200 (by linarith [exp_eventually_lem_18.par.sqrtNormIntegralDef])
  have matrix_linear_eq_of_inj_lem_20 : 0 < lo η l := by linarith [hw.convex_measure_le_lem_1784, exp_eventually_lem_18.par.sqrtNormIntegralDef]
  have t1 : 1 ≤ t := by linarith [exp_eventually_lem_18.matrix_linear_mem_of_mvpoly_poly_lem_134]
  have core_arithmetic_le_lem_1308 : (3 : ℝ) ≤ l := by
    have : t ≤ t ^ 20 := le_self_pow₀ t1 (by norm_num)
    linarith [exp_eventually_lem_18.pow, exp_eventually_lem_18.matrix_linear_mem_of_mvpoly_poly_lem_134]
  have linear_recurrence_eq_lem_320 : 3 ≤ ⌈l⌉₊ := by
    have : (3 : ℝ) ≤ ⌈l⌉₊ := core_arithmetic_le_lem_1308.trans (Nat.le_ceil l)
    exact_mod_cast this
  have abs_ne_zero_lem_140 : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [exp_eventually_lem_18.par.lp, exp_eventually_lem_18.par.sqrtNormIntegralDef])
  have linear_recurrence_eq_lem_476 : (0 : ℝ) < ⌈l⌉₊ := by positivity
  intro σ
  obtain ⟨h_step_hyp_43498, h_step_hyp_27900⟩ := core_arithmetic_eq_zero_lem_542 T hj hE matrix_linear_eq_of_inj_lem_20.le σ
  refine ⟨h_step_hyp_43498, h_step_hyp_27900, fun g hg => ?_⟩
  have hα : 2 * Real.exp (absDef_16 η) / ⌈l⌉₊ ≤ 1 := by
    rw [div_le_one linear_recurrence_eq_lem_476]
    have : (3 : ℝ) ≤ ⌈l⌉₊ := by exact_mod_cast linear_recurrence_eq_lem_320
    linarith [hw.exp_le_of_log_lem_10, hw.small]
  obtain ⟨norm, sum_ne_zero_of_abs_lem⟩ := T.core_arithmetic_prop_of_exp_lem_12 j hj ⌈l⌉₊ (fun v => ((v : ℕ) : ℤ) + 1) σ 1 E₁ E₂ linear_recurrence_eq_lem_320
    (core_arithmetic_eq_of_inj_lem (ZMod p) abs_ne_zero_lem_140) hα le_rfl hE
  have h₁ : ∀ v : Fin ⌈l⌉₊, (⌈l⌉₊ * norm_integral_eq_of_measurable_lem (poly_eq_lem_2 T j E₁ E₂ (((v : ℕ) : ℤ) + 1))) ^ 2 - norm_integral_eq_of_measurable_lem g ^ 2 ≤
      2 * ⌈l⌉₊ * lo η l * (polynomial_rings_prop_lem_12 η l - lo η l) := by
    subst hg
    exact norm
  have h₂ : dist (((⌈l⌉₊ : ℝ≥0) * zmodDef_76 η l)⁻¹ • g)
      (T.PolynomialRingsNs2238 j (1 - 1 / ⌈l⌉₊) (mvpolyPolyDef_42 E₁ E₂ σ) ⊞₂ T.PolynomialRingsNs2238 j (1 / ⌈l⌉₊) E₂) ≤ η * √(2 * absDef_16 η) / ⌈l⌉₊ := by
    subst hg
    exact sum_ne_zero_of_abs_lem
  refine ⟨?_, ?_⟩
  · have := h₁ ⟨0, by omega⟩
    rw [(core_arithmetic_eq_zero_lem_542 T hj hE matrix_linear_eq_of_inj_lem_20.le _).1] at this
    rw [coreArithmeticDef_1446]
    linarith
  have hL := ConvexMeasureNs64.convex_measure_eq_lem_7176 hE σ
  have h_step_hyp_29610 := (convex_measure_iff_lem_102.1 hE).2.1
  have matrix_mem_of_det_lem : (1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one linear_recurrence_eq_lem_476).2 (by exact_mod_cast (show 1 ≤ ⌈l⌉₊ by omega))⟩
  have h_mem_hyp_2794 : (1 - 1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [matrix_mem_of_det_lem.2], by linarith [matrix_mem_of_det_lem.1]⟩
  have d₁ : dist (T.PolynomialRingsNs2238 j (1 - 1 / ⌈l⌉₊) (mvpolyPolyDef_42 E₁ E₂ σ)) (T.PolynomialRingsNs2238 j 1 (mvpolyPolyDef_42 E₁ E₂ σ)) = 1 / ⌈l⌉₊ * √(absDef_16 η) := by
    rw [ConvexMeasureNs64.convex_measure_lt_lem_374, ConvexMeasureNs64.convex_measure_eq_lem_4128 T hj h_mem_hyp_2794 hL, sub_sub_cancel]
  have step : dist (T.G (j + 1) E₂) (T.G j E₂) = √(absDef_16 η) := by
    have := ConvexMeasureNs64.convex_measure_eq_lem_4128 T hj (α := 0) ⟨le_rfl, zero_le_one⟩ h_step_hyp_29610
    rwa [show T.PolynomialRingsNs2238 j 0 E₂ = T.G j E₂ by simp [TowerConstants.PolynomialRingsNs2238, primeDef_64], sub_zero, one_mul, dist_comm] at this
  have d₂ : dist (T.PolynomialRingsNs2238 j (1 / ⌈l⌉₊) E₂) (T.G j E₂) ≤ 1 / ⌈l⌉₊ * √(absDef_16 η) :=
    (core_arithmetic_le_lem_204 matrix_mem_of_det_lem _ _).trans_eq (by rw [step])
  set c : ℝ≥0 := (⌈l⌉₊ : ℝ≥0) * zmodDef_76 η l with hc
  have mvpoly_poly_sum_mem_lem_30 : (c : ℝ) = ⌈l⌉₊ * lo η l := by rw [hc, NNReal.coe_mul, zmodDef_76, Real.coe_toNNReal _ matrix_linear_eq_of_inj_lem_20.le]; rfl
  have c0 : c ≠ 0 := by
    intro h
    have := congrArg NNReal.toReal h
    rw [mvpoly_poly_sum_mem_lem_30, NNReal.coe_zero] at this
    exact (mul_pos linear_recurrence_eq_lem_476 matrix_linear_eq_of_inj_lem_20).ne' this
  have hq : (⌈l⌉₊ : ℝ≥0) • poly_eq_lem_2 T j E₁ E₂ σ = c • (T.PolynomialRingsNs2238 j 1 (mvpolyPolyDef_42 E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [poly_eq_lem_2, ConvexMeasureNs64.convexMeasureDef_462, smul_smul]
  have log_eventually_lem_8 : dist (c⁻¹ • g) (T.PolynomialRingsNs2238 j 1 (mvpolyPolyDef_42 E₁ E₂ σ) ⊞₂ T.G j E₂) ≤
      η * √(2 * absDef_16 η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(absDef_16 η) + 1 / ⌈l⌉₊ * √(absDef_16 η)) :=
    (dist_triangle _ _ _).trans (add_le_add h₂ ((convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add d₁.le d₂)))
  have matrix_linear_eq_lem_2540 : √(absDef_16 η) ≤ t⁻¹ := by
    rw [← Real.sqrt_sq (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ t)), ← exp_eventually_lem_18.width]
    exact Real.sqrt_le_sqrt hw.core_arithmetic_le_lem_3084
  have h_le_hyp_1798 : 0 ≤ √(absDef_16 η) := Real.sqrt_nonneg _
  have r2 : √(2 * absDef_16 η) = √2 * √(absDef_16 η) := Real.sqrt_mul (by norm_num) _
  have s2 : √2 ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have ηs : η * √2 ≤ 1 := by nlinarith [hw.small, hw.pos, Real.sqrt_nonneg 2]
  calc dist g ((⌈l⌉₊ : ℝ≥0) • poly_eq_lem_2 T j E₁ E₂ σ)
        = dist (c • (c⁻¹ • g)) (c • (T.PolynomialRingsNs2238 j 1 (mvpolyPolyDef_42 E₁ E₂ σ) ⊞₂ T.G j E₂)) := by
        rw [hq, smul_smul, mul_inv_cancel₀ c0, one_smul]
    _ = c * dist (c⁻¹ • g) (T.PolynomialRingsNs2238 j 1 (mvpolyPolyDef_42 E₁ E₂ σ) ⊞₂ T.G j E₂) := CoreArithmeticNs3666.convex_measure_eq_zero_lem _ _ _
    _ ≤ ⌈l⌉₊ * lo η l * (η * √(2 * absDef_16 η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(absDef_16 η) + 1 / ⌈l⌉₊ * √(absDef_16 η))) := by
        rw [← mvpoly_poly_sum_mem_lem_30]
        exact mul_le_mul_of_nonneg_left log_eventually_lem_8 c.coe_nonneg
    _ = lo η l * ((η * √2 + 2) * √(absDef_16 η)) := by
        rw [r2]
        field_simp
        ring
    _ ≤ l * (3 * t⁻¹) := by
        refine mul_le_mul hw.lo_le ?_ (mul_nonneg (by nlinarith [Real.sqrt_nonneg 2, hw.pos]) h_le_hyp_1798)
          (by linarith [exp_eventually_lem_18.par.sqrtNormIntegralDef])
        nlinarith
    _ = 3 * l / t := by ring
end Tower

theorem polynomial_rings_exists_of_prime_lem : IsPrimeZmodLtPred8 := by
  intro p _ _ CoreArithmeticNs632 n j t η l S E₁ E₂ exp_eventually_lem_18 hj hE
  have lin_indep_exists_lem := mvpolyPolyAbsDef S.T hj hE exp_eventually_lem_18
  refine ⟨lin_indep_exists_lem, fun σ => ?_⟩
  obtain ⟨h_step_hyp_43498, h_step_hyp_27900, polynomial_rings_mem_of_has_deriv_deriv_lem⟩ := lin_indep_exists_lem σ
  refine ⟨by rw [(S.convex_measure_eq_zero_lem_978 _).2, h_step_hyp_43498], by rw [(S.convex_measure_eq_zero_lem_978 _).1, h_step_hyp_27900], fun g hg => ?_⟩
  have abs_ne_zero_lem_140 : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [exp_eventually_lem_18.par.lp, exp_eventually_lem_18.par.sqrtNormIntegralDef])
  obtain ⟨matrix_linear_mem_of_mvpoly_poly_lem_134, sum_ne_zero_of_abs_lem⟩ := polynomial_rings_mem_of_has_deriv_deriv_lem _ rfl
  rw [hg, ← S.convex_measure_eq_of_inj_zmod_lem_4 (core_arithmetic_eq_of_inj_lem _ abs_ne_zero_lem_140), (S.convex_measure_eq_zero_lem_978 _).2, ← S.convex_measure_eq_zero_lem_566, S.prime_iff_lem_38]
  exact ⟨matrix_linear_mem_of_mvpoly_poly_lem_134, sum_ne_zero_of_abs_lem⟩

end Arithmetic2.E.CoreArithmeticNs3914
