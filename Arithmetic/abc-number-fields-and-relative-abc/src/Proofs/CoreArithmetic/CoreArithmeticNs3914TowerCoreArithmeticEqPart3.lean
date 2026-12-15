import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50Part4
import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinearEq
import Proofs.ConvexMeasure.ConvexMeasureNs1282SurjZmodLe

section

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
        = dist ((1 - α).toNNReal • x ⊞₂ α.toNNReal • y)
            ((1 - α).toNNReal • x ⊞₂ α.toNNReal • x) := by
        rw [convex_measure_mem_lem_142, one, one_smul, primeDef_64]
    _ ≤ dist ((1 - α).toNNReal • x) ((1 - α).toNNReal • x) + dist (α.toNNReal • y)
        (α.toNNReal • x) :=
        convex_measure_eq_lem_7224 _ _ _ _
    _ = α * dist y x := by rw [dist_self, zero_add, CoreArithmeticNs3666.convex_measure_eq_zero_lem, Real.coe_toNNReal _ hα.1]

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n j : ℕ} {t l η : ℝ}
  (T : TowerConstants W n l η) (hj : j < n)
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

private theorem mvpolyPolyAbsDef (exp_eventually_lem_18 : ConvexMeasureNs326 p n t η l) :
    IsZmodEqZeroPred2 W t η l (coreArithmeticDef_2300 η l j) (poly_eq_lem_2 T j E₁ E₂) := by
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
  have h_mem_hyp_2794 : (1 - 1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [matrix_mem_of_det_lem.2], by linarith [matrix_mem_of_det_lem.1]⟩
  have d₁ : dist (T.PolynomialRingsNs2238 j (1 - 1 / ⌈l⌉₊) (mvpolyPolyDef_42 E₁ E₂ σ)) (T.PolynomialRingsNs2238 j 1 (mvpolyPolyDef_42 E₁ E₂ σ)) =
      1 / ⌈l⌉₊ * √(absDef_16 η) := by
    rw [ConvexMeasureNs64.convex_measure_lt_lem_374, ConvexMeasureNs64.convex_measure_eq_lem_4128 T hj h_mem_hyp_2794 hL, sub_sub_cancel]
  have step : dist (T.G (j + 1) E₂) (T.G j E₂) = √(absDef_16 η) := by
    have := ConvexMeasureNs64.convex_measure_eq_lem_4128 T hj (α := 0) ⟨le_rfl, zero_le_one⟩ h_step_hyp_29610
    rwa [show T.PolynomialRingsNs2238 j 0 E₂ = T.G j E₂ by simp [TowerConstants.PolynomialRingsNs2238, primeDef_64], sub_zero, one_mul, dist_comm] at this
  have d₂ : dist (T.PolynomialRingsNs2238 j (1 / ⌈l⌉₊) E₂) (T.G j E₂) ≤ 1 / ⌈l⌉₊ * √(absDef_16 η) :=
    (core_arithmetic_le_lem_204 matrix_mem_of_det_lem _ _).trans_eq (by rw [step])
  set c : ℝ≥0 := (⌈l⌉₊ : ℝ≥0) * zmodDef_76 η l with hc
  have mvpoly_poly_sum_mem_lem_30 : (c : ℝ) = ⌈l⌉₊ * lo η l := by
    rw [hc, NNReal.coe_mul, zmodDef_76, Real.coe_toNNReal _ matrix_linear_eq_of_inj_lem_20.le]; rfl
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

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1282

namespace CoreArithmeticNs80
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ}

theorem matrix_linear_eq_lem_192 (h : ConvexMeasureNs1122 p η l) (L : WittSubspaceNs138 D η l) (j : ℕ) :
    Le ((L.G j).up (j + 1)) (L.G (j + 1)) ∧ ConvexMeasureStruct116 (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) ∧
      Le (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) fun E =>
          L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E := by
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hb := ConvexMeasureNs1798.Lift.box (O := O) h hG hG' (O.convex_measure_prop_lem_1486 h hG)
  exact ⟨(O.convex_measure_prop_lem_1486 h hG).mono h hG hG' le_rfl fun _ _ => zero_le, hb.convex_measure_eq_lem_1910,
    hb.mono h hG hb le_rfl fun _ _ => le_rfl⟩

end CoreArithmeticNs80

theorem core_arithmetic_le_lem_1226 : CoreArithmeticNs80 := by
  intro p _ _ CoreArithmeticNs632 n j η l S h ⟨D, L, hL⟩ hj
  have hj' : j + 1 ≤ n := Nat.succ_le_of_lt hj
  obtain ⟨le, convex_measure_eq_lem_1910, flat⟩ := CoreArithmeticNs80.matrix_linear_eq_lem_192 h L j
  have key : (L.G j).up n = ((L.G j).up (j + 1)).up n := (core_arithmetic_eq_lem_5634 j.le_succ hj' (L.G j)).symm
  rw [hL j, hL (j + 1), key]
  refine ⟨core_arithmetic_le_lem_6642 hj' le, ?_, ?_⟩
  · exact convex_measure_le_lem_4338 (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' convex_measure_eq_lem_1910
  · exact core_arithmetic_le_lem_6642 (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E)
      (y := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' flat

end Arithmetic2.E.CoreArithmeticNs3914

end

end

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

private theorem core_arithmetic_le_lem_302 {u L : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000)
    (hL : 1 ≤ 2 * L * u ^ 40) :
    10 ^ 9 ≤ L * u ^ 30 := by
  by_contra h
  push Not at h
  have small : u ^ 10 ≤ (1 / 1000) ^ 10 := pow_le_pow_left₀ hu0.le hu 10
  have split : L * u ^ 40 = L * u ^ 30 * u ^ 10 := by ring
  have pos : 0 < u ^ 10 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h.le pos.le]

private theorem core_arithmetic_le_lem_2224 {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) :
    u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11 ≤ u := by
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have h3 : u ^ 3 ≤ (1 / 1000) ^ 3 := pow_le_pow_left₀ hu0.le hu 3
  have core_arithmetic_eq_lem_23628 : u ^ 6 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have h_step_hyp_48100 : u ^ 10 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have sum : u ^ 3 + 4 * u ^ 6 + 4 * u ^ 10 ≤ 1 := by linarith
  have split : u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11 = u * (u ^ 3 + 4 * u ^ 6 + 4 * u ^ 10) := by ring
  rw [split]
  nlinarith [mul_le_mul_of_nonneg_left sum hu0.le]

private theorem core_arithmetic_le_lem_666 {u M D X ν : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hM : 0 ≤ M)
    (hD0 : 0 ≤ D)
    (hD : D ≤ (1 + u ^ 4) * M) (h_lt_hyp_1802 : 0 < ν - 1) (ratio : X - (ν - 1) ≤ 4 * u ^ 7 * (ν - 1)) :
    X * (D / (ν - 1)) ≤ (1 + u) * M := by
  have h1 : X / (ν - 1) ≤ 1 + 4 * u ^ 7 := by rw [div_le_iff₀ h_lt_hyp_1802]; linarith
  have h4 := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_2224 hu0 hu) hM
  calc X * (D / (ν - 1)) = D * (X / (ν - 1)) := by ring
    _ ≤ D * (1 + 4 * u ^ 7) := mul_le_mul_of_nonneg_left h1 hD0
    _ ≤ (1 + u ^ 4) * M * (1 + 4 * u ^ 7) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = M + M * (u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11) := by ring
    _ ≤ (1 + u) * M := by linarith

private theorem core_arithmetic_le_lem_1510 {u L M X e : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 0 ≤ L)
    (hX : X ≤ 3 * L * u)
    (he0 : 0 ≤ e) (he : e ≤ 3 * L * u ^ 10) (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (4 * e) ≤
        u / 2 * M := by
  have h_eq_hyp_2792 : u ^ 6 ≤ (1 / 1000) ^ 6 := pow_le_pow_left₀ hu0.le hu 6
  have h2 := mul_le_mul_of_nonneg_left h_eq_hyp_2792 (by positivity : 0 ≤ L ^ 2 * u ^ 5)
  have h0 : 0 ≤ L ^ 2 * u ^ 5 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 2)
  calc X * (4 * e) ≤ 3 * L * u * (4 * (3 * L * u ^ 10)) :=
        mul_le_mul hX (by linarith) (by positivity) (by positivity)
    _ = 36 * (L ^ 2 * u ^ 5 * u ^ 6) := by ring
    _ ≤ u / 2 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 2 * M := h3

private theorem core_arithmetic_le_lem_3258 {u L M X ν K e : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (h_lt_hyp_206 : 0 < ν)
    (hX : X ≤ 2 * ν) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) (he0 : 0 ≤ e) (he : e ≤ 3 * L * u ^ 10)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (K * e ^ 2 / ν) ≤ u / 4 * M := by
  have h1 : X / ν ≤ 2 := by rw [div_le_iff₀ h_lt_hyp_206]; linarith
  have h2 : e ^ 2 ≤ (3 * L * u ^ 10) ^ 2 := pow_le_pow_left₀ he0 he 2
  have h3 : K * e ^ 2 ≤ 18 * L ^ 2 * u ^ 6 :=
    calc K * e ^ 2 ≤ K * (3 * L * u ^ 10) ^ 2 := mul_le_mul_of_nonneg_left h2 hK0
      _ = 9 * L ^ 2 * u ^ 6 * (K * u ^ 14) := by ring
      _ ≤ 9 * L ^ 2 * u ^ 6 * 2 := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = 18 * L ^ 2 * u ^ 6 := by ring
  have h5 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 4)
  have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ L ^ 2 * u ^ 5)
  have h0 : 0 ≤ L ^ 2 * u ^ 5 := by positivity
  calc X * (K * e ^ 2 / ν) = X / ν * (K * e ^ 2) := by ring
    _ ≤ 2 * (18 * L ^ 2 * u ^ 6) := mul_le_mul h1 h3 (by positivity) (by norm_num)
    _ = 36 * (L ^ 2 * u ^ 5 * u) := by ring
    _ ≤ u / 4 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 4 * M := h5

private theorem core_arithmetic_le_lem_4608 {u L M X K : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 0 ≤ L)
    (hX : X ≤ 3 * L * u) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) (matrix_linear_mem_of_mvpoly_poly_lem_134 : 864 ≤ L * u ^ 18)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (9 * (K + 2)) ≤ u / 4 * M := by
  have pos : 0 < u ^ 14 := by positivity
  refine le_of_mul_le_mul_right ?_ pos
  have h_le_hyp_10200 : u ^ 14 ≤ 1 := pow_le_one₀ hu0.le (hu.trans (by norm_num))
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 4 * u ^ 14)
  have h4 : 864 * (L * u) ≤ L * u ^ 18 * (L * u) := mul_le_mul_of_nonneg_right matrix_linear_mem_of_mvpoly_poly_lem_134 (by positivity)
  calc X * (9 * (K + 2)) * u ^ 14 = 9 * X * (K * u ^ 14 + 2 * u ^ 14) := by ring
    _ ≤ 9 * (3 * L * u) * 4 := mul_le_mul (by linarith) (by linarith) (by positivity)
        (by positivity)
    _ ≤ u / 4 * u ^ 14 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 4 * M * u ^ 14 := by linarith

private theorem core_arithmetic_le_lem_2002 {u L w ν e K D : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000)
    (hL : 1 ≤ 2 * L * u ^ 40)
    (hw : u ^ 4 / 2 ≤ w) (hD0 : 0 ≤ D) (hD : D ≤ (1 + u ^ 4) * (L ^ 2 * w))
    (h_le_hyp_8874 : L * u ^ 2 / 2 ≤ ν)
    (h_le_hyp_10708 : ν ≤ 2 * L * u) (he0 : 0 ≤ e) (he : e ≤ 2 * L * u ^ 10 + 6) (hK0 : 0 ≤ K)
    (hK : K * u ^ 14 ≤ 2) :
    10 ≤ ν ∧ e ≤ ν / 5 ∧
      (ν + e + 14) * (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) ≤
          (1 + 3 * u) * (L ^ 2 * w) := by
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := core_arithmetic_le_lem_302 hu0 hu hL
  have h_eq_hyp_7516 : 0 ≤ L := by
    by_contra h
    have : L * u ^ 30 < 0 := mul_neg_of_neg_of_pos (not_le.mp h) (by positivity)
    linarith
  have lower (k : ℕ) (hk : k ≤ 30) : 10 ^ 9 ≤ L * u ^ k :=
    matrix_linear_mem_of_mvpoly_poly_lem_134.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu0.le u1 hk) h_eq_hyp_7516)
  have shift (k m : ℕ) : L * u ^ (k + m) ≤ L * u ^ k * (1 / 1000) ^ m := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu m) (by positivity)
  have p1 := lower 1 (by norm_num)
  have p2 := lower 2 (by norm_num)
  have h_eq_hyp_2622 := lower 9 (by norm_num)
  have h_eq_hyp_1038 := lower 10 (by norm_num)
  have h_eq_hyp_8696 := lower 18 (by norm_num)
  have s2 := shift 2 8
  have h_eq_hyp_860 := shift 9 1
  have s1 := shift 1 9
  norm_num at s2 h_eq_hyp_860 s1
  have matrix_linear_eq_lem_9940 : e ≤ 3 * L * u ^ 10 := by linarith
  have e1 : e + 14 ≤ ν := by linarith
  have hν : 10 ≤ ν := by linarith
  refine ⟨hν, by linarith, ?_⟩
  have M0 : L ^ 2 * u ^ 4 / 2 ≤ L ^ 2 * w := by
    have := mul_le_mul_of_nonneg_left hw (sq_nonneg L)
    linarith
  have h_le_hyp_9374 : 0 ≤ L ^ 2 * w := le_trans (by positivity) M0
  have IsArtinGaloisEventuallyPred10 : 0 ≤ u * (L ^ 2 * w) := mul_nonneg hu0.le h_le_hyp_9374
  have PolynomialRingsNs1130 : ν + e + 14 ≤ 3 * L * u := by linarith
  have ratio : ν + e + 14 - (ν - 1) ≤ 4 * u ^ 7 * (ν - 1) := by
    have h1 := mul_le_mul_of_nonneg_left h_le_hyp_8874 (by positivity : (0 : ℝ) ≤ 4 * u ^ 7)
    have h_le_hyp_13770 : u ^ 7 ≤ 1 := pow_le_one₀ hu0.le u1
    have h2 : 4 * u ^ 7 * (L * u ^ 2 / 2) = 2 * (L * u ^ 9) := by ring
    linarith
  have termA := core_arithmetic_le_lem_666 hu0 hu h_le_hyp_9374 hD0 hD (by linarith) ratio
  have termB := core_arithmetic_le_lem_1510 hu0 hu h_eq_hyp_7516 PolynomialRingsNs1130 he0 matrix_linear_eq_lem_9940 M0
  have termC := core_arithmetic_le_lem_3258 (ν := ν) (X := ν + e + 14) hu0 hu (by linarith)
      (by linarith) hK0 hK he0 matrix_linear_eq_lem_9940 M0
  have termD := core_arithmetic_le_lem_4608 (X := ν + e + 14) hu0 hu h_eq_hyp_7516 PolynomialRingsNs1130 hK0 hK (by linarith) M0
  have split : (ν + e + 14) * (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) =
      (ν + e + 14) * (D / (ν - 1)) + (ν + e + 14) * (4 * e) + (ν + e + 14) * (K * e ^ 2 / ν) +
        (ν + e + 14) * (9 * (K + 2)) := by ring
  rw [split]
  linarith

private theorem core_arithmetic_le_lem_4128 {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) : 3 * η / 4 ≤
    absDef_16 η * (1 + η / 2) ∧ absDef_16 η ≤ η := by
  have a0 : 0 < 1 + η / 2 := by linarith
  have matrix_linear_eq_lem_4104 : 0 < 1 - η / 4 := by linarith
  have q0 : 0 < (1 + η / 2) / (1 - η / 4) := div_pos a0 matrix_linear_eq_lem_4104
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos q0
    rw [inv_div] at h
    have split : 1 - (1 - η / 4) / (1 + η / 2) = 3 * η / 4 / (1 + η / 2) := by field_simp; ring
    rw [split, div_le_iff₀ a0] at h
    exact h
  · have h := Real.log_le_sub_one_of_pos q0
    have h2 : (1 + η / 2) / (1 - η / 4) ≤ 1 + η := by rw [div_le_iff₀ matrix_linear_eq_lem_4104]; nlinarith
    unfold absDef_16
    linarith

private theorem core_arithmetic_le_lem_66 {η l : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) (hl : 0 ≤ l) :
    coreArithmeticDef_1446 η l ≤ (1 + η) * (lo η l ^ 2 * absDef_16 η) := by
  have matrix_linear_eq_lem_4104 : 0 < 1 - η / 4 := by linarith
  have hw := (core_arithmetic_le_lem_4128 h0 h1).1
  refine le_of_mul_le_mul_right ?_ matrix_linear_eq_lem_4104
  have h_eq_hyp_7516 : 0 ≤ lo η l := by unfold lo; positivity
  have h2 := mul_le_mul_of_nonneg_left hw (sq_nonneg (lo η l))
  have h3 : 0 ≤ lo η l ^ 2 * absDef_16 η * (η / 4 - η ^ 2 / 4) := by
    have polynomial_rings_lt_lem_158 : 0 ≤ absDef_16 η := by nlinarith
    have : 0 ≤ η / 4 - η ^ 2 / 4 := by nlinarith
    positivity
  calc coreArithmeticDef_1446 η l * (1 - η / 4) = lo η l ^ 2 * (3 * η / 4) := by unfold coreArithmeticDef_1446 lo polynomial_rings_prop_lem_12; ring
    _ ≤ lo η l ^ 2 * (absDef_16 η * (1 + η / 2)) := h2
    _ ≤ (1 + η) * (lo η l ^ 2 * absDef_16 η) * (1 - η / 4) := by nlinarith

theorem core_arithmetic_lt_lem_562 : IsCoreArithmeticLePred166 := by
  intro p n j t η l ε exp_eventually_lem_18 hj ε0 h_eq_hyp_8616
  have t0 : 0 < t := lt_of_lt_of_le (by norm_num) exp_eventually_lem_18.matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨s, hs⟩ : ∃ s, s = √t := ⟨_, rfl⟩
  have s2 : s ^ 2 = t := by rw [hs]; exact Real.sq_sqrt t0.le
  have h_le_hyp_3860 : 1000 ≤ s := by rw [hs, Real.le_sqrt (by norm_num) t0.le]; linarith [exp_eventually_lem_18.matrix_linear_mem_of_mvpoly_poly_lem_134]
  have s0 : 0 < s := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = s⁻¹ := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have us : u * s = 1 := by rw [hu]; exact inv_mul_cancel₀ s0.ne'
  have h_le_hyp_7818 : u ≤ 1 / 1000 := by nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_3860 u0.le]
  have hη : η = u ^ 4 := by rw [exp_eventually_lem_18.width, ← s2, hu]; ring
  have val_fld_3528 := exp_eventually_lem_18.par.val_fld_3528
  have h_norm_le_hyp_56 := exp_eventually_lem_18.par.val_fld_1200
  have hl : 0 ≤ l := by linarith [exp_eventually_lem_18.par.sqrtNormIntegralDef]
  have h_eq_hyp_7516 : 0 ≤ lo η l := by unfold lo; nlinarith
  have L2 : l / 2 ≤ lo η l := by unfold lo; nlinarith
  have core_arithmetic_eq_lem_17954 : t ^ 20 * u ^ 40 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
  have hL : 1 ≤ 2 * lo η l * u ^ 40 := by
    have := mul_le_mul_of_nonneg_right exp_eventually_lem_18.pow (by positivity : (0 : ℝ) ≤ u ^ 40)
    nlinarith [mul_le_mul_of_nonneg_right L2 (by positivity : (0 : ℝ) ≤ u ^ 40)]
  obtain ⟨hw1, core_arithmetic_exists_lem_718⟩ := core_arithmetic_le_lem_4128 val_fld_3528 h_norm_le_hyp_56
  have hw : u ^ 4 / 2 ≤ absDef_16 η := by rw [← hη]; nlinarith
  have hD := core_arithmetic_le_lem_66 val_fld_3528 h_norm_le_hyp_56 hl
  have matrix_linear_eq_lem_662 : 1 + η = 1 + u ^ 4 := by rw [hη]
  rw [matrix_linear_eq_lem_662] at hD
  have hD0 : 0 ≤ coreArithmeticDef_1446 η l := by
    have e : coreArithmeticDef_1446 η l = lo η l * (l * (3 * η / 4)) := by unfold coreArithmeticDef_1446 lo polynomial_rings_prop_lem_12; ring
    rw [e]
    positivity
  have polynomial_rings_lt_lem_158 : 0 ≤ absDef_16 η := le_trans (by positivity) hw
  have tendstoDef_18 : (j : ℝ) + 1 ≤ t := by
    have : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    push_cast at this
    linarith [exp_eventually_lem_18.order]
  have polynomial_rings_exists_lem_550 : u ^ 2 / 2 ≤ √((2 * j + 1) * absDef_16 η) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have : absDef_16 η ≤ (2 * j + 1) * absDef_16 η := le_mul_of_one_le_left polynomial_rings_lt_lem_158 (by linarith)
    nlinarith
  have mvpoly_poly_eq_zero_lem_40 : √((2 * j + 1) * absDef_16 η) ≤ 2 * u := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : (2 * j + 1) * absDef_16 η ≤ (2 * t) * η :=
      mul_le_mul (by linarith) core_arithmetic_exists_lem_718 (by linarith) (by positivity)
    have h3 : 2 * t * η = 2 * u ^ 2 := by
      have e : s ^ 2 * u ^ 4 = u ^ 2 * (u * s) ^ 2 := by ring
      rw [hη, ← s2, mul_assoc, e, us]
      ring
    nlinarith
  have h_le_hyp_8874 : lo η l * u ^ 2 / 2 ≤ coreArithmeticDef_2300 η l j := by
    unfold coreArithmeticDef_2300; nlinarith [mul_le_mul_of_nonneg_left polynomial_rings_exists_lem_550 h_eq_hyp_7516]
  have h_le_hyp_10708 : coreArithmeticDef_2300 η l j ≤ 2 * lo η l * u := by
    unfold coreArithmeticDef_2300; nlinarith [mul_le_mul_of_nonneg_left mvpoly_poly_eq_zero_lem_40 h_eq_hyp_7516]
  have hε : ε ≤ 2 * u ^ 10 := by rw [← s2] at h_eq_hyp_8616; rw [hu]; convert h_eq_hyp_8616 using 1; ring
  have he : lo η l * ε + 6 ≤ 2 * lo η l * u ^ 10 + 6 := by
    nlinarith [mul_le_mul_of_nonneg_left hε h_eq_hyp_7516]
  have hK : (sum_exists_lem_32 t : ℝ) * u ^ 14 ≤ 2 := by
    have h1 : (sum_exists_lem_32 t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : t ^ 7 * u ^ 14 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
    have h3 : u ^ 14 ≤ 1 := pow_le_one₀ u0.le (h_le_hyp_7818.trans (by norm_num))
    nlinarith [mul_le_mul_of_nonneg_right h1.le (by positivity : (0 : ℝ) ≤ u ^ 14)]
  have key := core_arithmetic_le_lem_2002 u0 h_le_hyp_7818 hL hw hD0 hD h_le_hyp_8874 h_le_hyp_10708 (by positivity) he (by positivity) hK
  refine ⟨key.1, key.2.1, ?_⟩
  have h3 : 3 / √t = 3 * u := by rw [← hs, hu]; ring
  have val_fld_3136 : 0 < coreArithmeticDef_2300 η l j - 1 := by linarith [key.1]
  have MatrixLinearNs996 : 0 ≤ coreArithmeticDef_1446 η l / (coreArithmeticDef_2300 η l j - 1) + 4 * (lo η l * ε + 6) +
      (sum_exists_lem_32 t : ℝ) * (lo η l * ε + 6) ^ 2 / coreArithmeticDef_2300 η l j + 9 * ((sum_exists_lem_32 t : ℝ) + 2) := by
    have h1 := div_nonneg hD0 val_fld_3136.le
    have h2 : 0 ≤ (sum_exists_lem_32 t : ℝ) * (lo η l * ε + 6) ^ 2 / coreArithmeticDef_2300 η l j :=
      div_nonneg (by positivity) (by linarith [key.1])
    have h4 : 0 ≤ lo η l * ε := by positivity
    have h5 : 0 ≤ (sum_exists_lem_32 t : ℝ) := by positivity
    linarith
  unfold coreArithmeticDef_262
  rw [h3, mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) MatrixLinearNs996) key.2.2

end Arithmetic2.E.CoreArithmeticNs3914

end

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem core_arithmetic_eq_lem_24510 : IsCoreArithmeticEqPred1024 := by
  intro K n s _ _ w p
  have ok := w.ok
  have ht : (10 : ℝ) ^ 6 ≤ Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s := (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 le_rfl).trans ok.1
  have core_arithmetic_prop_lem_1342 : Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s ≤ s.lam := by
    simpa using ok.convex_measure_le_lem_1586 (a := 1) (by have := w.exponent; omega)
  have h_le_hyp_4776 : s.lam ≤ s.J := by simpa using ok.convex_measure_eventually_lem_4 (a := 1) (by have := K.prop_fld_234; omega)
  have matrix_eq_zero_lem_168 : 2 ≤ s.J := by linarith
  have h_le_hyp_12550 : 2 * s.J ≤ s.J ^ 10 := by
    have : s.J ≤ s.J ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have hp : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) := p.2.1
  have h0 : 0 < Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s := by linarith
  refine ⟨⟨?_, by rw [Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred]; positivity, ?_, by linarith, by linarith⟩, rfl, ht,
    (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1296 (n : ℝ)).trans ok.1, ok.convex_measure_le_lem_1586 w.exponent⟩
  · exact_mod_cast (show (7 : ℝ) ≤ ((p.1 : ℕ) : ℝ) by linarith)
  · rw [Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
    nlinarith

end Arithmetic2.E.CoreArithmeticNs3914

end
