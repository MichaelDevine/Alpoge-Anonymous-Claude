module

public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6

import Proofs.ConvexMeasure.ConvexMeasureFrameNsIntegrableEqZero

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (ConvexMeasureNs198 ConvexMeasureNs1140 AlgClosureLoc6 zmodDef_28 ArtinGaloisStruct14 zmodZmodDef_264)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_lt_lem_240 card_lt_lem_54 e zmodDef_6 absZmodDef_44 zmodDef_38)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (val_exists_lem)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198 (B a abs_ne_zero_lem_122 m)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1140
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1140 (const polynomial_rings_eq_lem_6)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1140
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs (convex_measure_eq_zero_lem_586 MatrixLinearNs364 ConvexMeasureThreeNs ArtinGaloisStruct12 card_zmod_ne_lem_8 polynomial_rings_prop_of_mvpoly_poly_lem_412)
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs (complex_analytic_eq_lem_464 card_eq_lem_176 convex_measure_le_lem_1304 sumZmodZmodDef core_arithmetic_mem_lem_204 convex_measure_eq_zero_lem_160)
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs (convex_measure_eq_lem_62 abelian_heights_eq_lem_3072 convex_measure_eq_zero_lem_616 zmod_eq_zero_lem_74 convex_measure_eq_lem_5394 hom)
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs (lin_indep_zmod_eq_lem_14 matrix_linear_prop_of_mvpoly_poly_lem_16 card_prop_lem_12 card_prop_lem_16 convex_measure_le_lem_292 zmod_ne_lem_30)
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs (contNormDef)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs.MatrixLinearNs364
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs.MatrixLinearNs364 (convex_measure_eq_lem_4650 integrable_eq_lem convex_measure_eq_zero_lem_126 integral_eq_lem_198)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs.MatrixLinearNs364
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs.ConvexMeasureThreeNs
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs.ConvexMeasureThreeNs (zmod_lt_lem_18 abs_eq_zero_lem convex_measure_eq_lem_3674)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs.ConvexMeasureThreeNs
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

def lo (η l : ℝ) : ℝ := l * (1 - η / 4)

def polynomial_rings_prop_lem_12 (η l : ℝ) : ℝ := l * (1 + η / 2)

def absDef_16 (η : ℝ) : ℝ := Real.log ((1 + η / 2) / (1 - η / 4))

def coreArithmeticDef_804 (η l : ℝ) : Set ℝ := Set.Ioo (lo η l) (polynomial_rings_prop_lem_12 η l)

def matrixLinearDef_20 (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal

def PolynomialRingsNs1156 (η l : ℝ) : ℝ≥0 := (polynomial_rings_prop_lem_12 η l).toNNReal

def IsSuppAbsLePred (η l : ℝ) (μ : ℝ) : ℝ≥0 := (min (polynomial_rings_prop_lem_12 η l - μ) (2 * μ - 2 * lo η l)).toNNReal

def convexMeasureDef_566 (η l : ℝ) : ℝ → ℝ≥0 := (coreArithmeticDef_804 η l).indicator 1

structure ConvexMeasureNs1122 (p : ℕ) (η l : ℝ) : Prop where
  val_fld_5902 : 7 ≤ p
  val_fld_3528 : 0 < η
  val_fld_1200 : η < 1 / 4
  prop_fld_308 : 1 ≤ lo η l
  hip : polynomial_rings_prop_lem_12 η l ≤ p

theorem ConvexMeasureNs1122.sum_le_lem_8 {p : ℕ} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) : 1 ≤ l := by
  have h1 := h.prop_fld_308
  have := h.val_fld_3528
  have := h.val_fld_1200
  unfold lo at h1
  by_contra hl
  push_neg at hl
  nlinarith [mul_pos (show (0 : ℝ) < 1 - η / 4 by linarith) (show (0 : ℝ) < 1 - l by linarith)]

theorem ConvexMeasureNs1122.convex_measure_prop_lem_1056 {p : ℕ} {η l : ℝ} (val_fld_5902 : 7 ≤ p) (val_fld_3528 : 0 < η) (val_fld_1200 : η < 1 / 4) (sqrtNormIntegralDef : 2 ≤ l)
    (lp : 2 * l ≤ p) : ConvexMeasureNs1122 p η l where
  val_fld_5902 := val_fld_5902
  val_fld_3528 := val_fld_3528
  val_fld_1200 := val_fld_1200
  prop_fld_308 := by unfold lo; nlinarith
  hip := by unfold polynomial_rings_prop_lem_12; nlinarith

variable {p : ℕ} [Fact p.Prime]

theorem ConvexMeasureNs1122.convex_measure_subset_lem_2 {η l : ℝ} (h : ConvexMeasureNs1122 p η l) : coreArithmeticDef_804 η l ⊆ Set.Ico 1 (p : ℝ) := by
  intro μ hμ
  exact ⟨h.prop_fld_308.trans hμ.1.le, hμ.2.trans_le h.hip⟩

private theorem ConvexMeasureNs1122.convex_measure_le_lem_4258 {η l : ℝ} (h : ConvexMeasureNs1122 p η l) : 0 < lo η l ∧ lo η l ≤ polynomial_rings_prop_lem_12 η l := by
  have := h.val_fld_3528; have := h.val_fld_1200; have := h.sum_le_lem_8; simp only [lo, polynomial_rings_prop_lem_12]; constructor <;> nlinarith

theorem convex_measure_eq_lem_6614 (η l : ℝ) : ConvexMeasureNs1140 p (convexMeasureDef_566 η l) := by
  refine ⟨measurable_const.indicator measurableSet_Ioo, ⟨1, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ coreArithmeticDef_804 η l <;> simp [convexMeasureDef_566, hμ]

theorem integral_eq_lem_66 (η l : ℝ) : ConvexMeasureNs1140 p (IsSuppAbsLePred η l) := by
  have hc : Continuous (IsSuppAbsLePred η l) := by unfold IsSuppAbsLePred; fun_prop
  refine ⟨hc.measurable, ?_⟩
  exact (isCompact_Icc.bddAbove_image hc.continuousOn).mono
    (Set.image_mono Set.Ico_subset_Icc_self)

private theorem convex_measure_eq_lem_4196 {η l : ℝ} (μ : ℝ) :
    ((convexMeasureDef_566 η l μ : NNReal) : ℝ) = (coreArithmeticDef_804 η l).indicator (fun _ => (1 : ℝ)) μ := by
  by_cases hμ : μ ∈ coreArithmeticDef_804 η l <;> simp [convexMeasureDef_566, hμ]

private theorem integral_eq_lem_368 {η l : ℝ} (h : ConvexMeasureNs1122 p η l) (f : ℝ → ℝ) :
    ∫ μ, (coreArithmeticDef_804 η l).indicator f μ ∂zmodDef_38 p = ∫ μ in lo η l..polynomial_rings_prop_lem_12 η l, μ⁻¹ * f μ := by
  obtain ⟨hlo, hle⟩ := h.convex_measure_le_lem_4258
  rw [coreArithmeticDef_804, integral_indicator measurableSet_Ioo, zmodDef_38,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr
      (show Set.Ioo (lo η l) (polynomial_rings_prop_lem_12 η l) ⊆ Set.Ico 1 (p : ℝ) from h.convex_measure_subset_lem_2),
    intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
  have : 0 ≤ μ⁻¹ := inv_nonneg.mpr (hlo.trans hμ.1).le
  simp [ENNReal.toReal_ofReal this, smul_eq_mul]

theorem ConvexMeasureNs1122.integral_eq_lem_82 {η l : ℝ} (h : ConvexMeasureNs1122 p η l) : ∫ μ, (convexMeasureDef_566 η l μ : ℝ) ∂zmodDef_38 p = absDef_16 η ∧
    ∫ μ, μ * (convexMeasureDef_566 η l μ : ℝ) ∂zmodDef_38 p = polynomial_rings_prop_lem_12 η l - lo η l ∧
    ∫ μ, μ ^ 2 * (convexMeasureDef_566 η l μ : ℝ) ∂zmodDef_38 p = (polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) / 2 := by
  obtain ⟨hlo, hle⟩ := h.convex_measure_le_lem_4258
  have h_step_hyp_60696 : ∀ n : ℕ, (fun μ => μ ^ n * (convexMeasureDef_566 η l μ : ℝ)) = (coreArithmeticDef_804 η l).indicator (· ^ n) := by
    intro n; funext μ; rw [convex_measure_eq_lem_4196]; by_cases hμ : μ ∈ coreArithmeticDef_804 η l <;> simp [hμ]
  have hpos : ∀ μ ∈ Set.uIcc (lo η l) (polynomial_rings_prop_lem_12 η l), μ ≠ 0 := fun μ hμ => by
    rw [Set.uIcc_of_le hle] at hμ
    exact (hlo.trans_le hμ.1).ne'
  refine ⟨?_, ?_, ?_⟩
  · have h0 := h_step_hyp_60696 0; simp only [pow_zero, one_mul] at h0
    rw [h0, integral_eq_lem_368 h]
    simp only [mul_one]
    rw [integral_inv_of_pos hlo (hlo.trans_le hle), absDef_16, lo, polynomial_rings_prop_lem_12,
      mul_div_mul_left _ _ (by linarith [h.sum_le_lem_8] : l ≠ 0)]
  · have h1 := h_step_hyp_60696 1; simp only [pow_one] at h1
    rw [h1, integral_eq_lem_368 h,
      intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun μ hμ =>
          inv_mul_cancel₀ (hpos μ hμ)]
    simp
  · rw [h_step_hyp_60696 2, integral_eq_lem_368 h,
      intervalIntegral.integral_congr (g := fun μ => μ) fun μ hμ => by
        simp only; field_simp [hpos μ hμ]]
    simp [integral_id]

theorem ConvexMeasureNs1122.convex_measure_le_lem_36 {η l : ℝ} (h : ConvexMeasureNs1122 p η l) (μ : ℝ) :
    (IsSuppAbsLePred η l μ : ℝ) ≤ η * l / 2 ∧ (0 < IsSuppAbsLePred η l μ ↔ μ ∈ coreArithmeticDef_804 η l) := by
  have := h.val_fld_3528; have := h.sum_le_lem_8
  refine ⟨?_, ?_⟩
  · rw [IsSuppAbsLePred, Real.coe_toNNReal']
    refine max_le ?_ (by positivity)
    have h1 := min_le_left (polynomial_rings_prop_lem_12 η l - μ) (2 * μ - 2 * lo η l)
    have h2 := min_le_right (polynomial_rings_prop_lem_12 η l - μ) (2 * μ - 2 * lo η l)
    simp only [lo, polynomial_rings_prop_lem_12] at h1 h2 ⊢
    linarith
  · simp only [IsSuppAbsLePred, Real.toNNReal_pos, lt_min_iff, coreArithmeticDef_804, Set.mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem ConvexMeasureNs1122.core_arithmetic_le_lem_3084 {η l : ℝ} (h : ConvexMeasureNs1122 p η l) : η / 2 ≤ absDef_16 η ∧ absDef_16 η ≤ η ∧ Real.exp
    (absDef_16 η) ≤ 1 + η := by
  have := h.val_fld_3528; have := h.val_fld_1200
  have hd : 0 < 1 - η / 4 := by linarith
  set x := (1 + η / 2) / (1 - η / 4) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x - 1 ≤ η := by
    rw [hx, div_sub_one hd.ne', div_le_iff₀ hd]; nlinarith
  have hx2 : η / 2 ≤ 1 - x⁻¹ := by
    rw [hx, inv_div, one_sub_div (by positivity), le_div_iff₀ (by positivity)]; nlinarith
  refine ⟨hx2.trans (Real.one_sub_inv_le_log_of_pos hx0),
    (Real.log_le_sub_one_of_pos hx0).trans hx1, ?_⟩
  rw [absDef_16, Real.exp_log hx0]; linarith

private theorem exp_integral_le_of_abs_lem_2 {a b c : ℝ} (hc : 0 < c) :
    ∫ x in a..b, Real.exp (-(c * (x - a))) ≤ 1 / c ∧
      ∫ x in a..b, Real.exp (-(c * (b - x))) ≤ 1 / c := by
  have h1 := intervalIntegral.integral_comp_mul_sub (fun x => Real.exp (-x)) (a := a) (b := b)
    hc.ne' (c * a)
  have h2 := intervalIntegral.integral_comp_mul_sub Real.exp (a := a) (b := b) hc.ne' (c * b)
  have := mul_pos (inv_pos.2 hc) (Real.exp_pos (c * a - c * b))
  simp only [mul_sub, neg_sub] at h1 h2 ⊢
  rw [h1, h2, intervalIntegral.integral_comp_neg, integral_exp, integral_exp]
  simp only [neg_sub, sub_self, neg_zero, Real.exp_zero, smul_eq_mul, one_div]
  constructor <;> nlinarith

theorem ConvexMeasureNs1122.integral_le_lem_68 {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∫ μ in coreArithmeticDef_804 η l, (max (l - ρ * IsSuppAbsLePred η l μ) 0) ^ 2 ∂zmodDef_38 p ≤ l ^ 2 / ρ := by
  have := h.val_fld_3528; have := h.val_fld_1200; have := h.sum_le_lem_8
  obtain ⟨hlo, hle⟩ := h.convex_measure_le_lem_4258
  have h_lt_hyp_894 : 0 < ρ := by linarith
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  have matrix_linear_eq_lem_5150 : ∀ a : ℝ, 0 ≤ a → (max (l - ρ * a) 0) ^ 2 ≤ l ^ 2 * Real.exp (-(2 * ρ / l * a)) := by
    intro a ha
    have h1 : max (l - ρ * a) 0 ≤ l * Real.exp (-(ρ / l * a)) := by
      refine max_le ?_ (by positivity)
      have := Real.add_one_le_exp (-(ρ / l * a))
      have e : l * (-(ρ / l * a) + 1) = l - ρ * a := by field_simp; ring
      nlinarith
    calc (max (l - ρ * a) 0) ^ 2 ≤ (l * Real.exp (-(ρ / l * a))) ^ 2 :=
          pow_le_pow_left₀ (le_max_right _ _) h1 2
      _ = l ^ 2 * Real.exp (-(2 * ρ / l * a)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  set c := 2 * ρ / l with hc
  have hc0 : 0 < c := by positivity
  have matrix_linear_exists_lem_288 : ∀ μ ∈ Set.Icc (lo η l) (polynomial_rings_prop_lem_12 η l), μ⁻¹ * (max (l - ρ * IsSuppAbsLePred η l μ) 0) ^ 2 ≤
      (lo η l)⁻¹ * (l ^ 2 * Real.exp (-(2 * c * (μ - lo η l))) + l ^ 2 * Real.exp
          (-(c * (polynomial_rings_prop_lem_12 η l - μ)))) := by
    rintro μ ⟨h1, h2⟩
    have hψ : (IsSuppAbsLePred η l μ : ℝ) = min (polynomial_rings_prop_lem_12 η l - μ) (2 * μ - 2 * lo η l) := by
      rw [IsSuppAbsLePred, Real.coe_toNNReal _ (le_min (by linarith) (by linarith))]
    have hq : (max (l - ρ * IsSuppAbsLePred η l μ) 0) ^ 2 ≤
        (max (l - ρ * (2 * (μ - lo η l))) 0) ^ 2 + (max (l - ρ * (polynomial_rings_prop_lem_12 η l - μ)) 0) ^ 2 := by
      rw [hψ]
      rcases min_choice (polynomial_rings_prop_lem_12 η l - μ) (2 * μ - 2 * lo η l) with e | e <;> rw [e]
      · nlinarith [sq_nonneg (max (l - ρ * (2 * (μ - lo η l))) 0)]
      · rw [show 2 * μ - 2 * lo η l = 2 * (μ - lo η l) by ring]
        nlinarith [sq_nonneg (max (l - ρ * (polynomial_rings_prop_lem_12 η l - μ)) 0)]
    have e1 := matrix_linear_eq_lem_5150 (2 * (μ - lo η l)) (by linarith)
    have e2 := matrix_linear_eq_lem_5150 (polynomial_rings_prop_lem_12 η l - μ) (by linarith)
    rw [show 2 * c * (μ - lo η l) = c * (2 * (μ - lo η l)) by ring]
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ hlo h1) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hlo.le))
  have hcont : Continuous fun μ => (max (l - ρ * (IsSuppAbsLePred η l μ : ℝ)) 0) ^ 2 := by
    have : Continuous (IsSuppAbsLePred η l) := by unfold IsSuppAbsLePred; fun_prop
    fun_prop
  rw [← integral_indicator (show MeasurableSet (coreArithmeticDef_804 η l) from measurableSet_Ioo),
    integral_eq_lem_368 h]
  calc ∫ μ in lo η l..polynomial_rings_prop_lem_12 η l, μ⁻¹ * (max (l - ρ * IsSuppAbsLePred η l μ) 0) ^ 2
      ≤ ∫ μ in lo η l..polynomial_rings_prop_lem_12 η l, (lo η l)⁻¹ * (l ^ 2 * Real.exp (-(2 * c * (μ - lo η l))) +
          l ^ 2 * Real.exp (-(c * (polynomial_rings_prop_lem_12 η l - μ)))) := by
        apply intervalIntegral.integral_mono_on hle
        · apply ContinuousOn.intervalIntegrable
          exact ((continuousOn_inv₀.mono fun x hx => by
            rw [Set.uIcc_of_le hle] at hx; exact (hlo.trans_le hx.1).ne').mul hcont.continuousOn)
        · apply Continuous.intervalIntegrable; fun_prop
        · exact matrix_linear_exists_lem_288
    _ = (lo η l)⁻¹ * l ^ 2 * ((∫ μ in lo η l..polynomial_rings_prop_lem_12 η l, Real.exp (-(2 * c * (μ - lo η l)))) +
          ∫ μ in lo η l..polynomial_rings_prop_lem_12 η l, Real.exp (-(c * (polynomial_rings_prop_lem_12 η l - μ)))) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    _ ≤ (lo η l)⁻¹ * l ^ 2 * (1 / (2 * c) + 1 / c) := by
        gcongr
        · exact (exp_integral_le_of_abs_lem_2 (by positivity)).1
        · exact (exp_integral_le_of_abs_lem_2 hc0).2
    _ ≤ l ^ 2 / ρ := by
        rw [hc]; simp only [lo]
        rw [inv_eq_one_div, div_mul_eq_mul_div, one_mul]
        have hd : 0 < 1 - η / 4 := by linarith
        have e : l ^ 2 / (l * (1 - η / 4)) * (1 / (2 * (2 * ρ / l)) + 1 / (2 * ρ / l)) =
            l ^ 2 / ρ * (3 / (4 * (1 - η / 4))) := by field_simp; ring
        rw [e]
        apply mul_le_of_le_one_right (by positivity)
        rw [div_le_one (by linarith)]; linarith

open ConvexMeasureFrameNs

private theorem sum_eq_of_zmod_lem_20 (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
    (ω : NNReal) (g : NNReal → ℝ) (hg : g 0 = 0) : ∑ t, g (abelian_heights_eq_lem_3072 N s t ω) = g (zmodZmodDef_264 N ω) := by
  obtain ⟨h1, h2⟩ := ConvexMeasureFrameNs.convex_measure_eq_zero_lem_616 N s (val_exists_lem N ω s) (ω := ω) fun _ => rfl
  rw [Finset.sum_eq_single (val_exists_lem N ω s) (fun u _ hu => by rw [h2 u hu, hg]) (by simp), h1]

private theorem convex_measure_eq_of_zmod_lem_428 (N : Finset (OnePoint (ZMod p))) (s s' : OnePoint (ZMod p))
    (γ : ℝ → NNReal) (μ : ℝ) :
    sumZmodZmodDef (hom (ArtinGaloisStruct12 N) γ μ) (fun t => hom (abelian_heights_eq_lem_3072 N s t) γ μ) =
      sumZmodZmodDef (hom (ArtinGaloisStruct12 N) γ μ) (fun t => hom (abelian_heights_eq_lem_3072 N s' t) γ μ) := by
  simp only [sumZmodZmodDef]
  congr 1
  have key := fun s₀ => sum_eq_of_zmod_lem_20 N s₀ (γ μ / μ.toNNReal)
    (fun x => 2 * (((μ.toNNReal * x : NNReal) : ℝ) * hom (ArtinGaloisStruct12 N) γ μ) +
      ((μ.toNNReal * x : NNReal) : ℝ) * (μ.toNNReal * x : NNReal)) (by simp)
  exact (key s).trans (key s').symm

private theorem ConvexMeasureNs1122.convex_measure_le_lem_3076 {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) {ω : ℝ≥0}
    (hω : μ * ω = l) (coreArithmeticDef_804 : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) :
    μ * zmodZmodDef_264 (zmodDef_28 p) ω ≤ 4 * lo η l - 3 * l := by
  have val_fld_5902 := h.val_fld_5902
  have val_fld_3528 := h.val_fld_3528
  have val_fld_1200 := h.val_fld_1200
  have prop_fld_308 := h.prop_fld_308
  have hip := h.hip
  have convex_measure_eq_of_exp_lem_4 : lo η l = l * (1 - η / 4) := rfl
  have exp_lt_lem_32 : polynomial_rings_prop_lem_12 η l = l * (1 + η / 2) := rfl
  have h_le_hyp_7150 : (7 : ℝ) ≤ p := by exact_mod_cast val_fld_5902
  have μ1 := hμ.1
  have h_eq_hyp_4034 := hμ.2
  have l1 : 1 ≤ l := by
    rw [convex_measure_eq_of_exp_lem_4] at prop_fld_308
    by_contra c
    push_neg at c
    nlinarith
  have prop_fld_754 : (0 : ℝ) < ω := by
    by_contra c
    push_neg at c
    nlinarith [ω.coe_nonneg]
  have lp : l ≤ p := by rw [exp_lt_lem_32] at hip; nlinarith
  have d0 := (zmodZmodDef_264 (zmodDef_28 p) ω).coe_nonneg
  have h_step_hyp_7944 : 5 * (zmodZmodDef_264 (zmodDef_28 p) ω : ℝ) ≤ 3 * ω → μ * zmodZmodDef_264 (zmodDef_28 p) ω ≤ 4 * lo η l - 3 * l := by
    intro h5
    have : 5 * (μ * zmodZmodDef_264 (zmodDef_28 p) ω) ≤ 3 * l := by nlinarith
    rw [convex_measure_eq_of_exp_lem_4]
    nlinarith
  have mul : ∀ ν : ℝ≥0, (zmodZmodDef_264 (zmodDef_28 p) ((p : ℝ≥0) * ν) : ℝ) = p * zmodZmodDef_264 (zmodDef_28 p) ν := by
    intro ν
    have e : zmodZmodDef_264 (zmodDef_28 p) ((p : ℝ≥0) * ν) = (p : ℝ≥0) * zmodZmodDef_264 (zmodDef_28 p) ν := (convex_measure_lt_lem_240 (zmodDef_28 p) fun _ => ν).1
    rw [e, NNReal.coe_mul, NNReal.coe_natCast]
  by_cases a : 2 < p * (ω : ℝ) ∧ 2 * (ω : ℝ) ≤ p
  · exact h_step_hyp_7944 (ConvexMeasureFrameNs.convex_measure_le_lem_292 val_fld_5902 a.1 a.2 coreArithmeticDef_804)
  rcases not_and_or.1 a with b | c
  ·
    push_neg at b
    have e := mul ω
    have hν : (((p : ℝ≥0) * ω : ℝ≥0) : ℝ) = p * ω := by rw [NNReal.coe_mul, NNReal.coe_natCast]
    by_cases h_lt_hyp_1180 : 2 < 3 * (((p : ℝ≥0) * ω : ℝ≥0) : ℝ) ∧ 3 * (((p : ℝ≥0) * ω : ℝ≥0) : ℝ) < 4
    · have w := (ConvexMeasureFrameNs.contNormDef val_fld_5902 h_lt_hyp_1180.1 h_lt_hyp_1180.2 (6 : ZMod p)).1
      have h_le_hyp_5070 : (p : ℝ) * zmodZmodDef_264 (zmodDef_28 p) ω ≤ 4 - 3 * (p * ω) := by
        rw [← e, w, hν]
        exact min_le_right _ _
      have h1 : (p : ℝ) * (μ * zmodZmodDef_264 (zmodDef_28 p) ω) ≤ 4 * μ - 3 * p * l := by
        have := mul_le_mul_of_nonneg_left h_le_hyp_5070 (by linarith : (0 : ℝ) ≤ μ)
        have e2 : μ * (4 - 3 * (p * ω)) = 4 * μ - 3 * p * (μ * ω) := by ring
        rw [e2, hω] at this
        linarith
      have h2 : (p : ℝ) * (μ * zmodZmodDef_264 (zmodDef_28 p) ω) < p * (4 - 3 * l) := by nlinarith
      have h3 : μ * zmodZmodDef_264 (zmodDef_28 p) ω < 4 - 3 * l := lt_of_mul_lt_mul_left h2 (by linarith)
      linarith
    · have h5 := ConvexMeasureFrameNs.convex_measure_le_lem_292 val_fld_5902 (ω := (p : ℝ≥0) * ω) (by rw [hν]; nlinarith)
        (by rw [hν]; nlinarith) h_lt_hyp_1180
      rw [e, hν] at h5
      apply h_step_hyp_7944
      nlinarith
  ·
    push_neg at c
    have hp0 : (0 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast (by omega : 0 < p)
    set ν : ℝ≥0 := ω / (p : ℝ≥0) with h_step_hyp_8420
    have h_eq_hyp_884 : (p : ℝ≥0) * ν = ω := by rw [h_step_hyp_8420]; exact mul_div_cancel₀ ω hp0.ne'
    have h_eq_hyp_9204 : (p : ℝ) * ν = ω := by rw [← h_eq_hyp_884, NNReal.coe_mul, NNReal.coe_natCast]
    have e := mul ν
    rw [h_eq_hyp_884] at e
    by_cases h_lt_hyp_1180 : 2 < 3 * (ν : ℝ) ∧ 3 * (ν : ℝ) < 4
    · have w := (ConvexMeasureFrameNs.contNormDef val_fld_5902 h_lt_hyp_1180.1 h_lt_hyp_1180.2 (6 : ZMod p)).1
      have matrix_linear_le_lem_2210 : (zmodZmodDef_264 (zmodDef_28 p) ν : ℝ) ≤ 3 * ν - 2 := by rw [w]; exact min_le_left _ _
      have : μ * zmodZmodDef_264 (zmodDef_28 p) ω ≤ 3 * l - 2 * μ * p := by
        rw [e]
        calc μ * (p * (zmodZmodDef_264 (zmodDef_28 p) ν : ℝ)) = (μ * p) * zmodZmodDef_264 (zmodDef_28 p) ν := by ring
          _ ≤ (μ * p) * (3 * ν - 2) := mul_le_mul_of_nonneg_left matrix_linear_le_lem_2210 (by nlinarith)
          _ = 3 * (μ * (p * ν)) - 2 * μ * p := by ring
          _ = 3 * l - 2 * μ * p := by rw [h_eq_hyp_9204, hω]
      rw [convex_measure_eq_of_exp_lem_4]
      rw [exp_lt_lem_32] at hip
      nlinarith
    · have h5 := ConvexMeasureFrameNs.convex_measure_le_lem_292 val_fld_5902 (ω := ν) (by nlinarith) (by nlinarith) h_lt_hyp_1180
      apply h_step_hyp_7944
      rw [e]
      have := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ p)
      nlinarith

private theorem convex_measure_le_of_zmod_lem {η l : ℝ} (hP : ConvexMeasureNs1122 p η l) {μ : ℝ}
    (hμ : μ ∈ Set.Ico 1 (p : ℝ)) :
    hom (ArtinGaloisStruct12 (zmodDef_28 p)) (fun _ => l.toNNReal) μ +
        hom (abelian_heights_eq_lem_3072 (zmodDef_28 p) (OnePoint.some 6) (OnePoint.some 2)) (fun _ => l.toNNReal) μ ≤ matrixLinearDef_20 η l ∧
      hom (ArtinGaloisStruct12 (zmodDef_28 p)) (fun _ => l.toNNReal) μ +
          hom (abelian_heights_eq_lem_3072 (zmodDef_28 p) (OnePoint.some 6) (OnePoint.some 6)) (fun _ => l.toNNReal)
              μ - matrixLinearDef_20 η l =
        IsSuppAbsLePred η l μ ∧
      ((hom (ArtinGaloisStruct12 (zmodDef_28 p)) (fun _ => l.toNNReal) μ +
          hom (abelian_heights_eq_lem_3072 (zmodDef_28 p) (OnePoint.some 6) (OnePoint.some 6)) (fun _ => l.toNNReal) μ :
              NNReal) : ℝ) +
        ((hom (ArtinGaloisStruct12 (zmodDef_28 p)) (fun _ => l.toNNReal) μ +
          hom (abelian_heights_eq_lem_3072 (zmodDef_28 p) (OnePoint.some 6) (OnePoint.some 2)) (fun _ => l.toNNReal) μ :
              NNReal) : ℝ) =
        3 * l := by
  have h_le_hyp_1826 := hP.val_fld_5902
  have h_lt_hyp_1032 := hP.val_fld_3528
  have h_le_hyp_14512 := hP.val_fld_1200
  have val_fld_1682 := hP.sum_le_lem_8
  have hμ0 : (0 : ℝ) < μ := by linarith [hμ.1]
  set ω : NNReal := l.toNNReal / μ.toNNReal with h_step_hyp_9616
  have hw : μ * (ω : ℝ) = l := by
    rw [h_step_hyp_9616, NNReal.coe_div, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hμ0.le]
    field_simp
  have hx : (hom (ArtinGaloisStruct12 (zmodDef_28 p)) (fun _ => l.toNNReal) μ : ℝ) =
      μ * ((3 * ω - zmodZmodDef_264 (zmodDef_28 p) ω) / 2) := by
    rw [ConvexMeasureFrameNs.convex_measure_le_lem_1304 hμ0.le, ConvexMeasureFrameNs.card_eq_lem_176, ConvexMeasureFrameNs.card_zmod_ne_lem_8 h_le_hyp_1826]
    push_cast
    rfl
  have hg : ∀ u, (hom (abelian_heights_eq_lem_3072 (zmodDef_28 p) (OnePoint.some 6) u) (fun _ => l.toNNReal) μ : ℝ) =
      μ * abelian_heights_eq_lem_3072 (zmodDef_28 p) (OnePoint.some 6) u ω := fun _ => ConvexMeasureFrameNs.convex_measure_le_lem_1304 hμ0.le
  have hab : (abelian_heights_eq_lem_3072 (zmodDef_28 p) (OnePoint.some 6) (OnePoint.some 6) ω : ℝ) +
      abelian_heights_eq_lem_3072 (zmodDef_28 p) (OnePoint.some 6) (OnePoint.some 2) ω = zmodZmodDef_264 (zmodDef_28 p) ω := by
    exact_mod_cast (ConvexMeasureFrameNs.zmod_eq_zero_lem_74 h_le_hyp_1826 ω).1
  have hθ : ((matrixLinearDef_20 η l : NNReal) : ℝ) = l * (2 - η / 2) :=
    Real.coe_toNNReal _ (by nlinarith)
  have h_le_hyp_12416 : l * η ≤ l / 4 := by nlinarith
  have hD0 := (zmodZmodDef_264 (zmodDef_28 p) ω).2
  have ha0 := (abelian_heights_eq_lem_3072 (zmodDef_28 p) (OnePoint.some 6) (OnePoint.some 6) ω).2
  have polynomial_rings_eq_lem_496 := (abelian_heights_eq_lem_3072 (zmodDef_28 p) (OnePoint.some 6) (OnePoint.some 2) ω).2
  have h_step_hyp_22524 : 0 ≤ μ * (zmodZmodDef_264 (zmodDef_28 p) ω : ℝ) := mul_nonneg hμ0.le hD0
  have h_step_hyp_38966 : μ * (abelian_heights_eq_lem_3072 (zmodDef_28 p) (OnePoint.some 6) (OnePoint.some 2) ω : ℝ) ≤ μ * zmodZmodDef_264 (zmodDef_28 p) ω :=
    mul_le_mul_of_nonneg_left (by linarith) hμ0.le
  have h_step_hyp_23764 : μ * (abelian_heights_eq_lem_3072 (zmodDef_28 p) (OnePoint.some 6) (OnePoint.some 6) ω : ℝ) ≤ μ * zmodZmodDef_264 (zmodDef_28 p) ω :=
    mul_le_mul_of_nonneg_left (by linarith) hμ0.le
  rw [← NNReal.coe_le_coe, ← NNReal.coe_inj, NNReal.coe_sub_def, IsSuppAbsLePred, Real.coe_toNNReal']
  simp only [NNReal.coe_add, hx, hg, hθ, polynomial_rings_prop_lem_12, lo]
  refine (and_assoc.mp ⟨?_, by linear_combination 3 * hw + μ * hab⟩)
  by_cases h_le_hyp_860 : 2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4
  · obtain ⟨hD, h_step_hyp_25648⟩ := ConvexMeasureFrameNs.contNormDef h_le_hyp_1826 h_le_hyp_860.1 h_le_hyp_860.2 (OnePoint.some 6)
    obtain ⟨h_exp_le_hyp_22, h_le_hyp_9790⟩ := ConvexMeasureFrameNs.convex_measure_eq_zero_lem_616 (zmodDef_28 p) (OnePoint.some 6) (OnePoint.some 6)
      (ω := ω) fun _ => h_step_hyp_25648
    have hE : μ * (zmodZmodDef_264 (zmodDef_28 p) ω : ℝ) = min (3 * l - 2 * μ) (4 * μ - 3 * l) := by
      rw [hD, mul_min_of_nonneg _ _ hμ0.le, show μ * (3 * (ω : ℝ) - 2) = 3 * l - 2 * μ by
        linear_combination 3 * hw, show μ * (4 - 3 * (ω : ℝ)) = 4 * μ - 3 * l by
        linear_combination -3 * hw]
    rw [h_exp_le_hyp_22, h_le_hyp_9790 _ (ConvexMeasureFrameNs.zmod_ne_lem_30 h_le_hyp_1826).symm, NNReal.coe_zero, mul_zero, add_zero]
    refine ⟨by linarith, congrArg (max · 0) ?_⟩
    rcases le_total l μ with h | h
    · rw [min_eq_left (by linarith)] at hE
      rw [min_eq_left (by linarith)]
      linear_combination (3 / 2) * hw + (1 / 2) * hE
    · rw [min_eq_right (by linarith)] at hE
      rw [min_eq_right (by linarith)]
      linear_combination (3 / 2) * hw + (1 / 2) * hE
  · have h5 : μ * (zmodZmodDef_264 (zmodDef_28 p) ω : ℝ) ≤ 4 * (l * (1 - η / 4)) - 3 * l := by
      simpa only [lo] using ConvexMeasureNs1122.convex_measure_le_lem_3076 hP hμ hw h_le_hyp_860
    refine ⟨by linarith, ?_⟩
    rw [max_eq_right (by linarith), max_eq_right]
    rcases not_and_or.mp h_le_hyp_860 with h | h
    · have := mul_le_mul_of_nonneg_left (not_lt.mp h) hμ0.le
      exact (min_le_left _ _).trans (by linarith)
    · have := mul_le_mul_of_nonneg_left (not_lt.mp h) hμ0.le
      exact (min_le_right _ _).trans (by linarith)

private theorem card_abs_ne_zero_lem_4 {γ : ℝ → NNReal}
    {μ : ℝ} (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) (hμ : 1 ≤ μ)
    (h_step_hyp_47216 : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (ArtinGaloisStruct12 N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧
      (∀ u, u ≠ s → hom (abelian_heights_eq_lem_3072 N s u) γ μ = 0) ∧
      hom (ArtinGaloisStruct12 N) γ μ + hom (abelian_heights_eq_lem_3072 N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  by_cases h0 : γ μ = 0
  · have hb := ConvexMeasureFrameNs.ConvexMeasureThreeNs.abs_eq_zero_lem (ConvexMeasureFrameNs.card_prop_lem_12 N) h0
    refine ⟨by simp [hb, h0], fun u _ =>
      ConvexMeasureFrameNs.ConvexMeasureThreeNs.abs_eq_zero_lem (ConvexMeasureFrameNs.card_prop_lem_16 N s u) h0, ?_⟩
    simp [hb, h0, ConvexMeasureFrameNs.ConvexMeasureThreeNs.abs_eq_zero_lem (ConvexMeasureFrameNs.card_prop_lem_16 N s s) h0]
  obtain ⟨polynomial_rings_le_of_mvpoly_poly_lem_152, h_step_hyp_34514⟩ := h_step_hyp_47216.resolve_left h0
  have hm : (μ.toNNReal : ℝ) = μ := Real.coe_toNNReal _ (by linarith)
  have hω : ((γ μ / μ.toNNReal : NNReal) : ℝ) * μ = γ μ := by
    rw [NNReal.coe_div, hm, div_mul_cancel₀ _ (by linarith)]
  have h1 : 2 ≤ (N.card : ℝ) * ((γ μ / μ.toNNReal : NNReal) : ℝ) := by
    rw [NNReal.coe_div, hm, mul_div_assoc', le_div_iff₀ (by linarith)]
    exact polynomial_rings_le_of_mvpoly_poly_lem_152
  have h2 : γ μ / μ.toNNReal ≤ 1 :=
    div_le_one_of_le₀ (by rw [← NNReal.coe_le_coe, hm]; exact h_step_hyp_34514) (by positivity)
  obtain ⟨hd, h_step_hyp_25648⟩ := card_lt_lem_54 N _ h1 h2
  obtain ⟨hgs, hgu⟩ := ConvexMeasureFrameNs.convex_measure_eq_zero_lem_616 N s s fun h => by rw [h_step_hyp_25648 h]; rfl
  have hle : zmodZmodDef_264 N (γ μ / μ.toNNReal) ≤ N.card * (γ μ / μ.toNNReal) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast]; linarith
  have hbase : ArtinGaloisStruct12 N (γ μ / μ.toNNReal) = 1 := by
    apply NNReal.eq
    rw [ArtinGaloisStruct12, NNReal.coe_div, NNReal.coe_sub hle, NNReal.coe_mul, NNReal.coe_natCast, hd,
      NNReal.coe_one, NNReal.coe_two]
    ring
  refine ⟨by simp [hom, hbase, h0], fun u hu => by simp [hom, hgu u hu], ?_⟩
  have h_le_hyp_13728 : μ.toNNReal ≤ N.card * γ μ := by
    rw [← NNReal.coe_le_coe]; push_cast; rw [hm]; linarith
  apply NNReal.eq
  rw [hom, hom, hbase, hgs, NNReal.coe_sub h_le_hyp_13728, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one, hd, hm]
  linear_combination (N.card : ℝ) * hω



namespace ConvexMeasureNs198
open _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198

variable {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M) {d d' : ArtinGaloisStruct14 p}
    (hd : LinearIndependent (ZMod p) ![d, d'])
  {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ)

include hd hγ

theorem convex_measure_eq_of_zmod_lem_48 (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → M.F)
    (hy : ∀ v ∈ N, B.ConvexMeasureNs1268 (y v)) (s) :
    zmodDef_6 p N (fun v => B.F γ (absZmodDef_44 p d d' v) ⊞₂ y v) s = zmodDef_6 p N (fun v => B.F γ (absZmodDef_44 p d d' v)) s
        ⊞₂ zmodDef_6 p N y s ∧
    tensorLiouvilleDef_126 (zmodDef_6 p N (fun v => B.F γ (absZmodDef_44 p d d' v)) s) (zmodDef_6 p N y s) = 0 := by
  obtain ⟨B', -, h_step_hyp_54034, matrixLinearDef_1242⟩ := ConvexMeasureFrameNs.core_arithmetic_mem_lem_204 B hd
  have hy' : ∀ v ∈ N, B'.ConvexMeasureNs1268 (y v) := fun v core_arithmetic_eq_lem_15176 => h_step_hyp_54034 _ (hy v core_arithmetic_eq_lem_15176)
  simp only [matrixLinearDef_1242 γ hγ]
  refine ⟨ConvexMeasureFrameNs.convex_measure_eq_lem_62 B' N s hy' hγ |>.trans ?_, ?_⟩
  · rw [ConvexMeasureFrameNs.convex_measure_eq_lem_5394 B' N s hγ]
  · rw [ConvexMeasureFrameNs.convex_measure_eq_lem_5394 B' N s hγ, CoreArithmeticNs3666.convex_measure_eq_lem_500]
    exact ConvexMeasureFrameNs.MatrixLinearNs364.convex_measure_eq_zero_lem_126 B' (ConvexMeasureFrameNs.convex_measure_eq_zero_lem_160 N s hγ)
      ((ConvexMeasureNs198.abs_ne_zero_lem_122 B').fib N y s hy')

theorem convex_measure_eq_of_zmod_lem_384 {γ' : ℝ → ℝ≥0} (hγ' : ConvexMeasureNs1140 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0)
    (N : Finset (OnePoint (ZMod p))) (s) :
    zmodDef_6 p N (fun v => B.F (γ + γ') (absZmodDef_44 p d d' v)) s =
      zmodDef_6 p N (fun v => B.F γ (absZmodDef_44 p d d' v)) s ⊞₂ zmodDef_6 p N
          (fun v => B.F γ' (absZmodDef_44 p d d' v)) s := by
  obtain ⟨B', -, -, matrixLinearDef_1242⟩ := ConvexMeasureFrameNs.core_arithmetic_mem_lem_204 B hd
  simp only [matrixLinearDef_1242 _ hγ, matrixLinearDef_1242 _ hγ', matrixLinearDef_1242 _ (hγ.add hγ')]
  rw [ConvexMeasureFrameNs.convex_measure_eq_lem_5394 B' N s hγ, ConvexMeasureFrameNs.convex_measure_eq_lem_5394 B' N s hγ',
    ConvexMeasureFrameNs.convex_measure_eq_lem_5394 B' N s (hγ.add hγ')]
  exact ConvexMeasureFrameNs.complex_analytic_eq_lem_464 B' N s hγ hγ' h0

theorem card_abs_ne_zero_of_zmod_lem (N : Finset (OnePoint (ZMod p)))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) {s t}
        (hst : s ≠ t) :
    zmodDef_6 p N (fun v => B.F γ (absZmodDef_44 p d d' v)) s =
      B.F (fun μ => N.card * γ μ - μ.toNNReal) (absZmodDef_44 p d d' s) ⊞₂
        B.F ({μ | γ μ ≠ 0}.indicator Real.toNNReal) (absZmodDef_44 p d d' t) := by
  obtain ⟨B', -, -, hB'⟩ := ConvexMeasureFrameNs.core_arithmetic_mem_lem_204 B hd
  have hw := fun μ (hμ : μ ∈ Set.Ico 1 (p : ℝ)) =>
    card_abs_ne_zero_lem_4 N s hμ.1 (h μ hμ)
  have abelianHeightsDef_556 := ConvexMeasureFrameNs.lin_indep_zmod_eq_lem_14 (p := p) hst
  have hbase := ConvexMeasureFrameNs.ConvexMeasureThreeNs.convex_measure_eq_lem_3674 (ConvexMeasureFrameNs.card_prop_lem_12 N) hγ
  have val_fld_2332 := fun u =>
    ConvexMeasureFrameNs.ConvexMeasureThreeNs.convex_measure_eq_lem_3674 (ConvexMeasureFrameNs.card_prop_lem_16 N s u) hγ
  have hk : ConvexMeasureNs1140 p fun μ => (N.card : ℝ≥0) * γ μ - μ.toNNReal :=
    (hγ.smul _).core_arithmetic_prop_lem_12 measurable_real_toNNReal
  have hi1 : ConvexMeasureNs1140 p ({μ | γ μ ≠ 0}.indicator Real.toNNReal) :=
    ConvexMeasureNs1140.polynomial_rings_eq_lem_6.convex_measure_prop_of_measurable_lem_4 ((measurableSet_singleton 0).preimage hγ.1).compl
  rw [show (fun v => B.F γ (absZmodDef_44 p d d' v)) = ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B' γ from funext (hB' γ hγ),
    ConvexMeasureFrameNs.convex_measure_eq_lem_5394 B' N s hγ, ConvexMeasureFrameNs.polynomial_rings_prop_of_mvpoly_poly_lem_412,
    ConvexMeasureFrameNs.MatrixLinearNs364.convex_measure_eq_lem_4650 B' (ConvexMeasureFrameNs.convex_measure_eq_zero_lem_160 N s hγ) hst
      fun u hus _ μ hμ => (hw μ hμ).2.1 u hus,
    hB' _ (hk) s, hB' _ (hi1) t]
  congr 1
  · refine ConvexMeasureFrameNs.convex_measure_eq_zero_lem_586 B' (hbase.add (val_fld_2332 s)) (hk)
      (abelianHeightsDef_556.ne_zero 0) ?_
    exact fun μ hμ => (hw μ hμ).2.2
  · refine ConvexMeasureFrameNs.convex_measure_eq_zero_lem_586 B' (hbase.add (val_fld_2332 t)) (hi1)
      (abelianHeightsDef_556.ne_zero 1) ?_
    intro μ hμ
    simp [(hw μ hμ).1, (hw μ hμ).2.1 t hst.symm]

end ConvexMeasureNs198

theorem integrable_lin_indep_eq_zero_of_zmod_lem (N : Finset (OnePoint (ZMod p))) : ∃ Q : ℝ → ℝ≥0 → ℝ, (∀ μ, Q μ 0 = 0) ∧
    (∀ γ, ConvexMeasureNs1140 p γ → ∀ m : Measure ℝ, IsFiniteMeasure m → m (Set.Ico 1 (p : ℝ))ᶜ = 0 →
      Integrable (fun μ => Q μ (γ μ)) m) ∧
    ∀ (M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (B : ConvexMeasureNs198 p M) (d d' : ArtinGaloisStruct14 p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ γ, ConvexMeasureNs1140 p γ → ∀ s, norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => B.F γ (absZmodDef_44 p d d' v)) s) ^ 2 = ∫ μ, Q μ
          (γ μ) ∂B.m := by
  refine ⟨fun μ τ => ConvexMeasureFrameNs.sumZmodZmodDef (ConvexMeasureFrameNs.hom (ConvexMeasureFrameNs.ArtinGaloisStruct12 N) (fun _ => τ) μ)
    (fun t => ConvexMeasureFrameNs.hom (ConvexMeasureFrameNs.abelian_heights_eq_lem_3072 N OnePoint.infty t) (fun _ => τ) μ), fun
        μ => ?_, ?_, ?_⟩
  · simp [sumZmodZmodDef, (card_prop_lem_12 N).abs_eq_zero_lem (γ := fun _ => 0) (μ := μ) rfl,
      fun t => (card_prop_lem_16 N OnePoint.infty t).abs_eq_zero_lem (γ := fun _ => 0) (μ := μ) rfl]
  · intro γ hγ m hm hm0
    exact ConvexMeasureFrameNs.MatrixLinearNs364.integrable_eq_lem (ConvexMeasureFrameNs.convex_measure_eq_zero_lem_160 N OnePoint.infty hγ) hm0
  · intro M B d d' hd γ hγ s
    obtain ⟨B', hm, -, matrixLinearDef_1242⟩ := ConvexMeasureFrameNs.core_arithmetic_mem_lem_204 B hd
    simp only [matrixLinearDef_1242 γ hγ]
    rw [ConvexMeasureFrameNs.convex_measure_eq_lem_5394 B' N s hγ, ConvexMeasureFrameNs.polynomial_rings_prop_of_mvpoly_poly_lem_412,
      ConvexMeasureFrameNs.MatrixLinearNs364.integral_eq_lem_198 B' (ConvexMeasureFrameNs.convex_measure_eq_zero_lem_160 N s hγ), hm]
    exact integral_congr_ae (ae_of_all _ fun μ => convex_measure_eq_of_zmod_lem_428 N s OnePoint.infty γ μ)

theorem measurable_zmod_eq_of_lin_indep_lem {η l : ℝ} (h : ConvexMeasureNs1122 p η l) : ∃ h_step_hyp_14298 h_step_hyp_30060 : ℝ → ℝ≥0, ConvexMeasureNs1140 p h_step_hyp_14298
    ∧ ConvexMeasureNs1140 p h_step_hyp_30060 ∧
    (∀ μ ∈ Set.Ico (1 : ℝ) p, h_step_hyp_30060 μ ≤ matrixLinearDef_20 η l ∧ h_step_hyp_14298 μ - matrixLinearDef_20 η l = IsSuppAbsLePred η l μ ∧
        (h_step_hyp_14298 μ + h_step_hyp_30060 μ : ℝ) = 3 * l) ∧
    ∀ (M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (B : ConvexMeasureNs198 p M) (d d' : ArtinGaloisStruct14 p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ S : Set ℝ, MeasurableSet S →
        zmodDef_6 p (zmodDef_28 p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (absZmodDef_44 p d d' v))
            (6 : ZMod p) =
          B.F (S.indicator h_step_hyp_14298) (absZmodDef_44 p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator h_step_hyp_30060)
              (absZmodDef_44 p d d' (2 : ZMod p)) := by
  have h_le_hyp_1826 := h.val_fld_5902
  have hb := ConvexMeasureFrameNs.card_prop_lem_12 (zmodDef_28 p)
  have hg := ConvexMeasureFrameNs.card_prop_lem_16 (zmodDef_28 p) (OnePoint.some 6)
  have hc := ConvexMeasureNs1140.const (p := p) l.toNNReal
  have h_le_hyp_4154 := (ConvexMeasureFrameNs.ConvexMeasureThreeNs.convex_measure_eq_lem_3674 hb hc).add
    (ConvexMeasureFrameNs.ConvexMeasureThreeNs.convex_measure_eq_lem_3674 (hg (OnePoint.some 6)) hc)
  have hp2 := (ConvexMeasureFrameNs.ConvexMeasureThreeNs.convex_measure_eq_lem_3674 hb hc).add
    (ConvexMeasureFrameNs.ConvexMeasureThreeNs.convex_measure_eq_lem_3674 (hg (OnePoint.some 2)) hc)
  refine ⟨_, _, h_le_hyp_4154, hp2, fun μ hμ => convex_measure_le_of_zmod_lem h hμ, ?_⟩
  intro M B d d' hd S hS
  obtain ⟨B', -, -, matrixLinearDef_1242⟩ := ConvexMeasureFrameNs.core_arithmetic_mem_lem_204 B hd
  have h_mem_hyp_1054 := hc.convex_measure_prop_of_measurable_lem_4 hS
  simp only [matrixLinearDef_1242 _ h_mem_hyp_1054, matrixLinearDef_1242 _ (h_le_hyp_4154.convex_measure_prop_of_measurable_lem_4 hS), matrixLinearDef_1242 _ (hp2.convex_measure_prop_of_measurable_lem_4 hS)]
  rw [ConvexMeasureFrameNs.convex_measure_eq_lem_5394 B' _ _ h_mem_hyp_1054, ConvexMeasureFrameNs.polynomial_rings_prop_of_mvpoly_poly_lem_412, ConvexMeasureFrameNs.MatrixLinearNs364.convex_measure_eq_lem_4650 B'
    (ConvexMeasureFrameNs.convex_measure_eq_zero_lem_160 _ _ h_mem_hyp_1054) (ConvexMeasureFrameNs.zmod_ne_lem_30 h_le_hyp_1826) fun u core_arithmetic_eq_lem_23628 h2 μ _ => by
      simp only [ConvexMeasureFrameNs.hom, ((ConvexMeasureFrameNs.zmod_eq_zero_lem_74 h_le_hyp_1826 _).2 u core_arithmetic_eq_lem_23628 h2), mul_zero]]
  simp only [ConvexMeasureFrameNs.ConvexMeasureThreeNs.zmod_lt_lem_18 hb, ConvexMeasureFrameNs.ConvexMeasureThreeNs.zmod_lt_lem_18 (hg _),
    Set.indicator_add']

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
