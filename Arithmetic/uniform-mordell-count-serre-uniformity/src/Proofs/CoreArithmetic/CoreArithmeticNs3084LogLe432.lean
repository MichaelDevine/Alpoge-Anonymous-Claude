module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticLePart3
public import Proofs.CoreArithmetic.CoreArithmeticNs3084AbsEventually12
public import Proofs.ConvexMeasure.CoreArithmeticNs3084ExpIntegralEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3084

section log_exp_le_of_norm_lem_12
variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {c : TensorLiouvilleTellNs A} (n : ℕ) {h : ℝ}

theorem log_le_lem_432 (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (tensorLiouvilleDef_32 (1 + h) c n).IsMatrixDetNeZeroPred8 F - (1 + h + 7 * c.sum_mem_of_ideal_lem_10) * Real.log (n + 1) -
      n * (mvpoly_poly_eq_lem_28 (1 + h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A) c).IsMatrixDetNeZeroPred8 F ≤
    (mvpoly_poly_eq_lem_28 1 ((tensorLiouvilleDef_144 c n 1 h).up (-(tensorLiouvilleDef_144 c n 1 h).wittSubspaceDef_534 F)) (TensorLiouvilleTellNs.polynomialRingsDef_20 A)).IsMatrixDetNeZeroPred8 F := by
  have h2 := log_card_le_lem_32 F c n zero_le_one hh hc
  have h3 := log_card_le_lem_132 F c n zero_le_one hh hc le_rfl
  rw [core_arithmetic_le_lem_6442, tensorLiouvilleDef_32]
  linarith

theorem log_le_lem_926 (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (mvpoly_poly_eq_lem_28 1 ((tensorLiouvilleDef_144 c n 1 h).up (-(tensorLiouvilleDef_144 c n 1 h).wittSubspaceDef_534 F)) (c.tensorLiouvilleDef_6 (h / (1 + h)))).IsMatrixDetNeZeroPred8 F ≤
      (n + h / (1 + h)) * (mvpoly_poly_eq_lem_28 (1 + h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A) c).IsMatrixDetNeZeroPred8 F +
      (mvpoly_poly_eq_lem_28 (1 + h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A) (c.tensorLiouvilleDef_6 0)).IsMatrixDetNeZeroPred8 F / (1 + h) - (tensorLiouvilleDef_32 (1 + h) c n).IsMatrixDetNeZeroPred8 F +
      (1 + 7 * (1 + h / (1 + h)) * c.sum_mem_of_ideal_lem_10) * Real.log (n + 1) := by
  have h1 := core_arithmetic_le_lem_3600 F 1 (core_arithmetic_ne_zero_lem_528 c n hc core_arithmetic_exists_lem_1190 1 (δ := 1) (h := h)) core_arithmetic_exists_lem_1190
    (core_arithmetic_ne_zero_lem_528 c n hc core_arithmetic_exists_lem_1190 0)
  have h3 := log_card_le_lem_132 F c n zero_le_one hh hc le_rfl
  have h4 := log_card_le_lem_186 F c n one_pos hh hc le_rfl
  rw [core_arithmetic_eq_zero_lem_150 F zero_le_one] at h1
  rw [core_arithmetic_le_lem_6442, tensorLiouvilleDef_32]
  have hl : 1 + h ≠ 0 := by positivity
  set P := (mvpoly_poly_eq_lem_28 (1 + h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A) c).IsMatrixDetNeZeroPred8 F
  set P₀ := (mvpoly_poly_eq_lem_28 (1 + h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A) (c.tensorLiouvilleDef_6 0)).IsMatrixDetNeZeroPred8 F
  set Λ := Real.log (Fintype.card A)
  set ν := Real.log (n + 1)
  have collect : h / (1 + h) * ((n + 1) * (P + (1 + h) * Λ) + 7 * c.sum_mem_of_ideal_lem_10 * ν) +
      1 / (1 + h) * (n * (P + (1 + h) * Λ) + (P₀ + (1 + h) * Λ)) =
      (n + h / (1 + h)) * P + P₀ / (1 + h) + (1 + h) * (n + 1) * Λ + 7 * (h / (1 + h)) * c.sum_mem_of_ideal_lem_10 * ν := by
    field_simp
    ring
  linarith
end log_exp_le_of_norm_lem_12

def coreArithmeticDef_432 (σ b : ℝ) (Ξ : ℕ) : ℝ := Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b

def abelian_heights_le_lem_14 (σ b : ℝ) (Ξ : ℕ) : ℕ := ⌊Real.exp (coreArithmeticDef_432 σ b Ξ) / Ξ⌋₊

theorem tendsto_eq_lem_526 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : Tendsto (coreArithmeticDef_432 σ b) atTop atTop := by
  have h1 : Tendsto (fun Ξ : ℕ => (Ξ : ℝ) * (σ ^ 2 / 2) + -b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  refine (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ h1).congr fun Ξ => ?_
  rw [coreArithmeticDef_432]
  ring

theorem tendsto_exp_eq_lem_8 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (fun Ξ => ((abelian_heights_le_lem_14 σ b Ξ : ℝ) + 1) / Real.exp (coreArithmeticDef_432 σ b Ξ)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_exp_atTop.comp (tendsto_eq_lem_526 hσ b)).inv_tendsto_atTop
  have h2 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).add h1
  rw [add_zero] at h2
  refine squeeze_zero (fun _ => by positivity) (fun Ξ => ?_) h2
  have h3 : (abelian_heights_le_lem_14 σ b Ξ : ℝ) ≤ Real.exp (coreArithmeticDef_432 σ b Ξ) / Ξ := Nat.floor_le (by positivity)
  rw [div_le_iff₀ (Real.exp_pos _)]
  simp only [Pi.inv_apply, Function.comp]
  rw [add_mul, inv_mul_cancel₀ (Real.exp_pos _).ne', inv_mul_eq_div]
  linarith

theorem log_le_lem_1534 (σ b : ℝ) {Ξ : ℕ} (h_step_hyp_60028 : 0 < Ξ) : coreArithmeticDef_432 σ b Ξ - Real.log Ξ ≤ Real.log (abelian_heights_le_lem_14 σ b Ξ + 1) := by
  have h := Real.log_le_log (by positivity) (Nat.lt_floor_add_one (Real.exp (coreArithmeticDef_432 σ b Ξ) / Ξ)).le
  rwa [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h

variable {F : Flat} {I : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} {b ε : ℝ}

abbrev coreArithmeticDef_2106 (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) (ε : ℝ) (Ξ j : ℕ) : TensorLiouvilleTellNs (CMFieldProperties I j) :=
  (tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 ((1 + ε) * Ξ)

theorem core_arithmetic_eq_lem_7860 (Ξ j : ℕ) : tensorLiouvilleDef_134 F I x b ε Ξ j = (tensorLiouvilleDef_144 (coreArithmeticDef_2106 I x ε Ξ j) (abelian_heights_le_lem_14 (combinatoricsGraphDef_620 I x) b Ξ) 1 ε).up
    (-(tensorLiouvilleDef_144 (coreArithmeticDef_2106 I x ε Ξ j) (abelian_heights_le_lem_14 (combinatoricsGraphDef_620 I x) b Ξ) 1 ε).wittSubspaceDef_534 F) := by
  rw [coreArithmeticDef_2106, mul_comm]
  rfl

theorem tendsto_log_eventually_lem_4 (hε : 0 ≤ ε) (Ξ : ℕ) : Tendsto (fun j => (coreArithmeticDef_2106 I x ε Ξ j).sum_mem_of_ideal_lem_10) polynomial_rings_prop_lem_16 (𝓝 0) :=
  (tendsto_eq_lem_196 I x (by positivity)).mono_left Nat.hyperfilter_le_atTop

variable (hF : F.WittSubspaceNs908) (hx : x.CombinatoricsGraphNs34) (hσ : 0 < combinatoricsGraphDef_620 I x) (core_arithmetic_eq_lem_15176 : TendstoTendstoExpStruct F I x) (hε : 0 < ε)
include hF hx hσ core_arithmetic_eq_lem_15176 hε

theorem log_eventually_lem_34 {ϑ : ℝ} (h0 : 0 < ϑ) (val_fld_2606 : ϑ < 1 - IsNormAbsLePred (combinatoricsGraphDef_620 I x) b) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (polynomial_rings_prop_lem_16 : Filter ℕ),
      (1 + ε) * (Real.log (abelian_heights_le_lem_14 (combinatoricsGraphDef_620 I x) b Ξ + 1) + abelian_heights_le_lem_14 (combinatoricsGraphDef_620 I x) b Ξ * (Ξ ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2) + Real.log ϑ) ≤
        (tensorLiouvilleDef_32 (1 + ε) (coreArithmeticDef_2106 I x ε Ξ j) (abelian_heights_le_lem_14 (combinatoricsGraphDef_620 I x) b Ξ)).IsMatrixDetNeZeroPred8 F := by
  have hl : 0 < 1 + ε := by positivity
  have log_height_le_lem_26 := tendsto_exp_eq_lem_8 hσ b
  have hlim := (tendsto_exp_eq_lem_6 (combinatoricsGraphDef_620 I x) b).sub log_height_le_lem_26
  rw [sub_zero] at hlim
  filter_upwards [hlim.eventually_const_lt val_fld_2606, log_height_le_lem_26.eventually_le_const one_pos] with Ξ h1 h2
  have hT := tendsto_eq_lem_300 hF hx core_arithmetic_eq_lem_15176 hl Ξ.cast_nonneg (-(Ξ * b))
  obtain ⟨N, hN, matrix_linear_eq_lem_5150⟩ := tendsto_exp_exists_lem F polynomial_rings_prop_lem_16 (abs_eventually_lem_12 I) hl (tendsto_log_eventually_lem_4 hε.le Ξ)
    (tendsto_exp_eq_lem_10 hF hx core_arithmetic_eq_lem_15176 hl Ξ.cast_nonneg) hT (abelian_heights_le_lem_14 (combinatoricsGraphDef_620 I x) b Ξ)
  have hQ : Real.exp (-(Ξ * b)) * Real.exp (Ξ ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2) = Real.exp (coreArithmeticDef_432 (combinatoricsGraphDef_620 I x) b Ξ) := by
    rw [← Real.exp_add, coreArithmeticDef_432, neg_add_eq_sub]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := tensor_liouville_le_lem_70 (ge_of_tendsto' hT fun _ => CoreArithmeticNs3752.exp_ne_zero_lem_4 F _ _) (Real.exp_pos _) (Real.exp_pos _)
    (by rwa [hQ, ← div_le_one (Real.exp_pos _)]) matrix_linear_eq_lem_5150
  rw [hQ] at polynomial_rings_le_of_mvpoly_poly_lem_152
  have hlt := (mul_lt_mul_of_pos_left h1 (by positivity)).trans_le polynomial_rings_le_of_mvpoly_poly_lem_152
  filter_upwards [hN.eventually_const_lt hlt] with j hj
  have coeff_ne_zero_of_val_lem : (tensorLiouvilleDef_32 (1 + ε) (coreArithmeticDef_2106 I x ε Ξ j) (abelian_heights_le_lem_14 (combinatoricsGraphDef_620 I x) b Ξ)).T ≠ 0 := fun h => by
    simp only [CoreArithmeticNs3752.ex, h, ite_true] at hj
    exact hj.not_ge (by positivity)
  rw [complex_analytic_eq_lem_660 F coeff_ne_zero_of_val_lem] at hj
  have diff_on_diff_exists_lem_8 := (Real.log_le_iff_le_exp (by positivity)).2 hj.le
  rwa [Real.log_mul (by positivity) h0.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_exp, le_div_iff₀' hl] at diff_on_diff_exists_lem_8

theorem core_arithmetic_eventually_of_log_lem {ϑ m : ℝ} (h0 : 0 < ϑ) (val_fld_2606 : ϑ < 1 - IsNormAbsLePred (combinatoricsGraphDef_620 I x) b) (hm : m < (1 + ε) * Real.log ϑ) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (polynomial_rings_prop_lem_16 : Filter ℕ), m ≤ (mvpoly_poly_eq_lem_28 1 (tensorLiouvilleDef_134 F I x b ε Ξ j) (TensorLiouvilleTellNs.polynomialRingsDef_20 _)).IsMatrixDetNeZeroPred8 F := by
  filter_upwards [log_eventually_lem_34 hF hx hσ core_arithmetic_eq_lem_15176 hε h0 val_fld_2606] with Ξ h_step_hyp_60028
  set n := abelian_heights_le_lem_14 (combinatoricsGraphDef_620 I x) b Ξ
  have hP := tendsto_eq_lem_506 hF hx core_arithmetic_eq_lem_15176 (s := 1 + ε) (by positivity) Ξ.cast_nonneg
  set K := Ξ ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2
  have hlim := (((((tendsto_log_eventually_lem_4 (I := I) (x := x) hε.le Ξ).const_mul 7).const_add (1 + ε)).mul_const
    (Real.log (n + 1))).const_sub ((1 + ε) * (Real.log (n + 1) + n * K + Real.log ϑ))).sub (hP.const_mul (n : ℝ))
  filter_upwards [h_step_hyp_60028, abs_eventually_lem_12 I, hlim.eventually_const_lt (u := m) (by linarith)] with j h1 h2 h3
  have h4 := log_le_lem_432 F n hε.le (c := coreArithmeticDef_2106 I x ε Ξ j) (core_arithmetic_exists_lem_554 x)
  rw [core_arithmetic_eq_lem_7860]
  linarith

theorem log_eventually_lem_22 : ∃ C : ℝ, ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (polynomial_rings_prop_lem_16 : Filter ℕ),
    (mvpoly_poly_eq_lem_28 1 (tensorLiouvilleDef_134 F I x b ε Ξ j) ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 (ε * Ξ))).IsMatrixDetNeZeroPred8 F ≤ ε * Ξ * b + ε * Real.log Ξ + C := by
  have hl : 0 < 1 + ε := by positivity
  obtain ⟨ϑ, h0, val_fld_2606⟩ := exists_between (sub_pos.2 (measurable_abs_le_lem_18 hσ b))
  refine ⟨1 - (1 + ε) * Real.log ϑ, ?_⟩
  filter_upwards [log_eventually_lem_34 hF hx hσ core_arithmetic_eq_lem_15176 hε h0 val_fld_2606, eventually_gt_atTop 0] with Ξ h_step_hyp_60028 hpos
  have hν := mul_le_mul_of_nonneg_left (log_le_lem_1534 (combinatoricsGraphDef_620 I x) b hpos) hε.le
  rw [coreArithmeticDef_432] at hν
  set n := abelian_heights_le_lem_14 (combinatoricsGraphDef_620 I x) b Ξ
  have hP := tendsto_eq_lem_506 hF hx core_arithmetic_eq_lem_15176 hl Ξ.cast_nonneg
  set K := Ξ ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2
  have hP₀ := tendsto_eq_lem_506 hF hx core_arithmetic_eq_lem_15176 hl le_rfl
  have hlim := (((hP.const_mul (n + ε / (1 + ε))).add (hP₀.div_const (1 + ε))).sub_const
    ((1 + ε) * (Real.log (n + 1) + n * K + Real.log ϑ))).add
    ((((tendsto_log_eventually_lem_4 (I := I) (x := x) hε.le Ξ).const_mul (7 * (1 + ε / (1 + ε)))).const_add 1).mul_const
      (Real.log (n + 1)))
  have hK : (n + ε / (1 + ε)) * ((1 + ε) * K) = (1 + ε) * (n * K) + ε * K := by field_simp
  filter_upwards [h_step_hyp_60028, abs_eventually_lem_12 I, hlim.eventually_lt_const
    (u := ε * Ξ * b + ε * Real.log Ξ + (1 - (1 + ε) * Real.log ϑ)) (by rw [hK]; simp; linarith)] with j h1 h2 h3
  have h4 := log_le_lem_926 F n hε.le (c := coreArithmeticDef_2106 I x ε Ξ j) (core_arithmetic_exists_lem_554 x)
  have h_eq_hyp_4822 : ε / (1 + ε) * ((1 + ε) * Ξ) = ε * Ξ := by field_simp
  rw [core_arithmetic_eq_lem_11424, core_arithmetic_eq_lem_11424, h_eq_hyp_4822, zero_mul] at h4
  rw [mul_zero] at h3
  rw [core_arithmetic_eq_lem_7860]
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3084
