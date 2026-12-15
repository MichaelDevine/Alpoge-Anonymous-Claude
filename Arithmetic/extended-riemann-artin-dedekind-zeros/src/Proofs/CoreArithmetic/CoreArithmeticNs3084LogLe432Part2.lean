module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticLePart5
public import Proofs.CoreArithmetic.CoreArithmeticNs3084AbsEventually12Part2
public import Proofs.ConvexMeasure.CoreArithmeticNs3084ExpIntegralEqPart2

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
  have h1 := log_card_le_lem_132 F c n zero_le_one hh hc le_rfl
  have h2 := log_card_le_lem_32 F c n zero_le_one hh hc
  rw [core_arithmetic_le_lem_6442, tensorLiouvilleDef_32]
  linarith

theorem log_le_lem_926 (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (mvpoly_poly_eq_lem_28 1 ((tensorLiouvilleDef_144 c n 1 h).up (-(tensorLiouvilleDef_144 c n 1 h).wittSubspaceDef_534 F)) (c.tensorLiouvilleDef_6 (h / (1 + h)))).IsMatrixDetNeZeroPred8 F ≤
      (n + h / (1 + h)) * (mvpoly_poly_eq_lem_28 (1 + h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A) c).IsMatrixDetNeZeroPred8 F +
      (mvpoly_poly_eq_lem_28 (1 + h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A) (c.tensorLiouvilleDef_6 0)).IsMatrixDetNeZeroPred8 F / (1 + h) - (tensorLiouvilleDef_32 (1 + h) c n).IsMatrixDetNeZeroPred8 F +
      (1 + 7 * (1 + h / (1 + h)) * c.sum_mem_of_ideal_lem_10) * Real.log (n + 1) := by
  have hp : ∃ ω, (TensorLiouvilleTellNs.polynomialRingsDef_20 A).T ω ≠ 0 :=
    ⟨Classical.arbitrary A, fun e => by
      have := congrFun e fun _ => Classical.arbitrary A
      simp [TensorLiouvilleTellNs.polynomialRingsDef_20] at this
      exact one_ne_zero this⟩
  have h1 := log_card_le_lem_132 F c n zero_le_one hh hc le_rfl
  have h2 := core_arithmetic_le_lem_3600 F 1 (core_arithmetic_ne_zero_lem_528 c n (δ := 1) (h := h) hc hp 1) hp
    (core_arithmetic_ne_zero_lem_528 c n hc hp 0)
  have h3 := log_card_le_lem_186 F c n one_pos hh hc le_rfl
  have e : 1 / (1 + h) = 1 - h / (1 + h) := by
    rw [eq_sub_iff_add_eq, ← add_div, div_self (by positivity)]
  have e2 := div_eq_mul_one_div ((mvpoly_poly_eq_lem_28 (1 + h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A) (c.tensorLiouvilleDef_6 0)).IsMatrixDetNeZeroPred8 F) (1 + h)
  rw [e] at h3 e2
  rw [core_arithmetic_eq_zero_lem_150 F zero_le_one] at h2
  rw [core_arithmetic_le_lem_6442, tensorLiouvilleDef_32]
  linarith
end log_exp_le_of_norm_lem_12

def coreArithmeticDef_432 (σ b : ℝ) (Ξ : ℕ) : ℝ := Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b

def abelian_heights_le_lem_14 (σ b : ℝ) (Ξ : ℕ) : ℕ := ⌊Real.exp (coreArithmeticDef_432 σ b Ξ) / Ξ⌋₊

theorem tendsto_eq_lem_526 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : Tendsto (coreArithmeticDef_432 σ b) atTop atTop := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  refine (h.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-b)
    (h.atTop_mul_const (by positivity : 0 < σ ^ 2 / 2)))).congr fun Ξ => ?_
  simp only [coreArithmeticDef_432]; ring

theorem tendsto_exp_eq_lem_8 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (fun Ξ => ((abelian_heights_le_lem_14 σ b Ξ : ℝ) + 1) / Real.exp (coreArithmeticDef_432 σ b Ξ)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun Ξ : ℕ => 1 / (Ξ : ℝ) + 1 / Real.exp (coreArithmeticDef_432 σ b Ξ)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.add
      (tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp (tendsto_eq_lem_526 hσ b)))
  refine squeeze_zero (fun _ => by positivity) (fun Ξ => ?_) h0
  have hq := Real.exp_pos (coreArithmeticDef_432 σ b Ξ)
  rw [add_div]
  refine add_le_add ((div_le_div_of_nonneg_right
    (Nat.floor_le (by positivity : 0 ≤ Real.exp (coreArithmeticDef_432 σ b Ξ) / Ξ)) hq.le).trans_eq ?_) le_rfl
  rw [div_right_comm, div_self hq.ne']

theorem log_le_lem_1534 (σ b : ℝ) {Ξ : ℕ} (h_step_hyp_60028 : 0 < Ξ) :
    coreArithmeticDef_432 σ b Ξ - Real.log Ξ ≤ Real.log (abelian_heights_le_lem_14 σ b Ξ + 1) := by
  have h_step_hyp_14858 : (0 : ℝ) < Ξ := Nat.cast_pos.2 h_step_hyp_60028
  rw [← Real.log_exp (coreArithmeticDef_432 σ b Ξ), ← Real.log_div (Real.exp_pos _).ne' h_step_hyp_14858.ne']
  exact Real.log_le_log (div_pos (Real.exp_pos _) h_step_hyp_14858) (Nat.lt_floor_add_one _).le

variable {F : Flat} {I : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} {b ε : ℝ}

abbrev coreArithmeticDef_2106 (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) (ε : ℝ) (Ξ j : ℕ) : TensorLiouvilleTellNs (CMFieldProperties I j) :=
  (tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 ((1 + ε) * Ξ)

theorem core_arithmetic_eq_lem_7860 (Ξ j : ℕ) :
    tensorLiouvilleDef_134 F I x b ε Ξ j = (tensorLiouvilleDef_144 (coreArithmeticDef_2106 I x ε Ξ j) (abelian_heights_le_lem_14 (combinatoricsGraphDef_620 I x) b Ξ) 1 ε).up
      (-(tensorLiouvilleDef_144 (coreArithmeticDef_2106 I x ε Ξ j) (abelian_heights_le_lem_14 (combinatoricsGraphDef_620 I x) b Ξ) 1 ε).wittSubspaceDef_534 F) := by
  rw [tensorLiouvilleDef_134, coreArithmeticDef_2106, mul_comm (1 + ε)]; rfl

theorem tendsto_log_eventually_lem_4 (hε : 0 ≤ ε) (Ξ : ℕ) :
    Tendsto (fun j => (coreArithmeticDef_2106 I x ε Ξ j).sum_mem_of_ideal_lem_10) polynomial_rings_prop_lem_16 (𝓝 0) :=
  (tendsto_eq_lem_196 I x (mul_nonneg (by linarith) (Nat.cast_nonneg Ξ))).mono_left
    Nat.hyperfilter_le_atTop

variable (hF : F.WittSubspaceNs908) (hx : x.CombinatoricsGraphNs34) (hσ : 0 < combinatoricsGraphDef_620 I x) (core_arithmetic_eq_lem_15176 : TendstoTendstoExpStruct F I x) (hε : 0 < ε)
include hF hx hσ core_arithmetic_eq_lem_15176 hε

theorem log_eventually_lem_34 {ϑ : ℝ} (h0 : 0 < ϑ) (val_fld_2606 : ϑ < 1 - IsNormAbsLePred (combinatoricsGraphDef_620 I x) b) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (polynomial_rings_prop_lem_16 : Filter ℕ),
      (1 + ε) * (Real.log (abelian_heights_le_lem_14 (combinatoricsGraphDef_620 I x) b Ξ + 1) +
        abelian_heights_le_lem_14 (combinatoricsGraphDef_620 I x) b Ξ * (Ξ ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2) + Real.log ϑ) ≤
        (tensorLiouvilleDef_32 (1 + ε) (coreArithmeticDef_2106 I x ε Ξ j) (abelian_heights_le_lem_14 (combinatoricsGraphDef_620 I x) b Ξ)).IsMatrixDetNeZeroPred8 F := by
  have hl : 0 < 1 + ε := by linarith
  have hd := tendsto_exp_eq_lem_8 hσ b
  filter_upwards [((tendsto_exp_eq_lem_6 _ b).sub hd).eventually_const_lt (by rwa [sub_zero]),
    hd.eventually_le_const one_pos] with Ξ h1 h2
  simp only [coreArithmeticDef_432] at h1 h2
  set ν := abelian_heights_le_lem_14 (combinatoricsGraphDef_620 I x) b Ξ
  set P := Real.exp (Ξ ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2)
  have hQ : Real.exp (-(Ξ * b)) * P = Real.exp (Ξ ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2 - Ξ * b) := by
    rw [← Real.exp_add]; ring_nf
  have h_ne_zero_hyp_604 := Real.exp_pos (Ξ ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2 - Ξ * b)
  have h_lt_hyp_468 : (0 : ℝ) ≤ (ν + 1) / Real.exp (Ξ ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2 - Ξ * b) := by positivity
  obtain ⟨N, hN, hex⟩ := tendsto_exp_exists_lem F polynomial_rings_prop_lem_16 (abs_eventually_lem_12 I) hl (tendsto_log_eventually_lem_4 hε.le Ξ)
    (tendsto_exp_eq_lem_10 hF hx core_arithmetic_eq_lem_15176 hl (Nat.cast_nonneg Ξ))
    (tendsto_eq_lem_300 hF hx core_arithmetic_eq_lem_15176 hl (Nat.cast_nonneg Ξ) (-(Ξ * b))) ν
  have hle := tensor_liouville_le_lem_70 (by linarith) (Real.exp_pos _) (Real.exp_pos _)
    (by rw [hQ]; rwa [div_le_one h_ne_zero_hyp_604] at h2) hex
  rw [hQ] at hle
  have hpos : 0 < ((ν : ℝ) + 1) * P ^ ν := by positivity
  filter_upwards [hN.eventually_const_lt ((mul_lt_mul_of_pos_left h1 hpos).trans_le hle)] with j hj
  have h_le_hyp_11646 := (mul_pos hpos h0).trans hj
  have hT : (tensorLiouvilleDef_32 (1 + ε) (coreArithmeticDef_2106 I x ε Ξ j) ν).T ≠ 0 := by
    intro e
    simp [CoreArithmeticNs3752.ex, e] at h_le_hyp_11646
  rw [complex_analytic_eq_lem_660 F hT] at hj
  have := (Real.log_lt_iff_lt_exp (mul_pos hpos h0)).2 hj
  rw [Real.log_mul hpos.ne' h0.ne', Real.log_mul (Nat.cast_add_one_ne_zero ν)
    (pow_ne_zero _ (Real.exp_pos _).ne'), Real.log_pow, Real.log_exp] at this
  exact ((lt_div_iff₀' hl).1 this).le

theorem core_arithmetic_eventually_of_log_lem {ϑ m : ℝ} (h0 : 0 < ϑ) (val_fld_2606 : ϑ < 1 - IsNormAbsLePred (combinatoricsGraphDef_620 I x) b)
    (hm : m < (1 + ε) * Real.log ϑ) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (polynomial_rings_prop_lem_16 : Filter ℕ),
      m ≤ (mvpoly_poly_eq_lem_28 1 (tensorLiouvilleDef_134 F I x b ε Ξ j) (TensorLiouvilleTellNs.polynomialRingsDef_20 _)).IsMatrixDetNeZeroPred8 F := by
  filter_upwards [log_eventually_lem_34 hF hx hσ core_arithmetic_eq_lem_15176 hε h0 val_fld_2606] with Ξ h_step_hyp_60028
  set ν := abelian_heights_le_lem_14 (combinatoricsGraphDef_620 I x) b Ξ
  have hr := tendsto_eq_lem_506 hF hx core_arithmetic_eq_lem_15176 (by linarith : 0 < 1 + ε) (Nat.cast_nonneg Ξ)
  have hg := ((tendsto_const_nhds (x := (1 + ε) * Real.log ϑ)).sub
    (((tendsto_log_eventually_lem_4 (I := I) (x := x) hε.le Ξ).const_mul 7).mul_const (Real.log (ν + 1)))).add
    (((tendsto_const_nhds (x := (1 + ε) * (Ξ ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2))).sub hr).const_mul (ν : ℝ))
  simp only [mul_zero, zero_mul, sub_zero, sub_self, add_zero] at hg
  filter_upwards [hg.eventually_const_lt hm, h_step_hyp_60028, abs_eventually_lem_12 I] with j h1 h2 h3
  have := log_le_lem_432 F ν (c := coreArithmeticDef_2106 I x ε Ξ j) hε.le (core_arithmetic_exists_lem_554 x)
  rw [← core_arithmetic_eq_lem_7860 Ξ j] at this
  linarith

theorem log_eventually_lem_22 : ∃ C : ℝ, ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (polynomial_rings_prop_lem_16 : Filter ℕ),
    (mvpoly_poly_eq_lem_28 1 (tensorLiouvilleDef_134 F I x b ε Ξ j) ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 (ε * Ξ))).IsMatrixDetNeZeroPred8 F ≤
      ε * Ξ * b + ε * Real.log Ξ + C := by
  have ht := measurable_abs_le_lem_18 hσ b
  obtain ⟨ϑ, h0, val_fld_2606⟩ : ∃ ϑ, 0 < ϑ ∧ ϑ < 1 - IsNormAbsLePred (combinatoricsGraphDef_620 I x) b :=
    ⟨(1 - IsNormAbsLePred (combinatoricsGraphDef_620 I x) b) / 2, by linarith, by linarith⟩
  refine ⟨1 - (1 + ε) * Real.log ϑ, ?_⟩
  filter_upwards [log_eventually_lem_34 hF hx hσ core_arithmetic_eq_lem_15176 hε h0 val_fld_2606, eventually_gt_atTop 0] with Ξ h_step_hyp_60028 h_analytic_order_hyp
  have diff_on_diff_exists_lem_8 := log_le_lem_1534 (combinatoricsGraphDef_620 I x) b h_analytic_order_hyp
  rw [coreArithmeticDef_432] at diff_on_diff_exists_lem_8
  have hε' := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hε.le
  set ν := abelian_heights_le_lem_14 (combinatoricsGraphDef_620 I x) b Ξ
  have hl : 0 < 1 + ε := by linarith
  have h := (((tendsto_eq_lem_506 hF hx core_arithmetic_eq_lem_15176 hl (Nat.cast_nonneg Ξ)).const_mul (ν + ε / (1 + ε))).add
    ((tendsto_eq_lem_506 hF hx core_arithmetic_eq_lem_15176 hl le_rfl).div_const (1 + ε))).add
    (((tendsto_log_eventually_lem_4 (I := I) (x := x) hε.le Ξ).const_mul (7 * (1 + ε / (1 + ε)))).mul_const
      (Real.log (ν + 1)))
  simp at h
  have hK : ε / (1 + ε) * (1 + ε) * (Ξ ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2) =
      ε * (Ξ ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2) := by
    rw [div_mul_cancel₀ ε hl.ne']
  filter_upwards [h.eventually_lt_const (u := ε * Ξ * b + ε * Real.log Ξ +
    (1 - (1 + ε) * Real.log ϑ) + (1 + ε) * (Real.log (ν + 1) + ν * (Ξ ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2) +
    Real.log ϑ) - Real.log (ν + 1)) (by linarith), h_step_hyp_60028, abs_eventually_lem_12 I] with j h1 h2 h3
  have hk := log_le_lem_926 F ν (c := coreArithmeticDef_2106 I x ε Ξ j) hε.le (core_arithmetic_exists_lem_554 x)
  have e : (coreArithmeticDef_2106 I x ε Ξ j).tensorLiouvilleDef_6 (ε / (1 + ε)) = (tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 (ε * Ξ) := by
    rw [core_arithmetic_eq_lem_11424]; congr 1; field_simp
  rw [← core_arithmetic_eq_lem_7860 Ξ j, e, core_arithmetic_eq_lem_11424, zero_mul] at hk
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3084
