module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticLePart5
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiTensorLiouvilleSubsetPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3084LogLe432Part2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open CoreArithmeticNs3084

variable {F : Flat} {I : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} {b ε δ : ℝ}

private theorem core_arithmetic_exists_lem_494 (hF : F.WittSubspaceNs908) (hδ : 0 ≤ δ) (Ξ j : ℕ) :
    ((tensorLiouvilleDef_134 F I x b ε Ξ j).tensorLiouvilleDef_6 δ).wittSubspaceDef_534 F = 0 := by
  rw [core_arithmetic_eq_lem_6632 F hF hδ, core_arithmetic_eq_lem_7860, exp_ne_zero_lem_14]; ring

private theorem core_arithmetic_ne_zero_lem_736 (F : Flat) (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) (b ε δ : ℝ)
    (Ξ j : ℕ) [Nonempty (CMFieldProperties I j)] {u : TensorLiouvilleTellNs (CMFieldProperties I j)} (hu : ∃ ω, u.T ω ≠ 0)
    (s : ℝ) :
    (mvpoly_poly_eq_lem_28 s ((tensorLiouvilleDef_134 F I x b ε Ξ j).tensorLiouvilleDef_6 δ) u).T ≠ 0 :=
  core_arithmetic_ne_zero_lem_528 ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 (Ξ * (1 + ε))) _ (δ := 1) (h := ε) (core_arithmetic_exists_lem_554 x) hu s

private theorem core_arithmetic_le_lem_5594 (hF : F.WittSubspaceNs908) (hδ : 0 ≤ δ) (b ε : ℝ) (Ξ : ℕ) {j : ℕ}
    [Nonempty (CMFieldProperties I j)] (s a : ℝ) :
    (mvpoly_poly_eq_lem_28 s ((tensorLiouvilleDef_134 F I x b ε Ξ j).tensorLiouvilleDef_6 δ) ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 a)).IsMatrixDetNeZeroPred8 F ≤
      (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.polynomialRingsDef_20 _) ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 a)).IsMatrixDetNeZeroPred8 F := by
  have hu : ∃ ω, ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 a).T ω ≠ 0 := core_arithmetic_exists_lem_554 x
  have h := core_arithmetic_le_lem_3600 F s (core_arithmetic_ne_zero_lem_736 F I x b ε δ Ξ j hu s) hu
    (core_arithmetic_ne_zero_lem_736 F I x b ε δ Ξ j core_arithmetic_exists_lem_1190 0)
  rwa [core_arithmetic_exists_lem_494 hF hδ, add_zero] at h

theorem core_arithmetic_eq_zero_lem_158 (hF : F.WittSubspaceNs908) (hδ : 0 ≤ δ) (Ξ : ℕ) {j : ℕ} (hj : #I ≤ j) :
    ((tensorLiouvilleDef_134 F I x b ε Ξ j).tensorLiouvilleDef_6 δ).wittSubspaceDef_534 F = 0 := core_arithmetic_exists_lem_494 hF hδ Ξ j

theorem core_arithmetic_eventually_lem_90 (hε : 0 ≤ ε) (Ξ : ℕ) :
    ∀ᶠ j in atTop, (tensorLiouvilleDef_134 F I x b ε Ξ j).sum_mem_of_ideal_lem_10 ≤ 2 + ε := by
  filter_upwards [(tendsto_eq_lem_196 I x (a := Ξ * (1 + ε)) (by positivity)).eventually_lt_const
    one_pos, eventually_ge_atTop #I] with j hj hI
  have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hI
  exact (core_arithmetic_le_lem_5738 _ _ zero_le_one hε).trans (by linarith)

private theorem core_arithmetic_le_lem_3568 (hF : F.WittSubspaceNs908) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {Ξ j : ℕ}
    [Nonempty (CMFieldProperties I j)] :
    (mvpoly_poly_eq_lem_28 1 (tensorLiouvilleDef_134 F I x b ε Ξ j) (TensorLiouvilleTellNs.polynomialRingsDef_20 _)).IsMatrixDetNeZeroPred8 F ≤
      (mvpoly_poly_eq_lem_28 1 ((tensorLiouvilleDef_134 F I x b ε Ξ j).tensorLiouvilleDef_6 δ) (TensorLiouvilleTellNs.polynomialRingsDef_20 _)).IsMatrixDetNeZeroPred8 F := by
  have hc := core_arithmetic_le_lem_5864 F (core_arithmetic_ne_zero_lem_736 F I x b ε δ Ξ j core_arithmetic_exists_lem_1190 0) 0 1 1 1
    ⟨hδ.1.le, hδ.2⟩
  have hs := core_arithmetic_eq_lem_12396 F hF 1 hδ.1.le (tensorLiouvilleDef_134 F I x b ε Ξ j) (TensorLiouvilleTellNs.polynomialRingsDef_20 _)
  have h0 := core_arithmetic_exists_lem_494 (F := F) (I := I) (x := x) (b := b) (ε := ε) hF hδ.1.le Ξ j
  simp only [TensorLiouvilleTellNs.wittSubspaceDef_534, core_arithmetic_eq_zero_lem_710, mul_one, mul_zero, zero_add, sub_mul, one_mul,
    sub_add_cancel] at hc hs h0
  nlinarith [hδ.1]

theorem core_arithmetic_eventually_lem_86 (hF : F.WittSubspaceNs908) (hx : CombinatoricsGraphNs406 I x) (hσ : 0 < combinatoricsGraphDef_620 I x) (core_arithmetic_eq_lem_15176 : TendstoTendstoExpStruct F I x)
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {p : ℝ}
    (hp : p < (1 - IsNormAbsLePred (combinatoricsGraphDef_620 I x) b) ^ (1 + ε)) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (polynomial_rings_prop_lem_16 : Filter ℕ),
      p ≤ (mvpoly_poly_eq_lem_28 1 ((tensorLiouvilleDef_134 F I x b ε Ξ j).tensorLiouvilleDef_6 δ) (TensorLiouvilleTellNs.polynomialRingsDef_20 _)).ex F 1 := by
  rcases le_or_gt p 0 with hp0 | hp0
  · exact .of_forall fun Ξ => .of_forall fun j => hp0.trans (CoreArithmeticNs3752.exp_ne_zero_lem_4 _ _ _)
  have hq : 0 < 1 - IsNormAbsLePred (combinatoricsGraphDef_620 I x) b := sub_pos.2 (measurable_abs_le_lem_18 hσ b)
  have hl : Real.log p / (1 + ε) < Real.log (1 - IsNormAbsLePred (combinatoricsGraphDef_620 I x) b) := by
    rw [div_lt_iff₀ (by linarith), mul_comm, ← Real.log_rpow hq]
    exact Real.log_lt_log hp0 hp
  obtain ⟨t, core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624⟩ := exists_between hl
  rw [div_lt_iff₀ (by linarith)] at core_arithmetic_eq_lem_1284
  filter_upwards [core_arithmetic_eventually_of_log_lem hF hx.1.1 hσ core_arithmetic_eq_lem_15176 hε (Real.exp_pos t)
    ((Real.lt_log_iff_exp_lt hq).1 polynomial_rings_eq_lem_2624) (m := Real.log p) (by rw [Real.log_exp]; linarith)]
    with Ξ h_step_hyp_60028
  filter_upwards [h_step_hyp_60028, abs_eventually_lem_12 I] with j hj coeff_ne_zero_of_val_lem
  rw [complex_analytic_eq_lem_660 F (core_arithmetic_ne_zero_lem_736 F I x b ε δ Ξ j core_arithmetic_exists_lem_1190 1), div_one, ← Real.exp_log hp0]
  exact Real.exp_le_exp.2 (hj.trans (core_arithmetic_le_lem_3568 hF hδ))

private theorem core_arithmetic_eventually_lem_110 (hF : F.WittSubspaceNs908) (hx : x.CombinatoricsGraphNs34) (hσ : 0 < combinatoricsGraphDef_620 I x) (core_arithmetic_eq_lem_15176 : TendstoTendstoExpStruct F I x)
    (hε : 0 < ε) (hδ : 0 < δ) {y m : ℝ} (hy0 : 0 ≤ y) (hm : y * b < m) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (polynomial_rings_prop_lem_16 : Filter ℕ),
      (mvpoly_poly_eq_lem_28 δ ((tensorLiouvilleDef_134 F I x b ε Ξ j).tensorLiouvilleDef_6 δ) ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 y)).IsMatrixDetNeZeroPred8 F ≤ m := by
  obtain ⟨C, hC⟩ := log_eventually_lem_22 (b := b) hF hx hσ core_arithmetic_eq_lem_15176 hε
  set η := (m - y * b) / 2 with hη
  have h_lt_hyp_1032 : 0 < η := by linarith
  have hg :
      Tendsto (fun Ξ : ℕ => y * (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹)) atTop (𝓝 0) :=
    by
    have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa using (h1.add (tendsto_inv_atTop_nhds_zero_nat.const_mul (C / ε))).const_mul y
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := (tendsto_eq_lem_506 (I := I) hF hx core_arithmetic_eq_lem_15176 hδ le_rfl).eventually
    (gt_mem_nhds (show δ * ((0 : ℝ) ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2) < η by simpa using h_lt_hyp_1032))
  filter_upwards [hC, hg.eventually_lt_const h_lt_hyp_1032, eventually_ge_atTop ⌈y / (δ * ε)⌉₊,
    eventually_gt_atTop 0] with Ξ h_step_hyp_60028 h_step_hyp_52938 h_step_hyp_11894 h_analytic_order_hyp
  filter_upwards [h_step_hyp_60028, polynomial_rings_le_of_mvpoly_poly_lem_152, abs_eventually_lem_12 I] with j hj hl coeff_ne_zero_of_val_lem
  have hD : 0 < δ * (ε * Ξ) := by positivity
  set θ := y / (δ * (ε * Ξ))
  have h_le_hyp_10488 : θ ≤ 1 := by
    rw [div_le_one hD, ← mul_assoc]
    exact (div_le_iff₀' (by positivity)).1 (Nat.ceil_le.1 h_step_hyp_11894)
  have h_ne_zero_hyp_2022 : 0 ≤ θ := by positivity
  have hc := core_arithmetic_le_lem_5864 F (core_arithmetic_ne_zero_lem_736 F I x b ε δ Ξ j (core_arithmetic_exists_lem_554 x) 0) δ δ 0
    (δ * (ε * Ξ)) ⟨h_ne_zero_hyp_2022, h_le_hyp_10488⟩
  rw [show (1 - θ) * δ + θ * δ = δ by ring, show (1 - θ) * 0 + θ * (δ * (ε * Ξ)) = y by
    rw [mul_zero, zero_add]; exact div_mul_cancel₀ y hD.ne'] at hc
  have hs := core_arithmetic_eq_lem_12396 F hF 1 hδ.le (tensorLiouvilleDef_134 F I x b ε Ξ j) ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 (ε * Ξ))
  rw [mul_one, core_arithmetic_eq_lem_11424] at hs
  have h0 : _ ≤ η := (core_arithmetic_le_lem_5594 hF hδ.le b ε Ξ δ 0).trans (by simpa using hl.le)
  have hk : θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) =
      y * b + y * (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹) := by
    simp only [θ]; field_simp; ring
  rw [hs] at hc
  have h2 := mul_nonneg h_ne_zero_hyp_2022 h_lt_hyp_1032.le
  calc _ ≤ _ := hc
    _ ≤ (1 - θ) * η + θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 h_le_hyp_10488))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hδ.le) h_ne_zero_hyp_2022)
    _ ≤ m := by rw [hk]; linarith

theorem core_arithmetic_eventually_of_exp_lem (hF : F.WittSubspaceNs908) (hx : CombinatoricsGraphNs406 I x) (hσ : 0 < combinatoricsGraphDef_620 I x) (core_arithmetic_eq_lem_15176 : TendstoTendstoExpStruct F I x)
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {y : ℝ} (hy0 : 0 ≤ y) {p : ℝ}
    (hp : Real.exp (y * b) < p) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (polynomial_rings_prop_lem_16 : Filter ℕ),
      (mvpoly_poly_eq_lem_28 1 ((tensorLiouvilleDef_134 F I x b ε Ξ j).tensorLiouvilleDef_6 δ) (tensorLiouvilleDef_174 I j (IsCombinatoricsGraphLePred62 x y))).ex F 1 ≤ p := by
  have hp0 : 0 < p := (Real.exp_pos _).trans hp
  obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508⟩ := exists_between ((Real.lt_log_iff_exp_lt hp0).2 hp)
  set K := y ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / (2 * δ) + 1
  have h0 : (1 - (0 : ℝ)) * m + 0 * K < Real.log p := by simpa using matrix_linear_eq_zero_lem_508
  have hf : Continuous fun θ : ℝ => (1 - θ) * m + θ * K := by fun_prop
  obtain ⟨θ, h_step_hyp_9248, hθ⟩ := (hf.tendsto 0 |>.eventually (gt_mem_nhds h0) |>.filter_mono
    nhdsWithin_le_nhds |>.and (Ioc_mem_nhdsGT one_pos)).exists
  set S := δ + (1 - δ) / θ
  have hS : δ ≤ S := le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hδ.2) hθ.1.le)
  have hS0 : 0 < S := hδ.1.trans_le hS
  have hSK : S * ((y / S) ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2) < K := by
    rw [show S * ((y / S) ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2) = y ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / (2 * S) by
      field_simp]
    exact (div_le_div_of_nonneg_left (by positivity) (by linarith [hδ.1]) (by linarith)).trans_lt
      (lt_add_one _)
  filter_upwards [core_arithmetic_eventually_lem_110 hF hx.1.1 hσ core_arithmetic_eq_lem_15176 hε hδ.1 hy0 hm1] with Ξ h_step_hyp_60028
  filter_upwards [h_step_hyp_60028, (tendsto_eq_lem_506 hF hx.1.1 core_arithmetic_eq_lem_15176 hS0 (div_nonneg hy0 hS0.le)).eventually
    (gt_mem_nhds hSK), abs_eventually_lem_12 I] with j hj hK coeff_ne_zero_of_val_lem
  rw [show S * (y / S) = y by field_simp] at hK
  have hc := core_arithmetic_le_lem_5864 F (core_arithmetic_ne_zero_lem_736 F I x b ε δ Ξ j (core_arithmetic_exists_lem_554 x) 0) δ S y y
    ⟨hθ.1.le, hθ.2⟩
  have h_mem_hyp_2630 : θ * ((1 - δ) / θ) = 1 - δ := mul_div_cancel₀ _ hθ.1.ne'
  rw [show (1 - θ) * δ + θ * S = 1 by simp only [S]; linear_combination h_mem_hyp_2630,
    show (1 - θ) * y + θ * y = y by ring] at hc
  have hr : _ ≤ K := (core_arithmetic_le_lem_5594 hF hδ.1.le b ε Ξ S y).trans hK.le
  refine (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (matrix_eq_lem_876 (TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _) (abs_eq_lem_1264 hx.1.1 hy0).1) one_pos).trans ?_
  rw [complex_analytic_eq_lem_660 F (core_arithmetic_ne_zero_lem_736 F I x b ε δ Ξ j (u := (tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 y) (core_arithmetic_exists_lem_554 x) 1), div_one,
    ← Real.exp_log hp0]
  exact Real.exp_le_exp.2 (hc.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hj (sub_nonneg.2 hθ.2))
    (mul_le_mul_of_nonneg_left hr hθ.1.le)).trans h_step_hyp_9248.le))

end PlacedTensorLiouville.LiouvilleMeasureExtraction
