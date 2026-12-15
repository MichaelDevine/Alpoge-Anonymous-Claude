module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticLePart3
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiTensorLiouvilleSubset
import Proofs.CoreArithmetic.CoreArithmeticNs3084LogLe432

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open CoreArithmeticNs3084

variable {F : Flat} {I : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} {b ε δ : ℝ}

private theorem core_arithmetic_exists_lem_494 (hF : F.WittSubspaceNs908) (hδ : 0 ≤ δ) (Ξ j : ℕ) : ((tensorLiouvilleDef_134 F I x b ε Ξ j).tensorLiouvilleDef_6 δ).wittSubspaceDef_534 F = 0 := by
  rw [core_arithmetic_eq_lem_6632 F hF hδ, core_arithmetic_eq_lem_7860, exp_ne_zero_lem_14, add_neg_cancel, mul_zero]

private theorem core_arithmetic_ne_zero_lem_736 {Ξ j : ℕ} [Nonempty (CMFieldProperties I j)] {u : TensorLiouvilleTellNs (CMFieldProperties I j)} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (mvpoly_poly_eq_lem_28 s ((tensorLiouvilleDef_134 F I x b ε Ξ j).tensorLiouvilleDef_6 δ) u).T ≠ 0 := by
  have h := core_arithmetic_ne_zero_lem_528 (coreArithmeticDef_2106 I x ε Ξ j) (abelian_heights_le_lem_14 (combinatoricsGraphDef_620 I x) b Ξ) (δ := 1) (h := ε) (core_arithmetic_exists_lem_554 x) hu s
  rw [core_arithmetic_eq_lem_7860]
  exact h

private theorem core_arithmetic_le_lem_5594 (hF : F.WittSubspaceNs908) (hδ : 0 ≤ δ) {Ξ j : ℕ} [Nonempty (CMFieldProperties I j)] (s a : ℝ) :
    (mvpoly_poly_eq_lem_28 s ((tensorLiouvilleDef_134 F I x b ε Ξ j).tensorLiouvilleDef_6 δ) ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 a)).IsMatrixDetNeZeroPred8 F ≤
      (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.polynomialRingsDef_20 _) ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 a)).IsMatrixDetNeZeroPred8 F := by
  have h := core_arithmetic_le_lem_3600 F s (τ := (tensorLiouvilleDef_134 F I x b ε Ξ j).tensorLiouvilleDef_6 δ) (u := (tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 a)
    (core_arithmetic_ne_zero_lem_736 (core_arithmetic_exists_lem_554 x) s) (core_arithmetic_exists_lem_554 x) (core_arithmetic_ne_zero_lem_736 core_arithmetic_exists_lem_1190 0)
  rwa [core_arithmetic_exists_lem_494 hF hδ, add_zero] at h

theorem core_arithmetic_eq_zero_lem_158 (hF : F.WittSubspaceNs908) (hδ : 0 ≤ δ) (Ξ : ℕ) {j : ℕ} (hj : #I ≤ j) :
    ((tensorLiouvilleDef_134 F I x b ε Ξ j).tensorLiouvilleDef_6 δ).wittSubspaceDef_534 F = 0 := core_arithmetic_exists_lem_494 hF hδ Ξ j

theorem core_arithmetic_eventually_lem_90 (hε : 0 ≤ ε) (Ξ : ℕ) : ∀ᶠ j in atTop, (tensorLiouvilleDef_134 F I x b ε Ξ j).sum_mem_of_ideal_lem_10 ≤ 2 + ε := by
  filter_upwards [(tendsto_eq_lem_196 I x (a := (1 + ε) * Ξ) (by positivity)).eventually_le_const one_pos,
    eventually_ge_atTop #I] with j h1 h2
  have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem h2
  have h3 := core_arithmetic_le_lem_5738 (coreArithmeticDef_2106 I x ε Ξ j) (abelian_heights_le_lem_14 (combinatoricsGraphDef_620 I x) b Ξ) zero_le_one hε
  rw [core_arithmetic_eq_lem_7860]
  exact h3.trans (by linarith)

private theorem core_arithmetic_le_lem_3568 (hF : F.WittSubspaceNs908) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {Ξ j : ℕ} [Nonempty (CMFieldProperties I j)] :
    (mvpoly_poly_eq_lem_28 1 (tensorLiouvilleDef_134 F I x b ε Ξ j) (TensorLiouvilleTellNs.polynomialRingsDef_20 _)).IsMatrixDetNeZeroPred8 F ≤
      (mvpoly_poly_eq_lem_28 1 ((tensorLiouvilleDef_134 F I x b ε Ξ j).tensorLiouvilleDef_6 δ) (TensorLiouvilleTellNs.polynomialRingsDef_20 _)).IsMatrixDetNeZeroPred8 F := by
  have conv := core_arithmetic_le_lem_5864 F (core_arithmetic_ne_zero_lem_736 (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (core_arithmetic_exists_lem_1190 (A := CMFieldProperties I j)) 0) 0 1 δ δ ⟨hδ.1.le, hδ.2⟩
  have sc := core_arithmetic_eq_lem_12396 F hF 1 hδ.1.le (tensorLiouvilleDef_134 F I x b ε Ξ j) (TensorLiouvilleTellNs.polynomialRingsDef_20 _)
  have h0 : (mvpoly_poly_eq_lem_28 0 ((tensorLiouvilleDef_134 F I x b ε Ξ j).tensorLiouvilleDef_6 δ) (TensorLiouvilleTellNs.polynomialRingsDef_20 _)).IsMatrixDetNeZeroPred8 F = 0 := core_arithmetic_exists_lem_494 hF hδ.1.le Ξ j
  simp only [core_arithmetic_eq_zero_lem_710, mul_zero, zero_add] at conv sc
  rw [sc, h0, mul_zero, zero_add] at conv
  exact le_of_mul_le_mul_left conv hδ.1

theorem core_arithmetic_eventually_lem_86 (hF : F.WittSubspaceNs908) (hx : CombinatoricsGraphNs406 I x) (hσ : 0 < combinatoricsGraphDef_620 I x) (core_arithmetic_eq_lem_15176 : TendstoTendstoExpStruct F I x) (hε : 0 < ε)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {p : ℝ} (hp : p < (1 - IsNormAbsLePred (combinatoricsGraphDef_620 I x) b) ^ (1 + ε)) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (polynomial_rings_prop_lem_16 : Filter ℕ), p ≤ (mvpoly_poly_eq_lem_28 1 ((tensorLiouvilleDef_134 F I x b ε Ξ j).tensorLiouvilleDef_6 δ) (TensorLiouvilleTellNs.polynomialRingsDef_20 _)).ex F 1 := by
  rcases le_or_gt p 0 with hp0 | hp0
  · exact .of_forall fun _ => .of_forall fun _ => hp0.trans (CoreArithmeticNs3752.exp_ne_zero_lem_4 F _ _)
  have hl : 0 < 1 + ε := by positivity
  have hΦ := sub_pos.2 (measurable_abs_le_lem_18 hσ b)
  have diff_on_diff_exists_lem_8 : Real.log p / (1 + ε) < Real.log (1 - IsNormAbsLePred (combinatoricsGraphDef_620 I x) b) := by
    rw [div_lt_iff₀' hl, ← Real.log_rpow hΦ]
    exact Real.log_lt_log hp0 hp
  obtain ⟨t, core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624⟩ := exists_between diff_on_diff_exists_lem_8
  have hm : Real.log p < (1 + ε) * Real.log (Real.exp t) := by rwa [Real.log_exp, ← div_lt_iff₀' hl]
  filter_upwards [core_arithmetic_eventually_of_log_lem hF hx.1.1 hσ core_arithmetic_eq_lem_15176 hε (Real.exp_pos t) ((Real.lt_log_iff_exp_lt hΦ).1 polynomial_rings_eq_lem_2624) hm] with Ξ h_step_hyp_60028
  filter_upwards [h_step_hyp_60028, abs_eventually_lem_12 I] with j h1 h2
  rw [complex_analytic_eq_lem_660 F (core_arithmetic_ne_zero_lem_736 core_arithmetic_exists_lem_1190 1), div_one, ← Real.log_le_iff_le_exp hp0]
  exact h1.trans (core_arithmetic_le_lem_3568 hF hδ)

private theorem core_arithmetic_eventually_lem_110 (hF : F.WittSubspaceNs908) (hx : x.CombinatoricsGraphNs34) (hσ : 0 < combinatoricsGraphDef_620 I x) (core_arithmetic_eq_lem_15176 : TendstoTendstoExpStruct F I x) (hε : 0 < ε)
    (hδ : 0 < δ) {y m : ℝ} (hy0 : 0 ≤ y) (hm : y * b < m) : ∀ᶠ Ξ in atTop, ∀ᶠ j in (polynomial_rings_prop_lem_16 : Filter ℕ),
      (mvpoly_poly_eq_lem_28 δ ((tensorLiouvilleDef_134 F I x b ε Ξ j).tensorLiouvilleDef_6 δ) ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 y)).IsMatrixDetNeZeroPred8 F ≤ m := by
  obtain ⟨C, hC⟩ := log_eventually_lem_22 (b := b) hF hx hσ core_arithmetic_eq_lem_15176 hε
  have hinv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have diff_on_diff_exists_lem_8 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h_step_hyp_49996 := (((diff_on_diff_exists_lem_8.add (hinv.const_mul (C / ε))).const_add b).const_mul y).eventually_lt_const
    (u := m) (by simpa using hm)
  have h_eq_hyp_6070 := (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hδ hε)).eventually_ge_atTop y
  filter_upwards [hC, h_step_hyp_49996, h_eq_hyp_6070, eventually_gt_atTop 0] with Ξ h1 h2 h3 h4
  have hpos : 0 < δ * ε * Ξ := by positivity
  set θ := y / (δ * ε * Ξ) with hθ
  have h_le_hyp_10488 : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hpos).2 h3⟩
  have hlim := ((tendsto_eq_lem_506 hF hx core_arithmetic_eq_lem_15176 hδ le_rfl).const_mul (1 - θ)).add_const
    (θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)))
  have zmodDef_48 : θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) = y * (b + (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹)) := by
    rw [hθ]
    field_simp
    ring
  filter_upwards [h1, abs_eventually_lem_12 I, hlim.eventually_lt_const (u := m) (by simpa [zmodDef_48] using h2)]
    with j h5 core_arithmetic_eq_lem_23628 h7
  have conv := core_arithmetic_le_lem_5864 F (core_arithmetic_ne_zero_lem_736 (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (core_arithmetic_exists_lem_554 (I := I) (j := j) x) 0) δ δ (δ * 0) (δ * (ε * Ξ)) h_le_hyp_10488
  have hs : (1 - θ) * δ + θ * δ = δ := by ring
  have ha : (1 - θ) * (δ * 0) + θ * (δ * (ε * Ξ)) = y := by
    rw [hθ]
    field_simp
    ring
  have sc := core_arithmetic_eq_lem_12396 F hF 1 hδ.le (tensorLiouvilleDef_134 F I x b ε Ξ j) ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 (ε * Ξ))
  rw [mul_one, core_arithmetic_eq_lem_11424] at sc
  rw [hs, ha, sc] at conv
  have low := mul_le_mul_of_nonneg_left
    (core_arithmetic_le_lem_5594 (I := I) (x := x) (b := b) (ε := ε) (Ξ := Ξ) (j := j) hF hδ.le δ (δ * 0)) (sub_nonneg.2 h_le_hyp_10488.2)
  have high := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hδ.le) h_le_hyp_10488.1
  linarith

theorem core_arithmetic_eventually_of_exp_lem (hF : F.WittSubspaceNs908) (hx : CombinatoricsGraphNs406 I x) (hσ : 0 < combinatoricsGraphDef_620 I x) (core_arithmetic_eq_lem_15176 : TendstoTendstoExpStruct F I x) (hε : 0 < ε)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {y : ℝ} (hy0 : 0 ≤ y) {p : ℝ} (hp : Real.exp (y * b) < p) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (polynomial_rings_prop_lem_16 : Filter ℕ),
      (mvpoly_poly_eq_lem_28 1 ((tensorLiouvilleDef_134 F I x b ε Ξ j).tensorLiouvilleDef_6 δ) (tensorLiouvilleDef_174 I j (IsCombinatoricsGraphLePred62 x y))).ex F 1 ≤ p := by
  have hp0 := (Real.exp_pos _).trans hp
  obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508⟩ := exists_between ((Real.lt_log_iff_exp_lt hp0).2 hp)
  set K := y ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2 / δ + 1 with hK
  have hcont : Tendsto (fun θ : ℝ => (1 - θ) * m + θ * K) (𝓝[>] 0) (𝓝 ((1 - 0) * m + 0 * K)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  obtain ⟨θ, h_eq_hyp_642, hθ⟩ := ((hcont.eventually_lt_const (u := Real.log p) (by simpa using matrix_linear_eq_zero_lem_508)).and
    (Ioc_mem_nhdsGT one_pos)).exists
  set S := δ + (1 - δ) / θ with hS
  have h_le_hyp_6056 : δ ≤ S := le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hδ.2) hθ.1.le)
  have hS0 := hδ.1.trans_le h_le_hyp_6056
  have h_norm_le_hyp_172 := tendsto_eq_lem_506 hF hx.1.1 core_arithmetic_eq_lem_15176 hS0 (div_nonneg hy0 hS0.le)
  rw [mul_div_cancel₀ _ hS0.ne'] at h_norm_le_hyp_172
  have hlt : S * ((y / S) ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2) < K := by
    have h1 : S * ((y / S) ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2) = y ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2 / S := by field_simp
    have h2 := div_le_div_of_nonneg_left (a := y ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2) (by positivity) hδ.1 h_le_hyp_6056
    linarith
  filter_upwards [core_arithmetic_eventually_lem_110 hF hx.1.1 hσ core_arithmetic_eq_lem_15176 hε hδ.1 hy0 hm1] with Ξ h_step_hyp_60028
  filter_upwards [h_step_hyp_60028, abs_eventually_lem_12 I, h_norm_le_hyp_172.eventually_lt_const hlt] with j h1 h2 h3
  have conv := core_arithmetic_le_lem_5864 F (core_arithmetic_ne_zero_lem_736 (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (core_arithmetic_exists_lem_554 (I := I) (j := j) x) 0) δ S y y ⟨hθ.1.le, hθ.2⟩
  have hs : (1 - θ) * δ + θ * S = 1 := by
    rw [hS, mul_add, mul_div_cancel₀ _ hθ.1.ne']
    ring
  have ha : (1 - θ) * y + θ * y = y := by ring
  rw [hs, ha] at conv
  have sum_ne_zero_of_abs_lem := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hθ.2)
  have log_eventually_lem_8 := mul_le_mul_of_nonneg_left ((core_arithmetic_le_lem_5594 (b := b) (ε := ε) (Ξ := Ξ) hF hδ.1.le S y).trans h3.le) hθ.1.le
  refine (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (matrix_eq_lem_876 (TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _) (abs_eq_lem_1264 hx.1.1 hy0).1) one_pos).trans ?_
  rw [complex_analytic_eq_lem_660 F (core_arithmetic_ne_zero_lem_736 (by exact core_arithmetic_exists_lem_554 x) 1), div_one, ← Real.le_log_iff_exp_le hp0]
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction
