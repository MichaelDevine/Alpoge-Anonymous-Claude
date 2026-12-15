module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardLeZmod
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart55

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime]

theorem measurable_exists_lem_4 (hW : IsConvexMeasureIffPred8) : IsOpen (matrix_linear_eq_lem_80 p) := by
  rw [hW.1 p]
  exact isOpen_Ioo

theorem convex_measure_exists_of_measurable_lem (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ V, IsOpen V ∧ U ⊆ V ∧ V ⊆ matrix_linear_eq_lem_80 p ∧ (zmodDef_38 p).real (V \ U) < ρ := by
  haveI := PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisNs1612.measurable_integral_le_lem (p := p)
  obtain ⟨V₀, h_step_hyp_39888, h_step_hyp_53970, -, hlt⟩ :=
    hU.exists_isOpen_diff_lt (μ := zmodDef_38 p) (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hρ).ne'
  refine ⟨V₀ ∩ matrix_linear_eq_lem_80 p, h_step_hyp_53970.inter (measurable_exists_lem_4 hW), fun x hx => ⟨h_step_hyp_39888 hx, hUI hx⟩, Set.inter_subset_right, ?_⟩
  have hle : zmodDef_38 p ((V₀ ∩ matrix_linear_eq_lem_80 p) \ U) ≤ zmodDef_38 p (V₀ \ U) :=
    measure_mono (Set.diff_subset_diff_left Set.inter_subset_left)
  exact ENNReal.toReal_lt_of_lt_ofReal (hle.trans_lt hlt)

theorem convex_measure_le_of_measurable_lem_14 (hW : IsConvexMeasureIffPred8) {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V) (hUV : U ⊆ V)
    (h_step_hyp_58730 : V ⊆ matrix_linear_eq_lem_80 p) :
    primeIntegralPrimeDef_4 p (artinGaloisDef_1432 V) (artinGaloisDef_1432 U) ≤ (p : ℝ) ^ 2 * (zmodDef_38 p).real (V \ U) ∧
      primeIntegralPrimeDef_4 p (artinGaloisDef_1432 U) (artinGaloisDef_1432 V) ≤ (p : ℝ) ^ 2 * (zmodDef_38 p).real (V \ U) := by
  haveI := PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisNs1612.measurable_integral_le_lem (p := p)
  have matrix_linear_exists_lem_288 : ∀ μ, ((artinGaloisDef_1432 V μ : ℝ) - artinGaloisDef_1432 U μ) ^ 2 ≤ (V \ U).indicator (fun _ => (p : ℝ) ^ 2) μ := by
    intro μ
    by_cases hμU : μ ∈ U
    · have h_step_hyp_54352 := hUV hμU
      rw [Set.indicator_of_notMem fun h => h.2 hμU]
      unfold artinGaloisDef_1432
      rw [Set.indicator_of_mem hμU, Set.indicator_of_mem h_step_hyp_54352]
      simp
    · by_cases h_step_hyp_54352 : μ ∈ V
      · rw [Set.indicator_of_mem (show μ ∈ V \ U from ⟨h_step_hyp_54352, hμU⟩)]
        unfold artinGaloisDef_1432
        rw [Set.indicator_of_notMem hμU, Set.indicator_of_mem h_step_hyp_54352]
        have h1 := convex_measure_le_lem_700 hW (h_step_hyp_58730 h_step_hyp_54352)
        rw [Real.coe_toNNReal _ (by linarith [h1.1])]
        simp only [NNReal.coe_zero, sub_zero]
        nlinarith [h1.1, h1.2]
      · rw [Set.indicator_of_notMem fun h => h_step_hyp_54352 h.1]
        unfold artinGaloisDef_1432
        rw [Set.indicator_of_notMem hμU, Set.indicator_of_notMem h_step_hyp_54352]
        simp
  have hint : Integrable ((V \ U).indicator fun _ => (p : ℝ) ^ 2) (zmodDef_38 p) :=
    (integrable_const _).indicator (hV.diff hU)
  have zmodDef_48 : ∫ μ, (V \ U).indicator (fun _ => (p : ℝ) ^ 2) μ ∂zmodDef_38 p = (p : ℝ) ^ 2 * (zmodDef_38 p).real (V \ U) := by
    rw [integral_indicator_const _ (hV.diff hU), smul_eq_mul, mul_comm]
  constructor
  · unfold primeIntegralPrimeDef_4
    rw [← zmodDef_48]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
      (Filter.Eventually.of_forall matrix_linear_exists_lem_288)
  · unfold primeIntegralPrimeDef_4
    rw [← zmodDef_48]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
      (Filter.Eventually.of_forall fun μ => ?_)
    show ((artinGaloisDef_1432 U μ : ℝ) - artinGaloisDef_1432 V μ) ^ 2 ≤ _
    rw [show ((artinGaloisDef_1432 U μ : ℝ) - artinGaloisDef_1432 V μ) ^ 2 = ((artinGaloisDef_1432 V μ : ℝ) - artinGaloisDef_1432 U μ) ^ 2 by ring]
    exact matrix_linear_exists_lem_288 μ

theorem card_le_of_zmod_lem_40 {N : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N.card) :
    (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
  have h1 : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  rw [← NNReal.coe_le_coe, NNReal.coe_sub h1]
  have prop_fld_1940 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have : (N.card : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) prop_fld_1940
  push_cast
  linarith

variable {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)} {m : ℕ} {U : Set ℝ}

theorem card_eq_of_zmod_lem (hW : IsConvexMeasureIffPred8) {V : Set ℝ} (hV : IsOpen V) (h_step_hyp_58730 : V ⊆ matrix_linear_eq_lem_80 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : OnePoint (ZMod p)) :
    zmodDef_6 p N (zmodZmodDef_60 S n m (artinGaloisDef_1432 V) E₁ E₂) s = (N.card : ℝ≥0) • zmodDef_264 S n m (N.card : ℝ≥0)⁻¹ (artinGaloisDef_1432 V) E₁ E₂ s := by
  have hε := card_le_of_zmod_lem_40 hk
  have prop_fld_734 : (N.card : ℝ≥0)⁻¹ ≤ 1 := hε.trans tsub_le_self
  refine ConvexMeasureNs688.abs_le_lem_1556 ?_ (card_le_of_zmod_lem_20 S hW hV h_step_hyp_58730 hm hk hE s)
  have mvpoly_poly_ideal_exists_lem_42 := card_le_of_measurable_lem_4 S hW hV.measurableSet h_step_hyp_58730 hm hk hE s
  rw [← convex_measure_eq_of_zmod_lem_34 S V prop_fld_734 s, convex_measure_eq_of_measurable_zmod_lem_6 S hW hV.measurableSet h_step_hyp_58730 hm hε hE (N.card : ℝ≥0) s]
  refine mvpoly_poly_ideal_exists_lem_42.trans (le_of_eq ?_)
  have core_arithmetic_exists_lem_758 : (N.card : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
    exact this.ne'
  rw [NNReal.coe_sub prop_fld_734]
  push_cast
  field_simp
  ring

theorem convex_measure_prop_of_measurable_card_lem_22 (hW : IsConvexMeasureIffPred8) (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem ((N.card : ℝ≥0) • zmodDef_164 S n (IsConvexMeasureLtPred24 U m (N.card : ℝ≥0)⁻¹) (IsZmodLtPred2 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ^ 2 ≤
      tensorLiouvilleDef_126 (zmodDef_6 p N (fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) s)
        ((N.card : ℝ≥0) • zmodDef_164 S n (IsConvexMeasureLtPred24 U m (N.card : ℝ≥0)⁻¹) (IsZmodLtPred2 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) := by
  have hε := card_le_of_zmod_lem_40 hk
  have prop_fld_734 : (N.card : ℝ≥0)⁻¹ ≤ 1 := hε.trans tsub_le_self
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  have h_step_hyp_25160 := convex_measure_prop_of_measurable_lem_116 hW hU hUI
  have key : zmodDef_6 p N (zmodZmodDef_60 S n m (artinGaloisDef_1432 U) E₁ E₂) s =
      (N.card : ℝ≥0) • zmodDef_264 S n m (N.card : ℝ≥0)⁻¹ (artinGaloisDef_1432 U) E₁ E₂ s := by
    refine eq_of_forall_dist_le fun δ hδ => ?_
    set ρ : ℝ := (δ / (2 * N.card)) ^ 2 / (2 * m + 2) with h_step_hyp_49854
    have hρ : 0 < ρ := by positivity
    have hp0 : (0 : ℝ) < (p : ℝ) ^ 2 := by
      have := (Fact.out : p.Prime).pos
      positivity
    obtain ⟨V, hVo, hUV, h_step_hyp_58730, h_mem_hyp_500⟩ := convex_measure_exists_of_measurable_lem hW hU hUI (div_pos hρ hp0)
    obtain ⟨h_step_hyp_7888, h_step_hyp_22426⟩ := convex_measure_le_of_measurable_lem_14 hW hU hVo.measurableSet hUV h_step_hyp_58730
    have h_step_hyp_47216 : (p : ℝ) ^ 2 * (zmodDef_38 p).real (V \ U) ≤ ρ := by
      rw [lt_div_iff₀ hp0] at h_mem_hyp_500
      linarith
    have h_step_hyp_49058 := convex_measure_prop_of_measurable_lem_116 hW hVo.measurableSet h_step_hyp_58730
    have hb : 0 ≤ δ / (2 * N.card) := by positivity
    have h_step_hyp_53074 : (2 * m + 2) * ρ = (δ / (2 * N.card)) ^ 2 := by
      rw [h_step_hyp_49854]
      field_simp
    have val_fld_5684 : ∀ v, dist (zmodZmodDef_60 S n m (artinGaloisDef_1432 U) E₁ E₂ v) (zmodZmodDef_60 S n m (artinGaloisDef_1432 V) E₁ E₂ v) ≤ δ / (2 * N.card) := by
      intro v
      refine (sq_le_sq₀ dist_nonneg hb).1 ?_
      rw [convex_measure_eq_of_zmod_lem_296 S h_step_hyp_25160 h_step_hyp_49058 hm hE v, ← h_step_hyp_53074]
      have h0 : 0 ≤ primeIntegralPrimeDef_4 p (artinGaloisDef_1432 U) (artinGaloisDef_1432 V) := integral_nonneg fun _ => sq_nonneg _
      nlinarith [h_step_hyp_22426, h_step_hyp_47216]
    have h_mem_hyp_44 : dist (zmodDef_264 S n m (N.card : ℝ≥0)⁻¹ (artinGaloisDef_1432 V) E₁ E₂ s)
        (zmodDef_264 S n m (N.card : ℝ≥0)⁻¹ (artinGaloisDef_1432 U) E₁ E₂ s) ≤ δ / (2 * N.card) := by
      refine (sq_le_sq₀ dist_nonneg hb).1 ?_
      rw [convex_measure_eq_of_zmod_lem_544 S h_step_hyp_49058 h_step_hyp_25160 hm prop_fld_734 hE s, ← h_step_hyp_53074]
      have h0 : 0 ≤ primeIntegralPrimeDef_4 p (artinGaloisDef_1432 V) (artinGaloisDef_1432 U) := integral_nonneg fun _ => sq_nonneg _
      have e1 : ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 ≤ 1 := by
        have : ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast tsub_le_self
        nlinarith [NNReal.coe_nonneg (1 - (N.card : ℝ≥0)⁻¹)]
      have e2 : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 ≤ 1 := by
        have : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast prop_fld_734
        nlinarith [NNReal.coe_nonneg (N.card : ℝ≥0)⁻¹]
      nlinarith [h_step_hyp_7888, h_step_hyp_47216]
    calc dist (zmodDef_6 p N (zmodZmodDef_60 S n m (artinGaloisDef_1432 U) E₁ E₂) s)
          ((N.card : ℝ≥0) • zmodDef_264 S n m (N.card : ℝ≥0)⁻¹ (artinGaloisDef_1432 U) E₁ E₂ s)
        ≤ dist (zmodDef_6 p N (zmodZmodDef_60 S n m (artinGaloisDef_1432 U) E₁ E₂) s) (zmodDef_6 p N (zmodZmodDef_60 S n m (artinGaloisDef_1432 V) E₁ E₂) s) +
            dist (zmodDef_6 p N (zmodZmodDef_60 S n m (artinGaloisDef_1432 V) E₁ E₂) s)
              ((N.card : ℝ≥0) • zmodDef_264 S n m (N.card : ℝ≥0)⁻¹ (artinGaloisDef_1432 U) E₁ E₂ s) := dist_triangle _ _ _
      _ ≤ ∑ _v ∈ N, δ / (2 * N.card) + (N.card : ℝ≥0) * (δ / (2 * N.card)) := by
          refine add_le_add ((ConvexMeasureFrameNs.sum_le_lem_1458 N s).trans (Finset.sum_le_sum fun v _ => val_fld_5684 v)) ?_
          rw [card_eq_of_zmod_lem S hW hVo h_step_hyp_58730 hm hk hE s, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
          exact mul_le_mul_of_nonneg_left h_mem_hyp_44 (NNReal.coe_nonneg _)
      _ = δ := by
          rw [Finset.sum_const, nsmul_eq_mul, NNReal.coe_natCast]
          field_simp
          ring
  rw [← convex_measure_eq_of_zmod_lem_34 S U prop_fld_734 s] at key
  have artin_galois_eq_lem_4406 : zmodDef_6 p N (fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) s =
      (N.card : ℝ≥0) • zmodDef_164 S n (IsConvexMeasureLtPred24 U m (N.card : ℝ≥0)⁻¹) (IsZmodLtPred2 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := key
  rw [artin_galois_eq_lem_4406, convex_measure_eq_zero_lem_266]

end AnalyticZeroFree.Cone
