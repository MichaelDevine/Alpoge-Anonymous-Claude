module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardEqMeasurable
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLeZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMemPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318MetricConvexMeasureEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs1460
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ} {N : Finset (OnePoint (ZMod p))}

theorem card_ne_zero_lem_42 (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ * N.card = 1 :=
  inv_mul_cancel₀ (by exact_mod_cast (show N.card ≠ 0 by omega))

theorem schemes_curves_le_lem_222 (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ ≤ 1 := by
  have h1 : (1 : ℝ≥0) ≤ N.card := by exact_mod_cast (show 1 ≤ N.card by omega)
  calc (N.card : ℝ≥0)⁻¹ = (N.card : ℝ≥0)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (N.card : ℝ≥0)⁻¹ * N.card := by gcongr
    _ = 1 := card_ne_zero_lem_42 hk

theorem card_le_lem_446 (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
  have h3 : (3 : ℝ≥0) ≤ N.card := by exact_mod_cast hk
  have h : (N.card : ℝ≥0)⁻¹ * 3 ≤ 1 := by
    calc (N.card : ℝ≥0)⁻¹ * 3 ≤ (N.card : ℝ≥0)⁻¹ * N.card := by gcongr
      _ = 1 := card_ne_zero_lem_42 hk
  apply le_tsub_of_add_le_right
  calc (N.card : ℝ≥0)⁻¹ + (N.card : ℝ≥0)⁻¹ ≤ (N.card : ℝ≥0)⁻¹ * 3 := by
        rw [mul_comm, show (3 : ℝ≥0) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
        exact le_add_of_nonneg_right zero_le'
    _ ≤ 1 := h

theorem matrix_linear_le_lem_1982 {m : ℕ} {f g : ℕ → ℝ → ℝ≥0} {x₀ x₁ y₀ y₁ : ℝ≥0}
    (hf : ∀ i, f i = (if i < m then x₀ else if i = m then x₁ else 0 : ℝ≥0) • artinGaloisDef_1432 U)
    (hg : ∀ i, g i = (if i < m then y₀ else if i = m then y₁ else 0 : ℝ≥0) • artinGaloisDef_1432 U) (h₀ : x₀ ≤ y₀) (h₁ : x₁ ≤ y₁) :
    ∀ i μ, f i μ ≤ g i μ := by
  intro i μ
  rw [hf, hg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  split_ifs
  · exact h₀
  · exact h₁
  · exact le_rfl

variable {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n m : ℕ} {E₁ E₂ : towerBound → ZMod (p ^ n)}

theorem card_eq_of_measurable_lem_4 (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : OnePoint (ZMod p)) :
    tensorLiouvilleDef_126 (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v)
             (zmodDef_164 S n (IsConvexMeasureLtPred24 U m (N.card : ℝ≥0)⁻¹) (IsZmodLtPred2 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) =
      (2 * m + 1 - (N.card : ℝ)⁻¹) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  have prop_fld_734 := schemes_curves_le_lem_222 hk
  have hb := convex_measure_prop_of_measurable_lem_12 hU hUI hm 1 le_rfl (convex_measure_lt_lem_350 (U := U) m)
  have he := convex_measure_prop_of_measurable_lem_12 hU hUI hm 0 (zero_le') (convex_measure_lt_lem_216 (U := U) m)
  have hB := convex_measure_prop_of_measurable_lem_12 hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (convex_measure_lt_lem_388 (U := U) m _)
  have h_exp_le_hyp_114 := convex_measure_prop_of_measurable_lem_12 hU hUI hm (N.card : ℝ≥0)⁻¹ prop_fld_734 (convex_measure_lt_lem_268 (U := U) m _)
  have h1 := matrix_linear_le_lem_1982 (convex_measure_lt_lem_216 (U := U) m) (convex_measure_lt_lem_350 (U := U) m) le_rfl (zero_le')
  have h2 := matrix_linear_le_lem_1982 (convex_measure_lt_lem_268 (U := U) m (N.card : ℝ≥0)⁻¹) (convex_measure_lt_lem_388 (U := U) m _) le_rfl (card_le_lem_446 hk)
  rw [convex_measure_eq_of_zmod_lem_580 S hb hB he h_exp_le_hyp_114 (fun i μ _ => h1 i μ) (fun i μ _ => h2 i μ) hE,
    sum_mem_lem_742 hUI n _ _ (convex_measure_lt_lem_350 m) (convex_measure_lt_lem_388 m _), sum_mem_lem_742 hUI n _ _ (convex_measure_lt_lem_216 m) (convex_measure_lt_lem_268 m _),
    sum_lt_lem_72 hm, sum_lt_lem_72 hm, NNReal.coe_sub prop_fld_734]
  push_cast
  ring

theorem card_eq_of_measurable_lem_8 (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_164 S n (IsConvexMeasureLtPred24 U m (N.card : ℝ≥0)⁻¹) (IsZmodLtPred2 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ^ 2 =
      (2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  have prop_fld_734 := schemes_curves_le_lem_222 hk
  have hB := convex_measure_prop_of_measurable_lem_12 hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (convex_measure_lt_lem_388 (U := U) m _)
  have h_exp_le_hyp_114 := convex_measure_prop_of_measurable_lem_12 hU hUI hm (N.card : ℝ≥0)⁻¹ prop_fld_734 (convex_measure_lt_lem_268 (U := U) m _)
  have h2 := matrix_linear_le_lem_1982 (convex_measure_lt_lem_268 (U := U) m (N.card : ℝ≥0)⁻¹) (convex_measure_lt_lem_388 (U := U) m _) le_rfl (card_le_lem_446 hk)
  rw [← convex_measure_eq_zero_lem_266, convex_measure_eq_of_zmod_lem_580 S hB hB h_exp_le_hyp_114 h_exp_le_hyp_114 (fun i μ _ => h2 i μ) (fun i μ _ => h2 i μ) hE,
    sum_mem_lem_742 hUI n _ _ (convex_measure_lt_lem_388 m _) (convex_measure_lt_lem_388 m _), sum_mem_lem_742 hUI n _ _ (convex_measure_lt_lem_268 m _) (convex_measure_lt_lem_268 m _),
    sum_lt_lem_72 hm, sum_lt_lem_72 hm, NNReal.coe_sub prop_fld_734]
  push_cast
  ring

theorem convex_measure_eq_of_measurable_card_lem (hW : IsConvexMeasureIffPred8) (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : OnePoint (ZMod p)) :
    (zmodDef_324 N fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v).convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) = (N.card : ℝ≥0) • zmodDef_164 S n (IsConvexMeasureLtPred24 U m (N.card : ℝ≥0)⁻¹) (IsZmodLtPred2 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v := by
  rw [convex_measure_prop_of_zmod_lem_106, card_eq_of_measurable_lem_2 S hW hU hUI hm hk hE v]

theorem card_eq_of_measurable_lem_6 (hW : IsConvexMeasureIffPred8) (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) :
    norm_integral_eq_of_measurable_lem (zmodDef_324 N fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) ^ 2 = (N.card : ℝ) ^ 2 *
      ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)) := by
  rw [← ConvexMeasureNs1422.convex_measure_eq_lem_4080 _ (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((0 : ZMod p) : OnePoint (ZMod p))), convex_measure_eq_of_measurable_card_lem S hW hU hUI hm hk hE,
    convex_measure_eq_lem_6884, mul_pow, card_eq_of_measurable_lem_8 S hU hUI hm hk hE]
  push_cast
  ring

theorem convex_measure_prop_of_measurable_card_lem_36 (hW : IsConvexMeasureIffPred8) (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : OnePoint (ZMod p)) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) (zmodDef_324 N fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) ≤
      (N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)) := by
  refine (ConvexMeasureNs1422.convex_measure_le_lem_3826 _ _ _).trans (le_of_eq ?_)
  rw [convex_measure_eq_of_measurable_card_lem S hW hU hUI hm hk hE, convex_measure_eq_lem_5064, card_eq_of_measurable_lem_4 S hU hUI hm hk hE]
  push_cast
  ring

theorem sum_mem_lem_1118 :
    (zmodDef_324 N fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v).matrix_linear_le_lem_12 = ∑ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) (zmodDef_324 N fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) - norm_integral_eq_of_measurable_lem (zmodDef_324 N fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) ^ 2 := by
  have h := (convex_measure_prop_of_zmod_lem_242 N fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v).eq
  unfold ConvexMeasureNs1422.PolynomialRingsLemmasNs at h
  rw [Finset.sum_map] at h
  simp only [ConvexMeasureFrameNs.zmod_mem_lem_34] at h
  linarith

end AnalyticZeroFree.Cone.ConvexMeasureNs1460
