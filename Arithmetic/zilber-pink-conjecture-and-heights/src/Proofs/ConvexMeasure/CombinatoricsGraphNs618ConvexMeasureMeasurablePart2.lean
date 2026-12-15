module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardEqMeasurable
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLeZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardLePred66
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardNeZero
public import Proofs.CoreArithmetic.CoreArithmeticNs2318MetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLtPart8
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumMemMeasurable

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.ConvexMeasureNs1892

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}

theorem convex_measure_prop_of_measurable_card_lem (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) : (zmodDef_20 S n N U m E₁ E₂).ConvexMeasureNs310 := by
  unfold zmodDef_20 zmodDef_324
  exact (convex_measure_eq_lem_3984 p _ _).fin.smul _

theorem convex_measure_prop_of_measurable_card_lem_32 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : OnePoint (ZMod p)) :
    (zmodDef_20 S n N U m E₁ E₂).convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) =
      zmodDef_164 S n (IsConvexMeasureLtPred24 U m (N.card : ℝ≥0)⁻¹) (IsZmodLtPred2 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := by
  have core_arithmetic_exists_lem_758 : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  unfold zmodDef_20
  rw [ConvexMeasureNs1422.convex_measure_le_lem_1786, convex_measure_prop_of_zmod_lem_106, card_eq_of_measurable_lem_2 S hW hU hUI hm hk hE s, smul_smul, inv_mul_cancel₀ core_arithmetic_exists_lem_758, one_smul]

theorem card_eq_of_measurable_lem_10 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) :
    norm_integral_eq_of_measurable_lem (zmodDef_20 S n N U m E₁ E₂) ^ 2 = (2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  rw [← ConvexMeasureNs1422.convex_measure_eq_lem_4080 _ (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((0 : ZMod p) : OnePoint (ZMod p))), convex_measure_prop_of_measurable_card_lem_32 S hW hU hUI hm hk hE,
    ConvexMeasureNs1460.card_eq_of_measurable_lem_8 S hU hUI hm hk hE]

theorem card_sum_le_of_measurable_lem_2 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (r : W.M.F) :
    (N.card : ℝ)⁻¹ * ∑ w ∈ N, tensorLiouvilleDef_126 r (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w) ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ r) (zmodDef_20 S n N U m E₁ E₂) := by
  unfold zmodDef_20
  rw [convex_measure_eq_lem_5064]
  have h := sum_le_of_zmod_lem_36 N (fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) r
  have h' : ∑ w ∈ N, tensorLiouvilleDef_126 r (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w) =
      ∑ w ∈ N, tensorLiouvilleDef_126 (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w) r :=
    Finset.sum_congr rfl fun w _ => convex_measure_eq_lem_500 _ _
  rw [h']
  push_cast
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem card_le_of_measurable_lem_2 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) : (zmodDef_20 S n N U m E₁ E₂).matrix_linear_le_lem_12 ≤ (1 - 2 * (N.card : ℝ)⁻¹) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  have hK : (N.card : ℝ) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have hε : 0 ≤ (N.card : ℝ)⁻¹ := by positivity
  have matrix_linear_eq_lem_5466 := ConvexMeasureNs1460.sum_mem_lem_1118 S (N := N) (U := U) (m := m) (E₁ := E₁) (E₂ := E₂)
  have hn := ConvexMeasureNs1460.card_eq_of_measurable_lem_6 S hW hU hUI hm hk hE
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (zmodDef_20 S n N U m E₁ E₂).matrix_linear_le_lem_12 = (N.card : ℝ)⁻¹ * (zmodDef_324 N (fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v)).matrix_linear_le_lem_12 := by
    simp [zmodDef_20, ConvexMeasureNs1422.matrix_linear_le_lem_12, ConvexMeasureNs1422.sum_eq_lem_966, ENNReal.toReal_mul]
  have hc : ∑ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) ((fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) v) (zmodDef_324 N (fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v)) ≤
      ∑ _v ∈ N, (N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)) :=
    Finset.sum_le_sum fun v _ => ConvexMeasureNs1460.convex_measure_prop_of_measurable_card_lem_36 S hW hU hUI hm hk hE v
  rw [Finset.sum_const, nsmul_eq_mul] at hc
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, matrix_linear_eq_lem_5466, hn]
  calc (N.card : ℝ)⁻¹ * (∑ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) ((fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) v) (zmodDef_324 N (fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v)) -
        (N.card : ℝ) ^ 2 * ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)))
      ≤ (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))) -
        (N.card : ℝ) ^ 2 * ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))) := by
        gcongr
    _ = (1 - 2 * (N.card : ℝ)⁻¹) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
        field_simp
        ring

theorem card_sum_le_of_measurable_lem (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (θ : OnePoint (ZMod p) → ℝ≥0) (hθ : ∀ v ∈ N, θ v ≤ 1) :
    (∑ v ∈ N, (θ v : ℝ)) * (2 * m + 1 - (N.card : ℝ)⁻¹) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) - (1 - 2 * (N.card : ℝ)⁻¹) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) ≤
      ∑ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (θ v • zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) (zmodDef_20 S n N U m E₁ E₂) - (zmodDef_20 S n N U m E₁ E₂).matrix_linear_le_lem_12 := by
  have hK : (N.card : ℝ) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have hε : 0 ≤ (N.card : ℝ)⁻¹ := by positivity
  have matrix_linear_eq_lem_5466 := ConvexMeasureNs1460.sum_mem_lem_1118 S (N := N) (U := U) (m := m) (E₁ := E₁) (E₂ := E₂)
  have hn := ConvexMeasureNs1460.card_eq_of_measurable_lem_6 S hW hU hUI hm hk hE
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (zmodDef_20 S n N U m E₁ E₂).matrix_linear_le_lem_12 = (N.card : ℝ)⁻¹ * (zmodDef_324 N (fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v)).matrix_linear_le_lem_12 := by
    simp [zmodDef_20, ConvexMeasureNs1422.matrix_linear_le_lem_12, ConvexMeasureNs1422.sum_eq_lem_966, ENNReal.toReal_mul]
  have hcon : ∀ v, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (θ v • (fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) v) (zmodDef_20 S n N U m E₁ E₂) =
      (N.card : ℝ)⁻¹ * ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (θ v • (fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) v) (zmodDef_324 N (fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v)) := by
    intro v
    unfold zmodDef_20
    rw [ConvexMeasureNs1422.convex_measure_lt_lem_58]
    push_cast
    rfl
  have key : ∀ v ∈ N, (θ v : ℝ) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))) -
      ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)) - ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) ((fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) v) (zmodDef_324 N (fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v))) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (θ v • (fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) v) (zmodDef_324 N (fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v)) := by
    intro v core_arithmetic_eq_lem_15176
    have hc := ConvexMeasureNs1460.convex_measure_prop_of_measurable_card_lem_36 S hW hU hUI hm hk hE v
    have h_le_hyp_10488 : (θ v : ℝ) ≤ 1 := by exact_mod_cast hθ v core_arithmetic_eq_lem_15176
    have h_ne_zero_hyp_2022 : (0 : ℝ) ≤ θ v := (θ v).2
    have h_eq_hyp_8450 := ConvexMeasureNs1422.matrix_linear_eq_lem_7412 (zmodDef_324 N (fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v)) (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) 0 ((fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) v) (θ v) ⟨h_ne_zero_hyp_2022, h_le_hyp_10488⟩
    beta_reduce at h_eq_hyp_8450
    rw [ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, CoreArithmeticNs3666.CoreArithmeticNs2318.core_arithmetic_eq_lem_25250 _ (hθ v core_arithmetic_eq_lem_15176)] at h_eq_hyp_8450
    nlinarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at hsum
  simp only [hcon, ← Finset.mul_sum]
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, matrix_linear_eq_lem_5466, hn]
  have e1 : (N.card : ℝ)⁻¹ * ((∑ v ∈ N, (θ v : ℝ)) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)))) = (∑ v ∈ N, (θ v : ℝ)) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)) := by
    field_simp
  have e2 : (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)))) - (N.card : ℝ)⁻¹ * ((N.card : ℝ) ^ 2 * ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))) =
      (1 - 2 * (N.card : ℝ)⁻¹) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
    field_simp
    ring
  have hm' := mul_le_mul_of_nonneg_left hsum hε
  nlinarith [e1, e2, hm']

theorem convex_measure_prop_of_measurable_card_lem_20 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, ConvexMeasureNs1910 n (a v))
    (hc : ∀ v, ConvexMeasureNs1910 n (c v)) (hac : ∀ v i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (ω : OnePoint (ZMod p) → ℝ≥0) (hω : ∀ v ∈ N, ∀ μ ∈ U, a v m μ - c v m μ = ω v * μ.toNNReal)
    (hg : ∀ μ ∈ U, 0 < sumZmodZmodDef_20 N (a - c) m μ) {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z (y v)) (s : OnePoint (ZMod p)) :
    tensorLiouvilleDef_126 (zmodDef_164 S n (sumZmodZmodDef_18 N a c) (primeSumZmodDef_8 N a c) E₁ E₂ s)
             (zmodDef_164 S n (IsConvexMeasureLtPred24 U m (N.card : ℝ≥0)⁻¹) (IsZmodLtPred2 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => zmodDef_164 S n (a (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v))
        (c (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) E₁ E₂ (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂
          y (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (zmodDef_20 S n N U m E₁ E₂) := by
  classical
  have core_arithmetic_exists_lem_758 : (N.card : ℝ) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have h_step_hyp_60538 : (N.card : ℝ)⁻¹ * N.card = 1 := inv_mul_cancel₀ core_arithmetic_exists_lem_758
  have prop_fld_734 := ConvexMeasureNs1460.schemes_curves_le_lem_222 hk
  have hb := ConvexMeasureNs1460.convex_measure_prop_of_measurable_lem_12 hU hUI hm 1 le_rfl (ConvexMeasureNs1460.convex_measure_lt_lem_350 (U := U) m)
  have he := ConvexMeasureNs1460.convex_measure_prop_of_measurable_lem_12 hU hUI hm 0 zero_le (ConvexMeasureNs1460.convex_measure_lt_lem_216 (U := U) m)
  have h_step_hyp_48370 := ConvexMeasureNs1460.matrix_linear_le_lem_1982 (ConvexMeasureNs1460.convex_measure_lt_lem_216 (U := U) m) (ConvexMeasureNs1460.convex_measure_lt_lem_350 (U := U) m)
    le_rfl zero_le
  have hmeas := ConvexMeasureNs1460.measurable_le_lem_58 hU hUI
  set κ := primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) with hκ
  have coreArithmeticDef_2740 : ∀ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (min (ω v) 1 • zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U))
        (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) (zmodDef_20 S n N U m E₁ E₂) +
      ((∑ i ∈ Finset.range m, (primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v i)) (artinGaloisDef_1432 U) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v i)) (artinGaloisDef_1432 U))) -
        2 * m * ((min (ω v) 1 : ℝ≥0) : ℝ) * κ +
        (N.card : ℝ)⁻¹ * (primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v m)) (artinGaloisDef_1432 U) - ((min (ω v) 1 : ℝ≥0) : ℝ) * κ) +
        (1 - (N.card : ℝ)⁻¹) * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v m)) (artinGaloisDef_1432 U)) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (zmodDef_164 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) (zmodDef_20 S n N U m E₁ E₂) := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨ha', hc', h_step_hyp_29766, hsa, mvpoly_poly_supp_mem_lem_114⟩ := convex_measure_le_of_measurable_lem_52 hU hUI hm (ha v) (hc v) (hac v) (hω v core_arithmetic_eq_lem_15176)
    set θ := min (ω v) 1 with hθ
    set a' := a v - θ • IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) with h_step_hyp_11394
    set c' := c v - θ • IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) with h_step_hyp_8686
    have h_le_hyp_10488 : θ ≤ 1 := min_le_right _ _
    have h_step_hyp_32730 : ConvexMeasureNs1910 n (θ • IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) := convex_measure_eq_of_measurable_lem_146 hU hUI hm h_le_hyp_10488
    have h_step_hyp_12154 : ConvexMeasureNs1910 n (θ • IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) := convex_measure_eq_of_measurable_lem_146 hU hUI hm.le h_le_hyp_10488
    have hx : zmodDef_164 S n (a v) (c v) E₁ E₂ v =
        θ • zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v ⊞₂ zmodDef_164 S n a' c' E₁ E₂ v := by
      conv_lhs => rw [← hsa, ← mvpoly_poly_supp_mem_lem_114]
      rw [convex_measure_eq_of_zmod_lem_370 S h_step_hyp_32730 ha' h_step_hyp_12154 hc' hE, convex_measure_eq_of_zmod_lem_236 S hb he θ hE]
    have hy0 : 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (y v)) (zmodDef_20 S n N U m E₁ E₂) := by
      have h := card_sum_le_of_measurable_lem_2 S hW hU hUI hm hk hE (y v)
      have h0 : ∑ w ∈ N, tensorLiouvilleDef_126 (y v) (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w) = 0 :=
        Finset.sum_eq_zero fun w _ => by
          rw [convex_measure_eq_lem_500]
          exact convex_measure_eq_zero_lem_192 IsConvexMeasureExistsPred82 (convex_measure_prop_of_zmod_lem_146 S hb he hE w).1 (convex_measure_prop_of_zmod_lem_146 S hb he hE w).2 (hy v core_arithmetic_eq_lem_15176)
      rw [h0, mul_zero] at h
      exact h
    have hX := card_sum_le_of_measurable_lem_2 S hW hU hUI hm hk hE (zmodDef_164 S n a' c' E₁ E₂ v)
    have hP := convex_measure_eq_of_zmod_lem_580 S ha' hb hc' he h_step_hyp_29766 (fun i μ _ => h_step_hyp_48370 i μ) hE v
    have hQ : ∀ w, w ≠ v → tensorLiouvilleDef_126 (zmodDef_164 S n a' c' E₁ E₂ v) (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w) =
        matrixMatrixDef_4 p n a' (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) + matrixMatrixDef_4 p n c' (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) :=
      fun w hw => convex_measure_eq_of_zmod_lem_204 S ha' hb hc' he h_step_hyp_29766 (fun i μ _ => h_step_hyp_48370 i μ) hE (Ne.symm hw)
    have hsum : ∑ w ∈ N, tensorLiouvilleDef_126 (zmodDef_164 S n a' c' E₁ E₂ v) (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w) =
        (matrixMatrixDef_4 p n a' (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) + matrixMatrixDef_4 p n c' (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U))) +
          ((N.card : ℝ) - 1) * (matrixMatrixDef_4 p n a' (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) + matrixMatrixDef_4 p n c' (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U))) := by
      have hsplit : ∀ w ∈ N, tensorLiouvilleDef_126 (zmodDef_164 S n a' c' E₁ E₂ v) (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w) =
          (matrixMatrixDef_4 p n a' (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) + matrixMatrixDef_4 p n c' (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U))) +
            (if w = v then (matrixMatrixDef_4 p n a' (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) + matrixMatrixDef_4 p n c' (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U))) -
              (matrixMatrixDef_4 p n a' (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) + matrixMatrixDef_4 p n c' (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U))) else 0) := by
        intro w _
        by_cases hwv : w = v
        · subst hwv; rw [if_pos rfl, hP]; ring
        · rw [if_neg hwv, hQ w hwv, add_zero]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_eq' N v, if_pos core_arithmetic_eq_lem_15176]
      ring
    have core_arithmetic_eq_lem_14936 := sum_mem_lem_110 hUI hm a' 1 (ConvexMeasureNs1460.convex_measure_lt_lem_350 (U := U) m)
    have h_eq_hyp_1192 := sum_mem_lem_110 hUI hm a' 0 (ConvexMeasureNs1460.convex_measure_lt_lem_216 (U := U) m)
    have h_eq_hyp_782 := sum_mem_lem_110 hUI hm c' 1 (ConvexMeasureNs1460.convex_measure_lt_lem_350 (U := U) m)
    have h_eq_hyp_7288 := sum_mem_lem_110 hUI hm c' 0 (ConvexMeasureNs1460.convex_measure_lt_lem_216 (U := U) m)
    have h_le_hyp_13482 : ∀ i, a v i = (θ • IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) i + a' i := fun i => by
      conv_lhs => rw [← hsa]
      rfl
    have h_step_hyp_35390 : ∀ i, c v i = (θ • IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) i + c' i := fun i => by
      conv_lhs => rw [← mvpoly_poly_supp_mem_lem_114]
      rfl
    have sumDef_428 : ∀ i, i ≤ m → primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v i)) (artinGaloisDef_1432 U) = primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a' i)) (artinGaloisDef_1432 U) + θ * κ := by
      intro i hi
      refine convex_measure_eq_of_measurable_lem_16 hU hUI (ha'.1 i) ⟨ha'.2.1.choose, fun μ => ha'.2.1.choose_spec i μ⟩ θ ?_
      rw [h_le_hyp_13482 i, Pi.smul_apply]
      unfold IsPrimeZmodLtPred4
      rw [if_pos (by omega)]
    have mvpolyPolyDef_508 : ∀ i, i < m → primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v i)) (artinGaloisDef_1432 U) = primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c' i)) (artinGaloisDef_1432 U) + θ * κ := by
      intro i hi
      refine convex_measure_eq_of_measurable_lem_16 hU hUI (hc'.1 i) ⟨hc'.2.1.choose, fun μ => hc'.2.1.choose_spec i μ⟩ θ ?_
      rw [h_step_hyp_35390 i, Pi.smul_apply]
      unfold IsPrimeZmodLtPred4
      rw [if_pos hi]
    have h_step_hyp_35332 : c v m = c' m := by
      rw [h_step_hyp_35390 m]
      simp [IsPrimeZmodLtPred4]
    have h_step_hyp_35408 : ∑ i ∈ Finset.range m, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a' i)) (artinGaloisDef_1432 U) =
        ∑ i ∈ Finset.range m, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v i)) (artinGaloisDef_1432 U) - m * θ * κ := by
      rw [Finset.sum_congr rfl fun i hi => sumDef_428 i (Finset.mem_range.1 hi).le, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have h_mem_hyp_1064 : ∑ i ∈ Finset.range m, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c' i)) (artinGaloisDef_1432 U) =
        ∑ i ∈ Finset.range m, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v i)) (artinGaloisDef_1432 U) - m * θ * κ := by
      rw [Finset.sum_congr rfl fun i hi => mvpolyPolyDef_508 i (Finset.mem_range.1 hi), Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have h_eq_hyp_8248 := sumDef_428 m le_rfl
    rw [h_step_hyp_35332] at *
    have h1 := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 (zmodDef_20 S n N U m E₁ E₂) (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (zmodDef_164 S n (a v) (c v) E₁ E₂ v) (y v)
    have h2 := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 (zmodDef_20 S n N U m E₁ E₂) (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v)
      (θ • zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) (zmodDef_164 S n a' c' E₁ E₂ v)
    rw [← hx] at h2
    rw [hsum, core_arithmetic_eq_lem_14936, h_eq_hyp_1192, h_eq_hyp_782, h_eq_hyp_7288, h_step_hyp_35408, h_mem_hyp_1064] at hX
    rw [Finset.sum_add_distrib]
    push_cast at hX ⊢
    have key : (N.card : ℝ)⁻¹ * (((∑ i ∈ Finset.range m, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v i)) (artinGaloisDef_1432 U) - m * θ * κ) +
        1 * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a' m)) (artinGaloisDef_1432 U) + (∑ i ∈ Finset.range m, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v i)) (artinGaloisDef_1432 U) - m * θ * κ + 0 * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c' m)) (artinGaloisDef_1432 U))) +
        ((N.card : ℝ) - 1) * ((∑ i ∈ Finset.range m, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v i)) (artinGaloisDef_1432 U) - m * θ * κ + 0 * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a' m)) (artinGaloisDef_1432 U)) +
          (∑ i ∈ Finset.range m, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v i)) (artinGaloisDef_1432 U) - m * θ * κ + 1 * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c' m)) (artinGaloisDef_1432 U)))) =
        ∑ i ∈ Finset.range m, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v i)) (artinGaloisDef_1432 U) + ∑ i ∈ Finset.range m, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v i)) (artinGaloisDef_1432 U) -
          2 * m * θ * κ + (N.card : ℝ)⁻¹ * (primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v m)) (artinGaloisDef_1432 U) - θ * κ) +
          (1 - (N.card : ℝ)⁻¹) * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c' m)) (artinGaloisDef_1432 U) := by
      rw [h_eq_hyp_8248]
      linear_combination (∑ i ∈ Finset.range m, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v i)) (artinGaloisDef_1432 U) +
        ∑ i ∈ Finset.range m, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v i)) (artinGaloisDef_1432 U) - 2 * m * θ * κ + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c' m)) (artinGaloisDef_1432 U)) * h_step_hyp_60538
    linarith
  have IsPolyCoeffNatDegLePred6 : ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => zmodDef_164 S n (a (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v))
        (c (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) E₁ E₂ (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂
          y (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (zmodDef_20 S n N U m E₁ E₂) =
      ∑ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (zmodDef_164 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) (zmodDef_20 S n N U m E₁ E₂) -
        (zmodDef_20 S n N U m E₁ E₂).matrix_linear_le_lem_12 := by
    unfold ConvexMeasureNs1422.PolynomialRingsLemmasNs
    rw [Finset.sum_map]
    simp only [ConvexMeasureFrameNs.zmod_mem_lem_34]
  have hcon := card_sum_le_of_measurable_lem S hW hU hUI hm hk hE (fun v => min (ω v) 1) (fun v _ => min_le_right _ _)
  have h_eq_hyp_4002 := Finset.sum_le_sum coreArithmeticDef_2740
  rw [Finset.sum_add_distrib] at h_eq_hyp_4002
  have hA := convex_measure_prop_lem_1662 hW ha hc hac (N := N)
  have hC := convex_measure_prop_lem_330 hW ha hc hac (N := N)
  have hCA : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, primeSumZmodDef_8 N a c i μ ≤ sumZmodZmodDef_18 N a c i μ := fun i μ hμ => (convex_measure_le_lem_2874 hW ha hc hac i μ hμ).1
  have val_fld_3706 := ConvexMeasureNs1460.convex_measure_prop_of_measurable_lem_12 hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (ConvexMeasureNs1460.convex_measure_lt_lem_388 (U := U) m _)
  have h_le_hyp_2016 := ConvexMeasureNs1460.convex_measure_prop_of_measurable_lem_12 hU hUI hm (N.card : ℝ≥0)⁻¹ prop_fld_734 (ConvexMeasureNs1460.convex_measure_lt_lem_268 (U := U) m _)
  have h_eq_hyp_3718 := ConvexMeasureNs1460.matrix_linear_le_lem_1982 (ConvexMeasureNs1460.convex_measure_lt_lem_268 (U := U) m (N.card : ℝ≥0)⁻¹) (ConvexMeasureNs1460.convex_measure_lt_lem_388 (U := U) m _)
    le_rfl (ConvexMeasureNs1460.card_le_lem_446 hk)
  rw [convex_measure_eq_of_zmod_lem_580 S hA val_fld_3706 hC h_le_hyp_2016 hCA (fun i μ _ => h_eq_hyp_3718 i μ) hE s,
    sum_mem_lem_110 hUI hm _ _ (ConvexMeasureNs1460.convex_measure_lt_lem_388 m _), sum_mem_lem_110 hUI hm _ _ (ConvexMeasureNs1460.convex_measure_lt_lem_268 m _), IsPolyCoeffNatDegLePred6,
    NNReal.coe_sub prop_fld_734]
  have htA : ∑ i ∈ Finset.range m, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_18 N a c i)) (artinGaloisDef_1432 U) +
      ∑ i ∈ Finset.range m, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeSumZmodDef_8 N a c i)) (artinGaloisDef_1432 U) =
      ∑ v ∈ N, ∑ i ∈ Finset.range m, (primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v i)) (artinGaloisDef_1432 U) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v i)) (artinGaloisDef_1432 U)) := by
    rw [← Finset.sum_add_distrib, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => sum_mem_of_measurable_zmod_lem hW hU hUI ha hc hac i
  have h_measurable_hyp_14 : primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_18 N a c m)) (artinGaloisDef_1432 U) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeSumZmodDef_8 N a c m)) (artinGaloisDef_1432 U) =
      ∑ v ∈ N, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v m)) (artinGaloisDef_1432 U) + ∑ v ∈ N, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v m)) (artinGaloisDef_1432 U) := by
    rw [sum_mem_of_measurable_zmod_lem (N := N) hW hU hUI ha hc hac m, Finset.sum_add_distrib]
  have h_step_hyp_27402 := sum_mem_of_measurable_zmod_lem_2 hU hUI ha hc hac ω hω hg
  beta_reduce at hcon
  have hR : ∑ v ∈ N, ((∑ i ∈ Finset.range m, (primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v i)) (artinGaloisDef_1432 U) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v i)) (artinGaloisDef_1432 U))) -
        2 * m * ((min (ω v) 1 : ℝ≥0) : ℝ) * κ +
        (N.card : ℝ)⁻¹ * (primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v m)) (artinGaloisDef_1432 U) - ((min (ω v) 1 : ℝ≥0) : ℝ) * κ) +
        (1 - (N.card : ℝ)⁻¹) * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v m)) (artinGaloisDef_1432 U)) =
      (∑ v ∈ N, ∑ i ∈ Finset.range m, (primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v i)) (artinGaloisDef_1432 U) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v i)) (artinGaloisDef_1432 U))) -
        2 * m * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ +
        (N.card : ℝ)⁻¹ * ((∑ v ∈ N, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v m)) (artinGaloisDef_1432 U)) - (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ) +
        (1 - (N.card : ℝ)⁻¹) * ∑ v ∈ N, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v m)) (artinGaloisDef_1432 U) := by
    rw [eq_comm]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [hR] at h_eq_hyp_4002
  have hfin : (∑ i ∈ Finset.range m, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_18 N a c i)) (artinGaloisDef_1432 U) +
        (1 - (N.card : ℝ)⁻¹) * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_18 N a c m)) (artinGaloisDef_1432 U)) +
      (∑ i ∈ Finset.range m, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeSumZmodDef_8 N a c i)) (artinGaloisDef_1432 U) +
        (N.card : ℝ)⁻¹ * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeSumZmodDef_8 N a c m)) (artinGaloisDef_1432 U)) =
      ((∑ v ∈ N, ∑ i ∈ Finset.range m, (primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v i)) (artinGaloisDef_1432 U) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v i)) (artinGaloisDef_1432 U))) -
        2 * m * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ +
        (N.card : ℝ)⁻¹ * ((∑ v ∈ N, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v m)) (artinGaloisDef_1432 U)) - (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ) +
        (1 - (N.card : ℝ)⁻¹) * ∑ v ∈ N, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v m)) (artinGaloisDef_1432 U)) +
      ((∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * (2 * m + 1 - (N.card : ℝ)⁻¹) * κ - (1 - 2 * (N.card : ℝ)⁻¹) * κ) := by
    linear_combination htA + (1 / 2 : ℝ) * h_measurable_hyp_14 + (1 / 2 - (N.card : ℝ)⁻¹) * h_step_hyp_27402
  push_cast
  linarith [h_eq_hyp_4002, hcon, hfin]


end AnalyticZeroFree.Cone
