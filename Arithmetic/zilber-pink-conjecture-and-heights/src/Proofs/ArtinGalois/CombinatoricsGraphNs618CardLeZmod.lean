module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart97
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1034
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart36
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart32
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.MatrixLinear.AnalyticZeroFreeMatrixLinearLePart2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart26

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1452
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
  {N : ℕ} [NeZero N] {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]

open Classical in
theorem card_le_of_zmod_lem_12 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (h_card_lt_hyp : w.ArtinGaloisNs1530 c sc g)
    (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : ConvexMeasureNs2026.Data2 w.W.M k} {R B : ℝ}
    (hI : ArtinGaloisStruct308 w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B MatrixLinearNs2022.j MatrixLinearNs2022.τ MatrixLinearNs2022.b k MatrixLinearNs2022.V cN D) :
    (∀ v, (k : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (D.z v) ^ 2 ≤ (k : ℝ) ^ 2 * MatrixLinearNs2022.MatrixLinearNs814 + g.β ^ 2 * sc.T ^ 30) ∧
    (k : ℝ) ^ 2 * MatrixLinearNs2022.MatrixLinearNs814 - 2 * k * MatrixLinearNs2022.D₁ - g.β ^ 2 * sc.T ^ 30 ≤ norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 ∧
    D.matrixLinearDef_38.matrix_linear_le_lem_12 ≤ k * MatrixLinearNs2022.D₁ + g.β ^ 2 * sc.T ^ 30 ∧
    3 * norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ≤ g.β ^ 2 * sc.T ^ 30 ∧
    Real.sqrt MatrixLinearNs2022.MatrixLinearNs814 ≤ g.β * sc.T ^ 3 ∧
    coreArithmeticDef_1628 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤ g.β ^ 2 * sc.T ^ 30 := by
  classical
  obtain ⟨⟨-, hW⟩, -⟩ := h_card_lt_hyp
  have h_step_hyp_55652 : sc.T ^ c ≤ g.β := hW.2.2.1
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith only [hT]
  have h_le_hyp_10210 : sc.T ^ 1000 ≤ g.β := le_trans (pow_le_pow_right₀ val_fld_5822 (by omega)) h_step_hyp_55652
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_le_hyp_10210
  have h_ne_zero_hyp_1696 : 0 < g.β := by linarith only [h_le_hyp_2972]
  have h_step_hyp_61836 : 1 ≤ sc.T ^ 60 := one_le_pow₀ val_fld_5822
  have h_lt_hyp_1566 : (k : ℝ) < sc.T ^ 60 + 1 := hk ▸ Nat.ceil_lt_add_one (by positivity)
  have h_le_hyp_13732 : sc.T ^ 60 ≤ (k : ℝ) := hk ▸ Nat.le_ceil _
  have h_le_hyp_1204 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h_le_hyp_5506 : sc.T ^ 61 = sc.T * sc.T ^ 60 := by ring
    nlinarith only [h_lt_hyp_1566, h_le_hyp_5506, hT, h_step_hyp_61836]
  have core_arithmetic_exists_lem_758 : (1 : ℝ) ≤ k := h_step_hyp_61836.trans h_le_hyp_13732
  have h_step_hyp_49662 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank (F := ℚ) (E := L), CombinatoricsGraphNs232.finrank_card_le_lem_2]
  have hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    rw [Fintype.card_prod, h_step_hyp_49662, Nat.cast_mul, mul_comm]
    exact MatrixLinearNs2022.card
  obtain ⟨h_eq_hyp_154, -⟩ := CoreArithmeticNs3166.core_arithmetic_le_lem_6080 (card := Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) (k := k)
    hT h_le_hyp_10210 h_le_hyp_1204 hcard (by positivity) le_rfl
  obtain ⟨h_abs_lt_hyp_38, h_step_hyp_11764, h_mem_hyp_3560⟩ := convex_measure_le_lem_322 hI
  have h_mem_hyp_2336 := card_le_lem_630 hI
  have h_abs_le_hyp_118 : MatrixLinearNs2022.MatrixLinearNs814 = sumDef_546 sc.n MatrixLinearNs2022.b := rfl
  have h_le_hyp_11480 : MatrixLinearNs2022.D₁ = sumIntegralDef_2 sc.n (MatrixLinearNs2022.b (none, MatrixLinearNs2022.τ)) (MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ)) := rfl
  rw [h_abs_le_hyp_118, h_le_hyp_11480]
  have h_le_hyp_5548 : 0 ≤ coreArithmeticDef_1238 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold coreArithmeticDef_1238 coreArithmeticDef_620
    positivity
  have h_sum_hyp_8 : 100 * (k : ℝ) ^ 2 * (g.β * (sc.T ^ 190)⁻¹ + 3) * (g.β * sc.T ^ 2) * sc.T +
      10 * (g.β * sc.T ^ 2) ^ 2 * sc.T + 1 ≤
      coreArithmeticDef_1628 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
        (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold coreArithmeticDef_1628
    linarith only [h_le_hyp_5548]
  set E := coreArithmeticDef_1628 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
    (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k with hE
  set MatrixLinearNs814 := sumDef_546 sc.n MatrixLinearNs2022.b with h_step_hyp_4968
  set D₁ := sumIntegralDef_2 sc.n (MatrixLinearNs2022.b (none, MatrixLinearNs2022.τ)) (MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ)) with h_step_hyp_58758
  set e₁ := g.β * (sc.T ^ 190)⁻¹ with h_step_hyp_2174
  set MatrixLinearNs540 := g.β * sc.T ^ 2 with h_step_hyp_11296
  set s := √MatrixLinearNs814 with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = MatrixLinearNs814 := Real.sq_sqrt h_abs_lt_hyp_38
  have h_le_hyp_7030 : 0 ≤ e₁ := by positivity
  have h_le_hyp_9672 : 1 ≤ sc.T ^ 190 := one_le_pow₀ val_fld_5822
  have h_le_hyp_6024 : e₁ ≤ g.β := by
    rw [h_step_hyp_2174]
    calc g.β * (sc.T ^ 190)⁻¹ ≤ g.β * 1 := by gcongr; exact inv_le_one_of_one_le₀ h_le_hyp_9672
      _ = g.β := mul_one _
  have val_fld_6406 : 1 ≤ sc.T ^ 2 := one_le_pow₀ val_fld_5822
  have h_le_hyp_5542 : 0 ≤ MatrixLinearNs540 := by positivity
  have h_le_hyp_3576 : e₁ ≤ MatrixLinearNs540 := by
    rw [h_step_hyp_11296]; nlinarith only [h_le_hyp_6024, val_fld_6406, h_ne_zero_hyp_1696]
  have h_le_hyp_5322 : 1 ≤ MatrixLinearNs540 * sc.T := by
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_6406) val_fld_5822
  have core_arithmetic_eq_lem_1694 : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
  have h_le_hyp_916 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [core_arithmetic_exists_lem_758]
  have h_le_hyp_6168 : 0 ≤ (k : ℝ) ^ 2 * MatrixLinearNs540 * sc.T := by positivity
  have h_le_hyp_6502 : (s + e₁) ^ 2 ≤ MatrixLinearNs814 + 3 * MatrixLinearNs540 * sc.T * e₁ := by
    have h3 : s * e₁ ≤ MatrixLinearNs540 * sc.T * e₁ := mul_le_mul_of_nonneg_right h_step_hyp_11764 h_le_hyp_7030
    have h4 : e₁ * e₁ ≤ MatrixLinearNs540 * e₁ := mul_le_mul_of_nonneg_right h_le_hyp_3576 h_le_hyp_7030
    have h5 : MatrixLinearNs540 * e₁ * 1 ≤ MatrixLinearNs540 * e₁ * sc.T := mul_le_mul_of_nonneg_left val_fld_5822 (mul_nonneg h_le_hyp_5542 h_le_hyp_7030)
    nlinarith only [hsq, h3, h4, h5]
  have prop_fld_1940 : (k : ℝ) ^ 2 * (3 * MatrixLinearNs540 * sc.T * e₁) ≤ E := by
    have h1 : (k : ℝ) ^ 2 * (3 * MatrixLinearNs540 * sc.T * e₁) ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * MatrixLinearNs540 * sc.T := by
      nlinarith only [h_le_hyp_6168, h_le_hyp_7030]
    have h2 : 0 ≤ 10 * MatrixLinearNs540 ^ 2 * sc.T + 1 := by positivity
    linarith only [h1, h2, h_sum_hyp_8]
  have h_step_hyp_4904 : 0 ≤ E := by
    have h1 : 0 ≤ (k : ℝ) ^ 2 * (3 * MatrixLinearNs540 * sc.T * e₁) := by positivity
    linarith only [h1, prop_fld_1940]
  have h_le_hyp_8260 : E ≤ g.β ^ 2 * sc.T ^ 30 := h_eq_hyp_154
  have hz2 : ∀ v, norm_integral_eq_of_measurable_lem (D.z v) ^ 2 ≤ (s + e₁) ^ 2 := fun v =>
    pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (h_mem_hyp_3560 v) 2
  have matrix_linear_eq_lem_5466 := matrix_linear_ne_zero_lem_48 D (ζ := s + e₁) h_mem_hyp_3560 (p := (0, 1)) (by simp)
  have h_le_hyp_13580 : 0 ≤ D.matrixLinearDef_38.matrix_linear_le_lem_12 := D.matrixLinearDef_38.tendsto_le_lem_40
  have h_le_hyp_1228 : (k : ℝ) ^ 2 * (s + e₁) ^ 2 ≤ (k : ℝ) ^ 2 * MatrixLinearNs814 + E := by
    have := mul_le_mul_of_nonneg_left h_le_hyp_6502 core_arithmetic_eq_lem_1694
    linarith only [this, prop_fld_1940]
  have infPlaceFinPlaceDiscrDef := convex_measure_eq_zero_lem_728 (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1))
  have h_le_hyp_10832 : 0 ≤ (k : ℝ) * (s + e₁) := by positivity
  have h_step_hyp_270 : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ≤ (k : ℝ) * (s + e₁) := by
    by_contra hc
    push_neg at hc
    have h1 := mul_self_lt_mul_self h_le_hyp_10832 hc
    nlinarith only [h1, matrix_linear_eq_lem_5466, h_le_hyp_13580]
  have h_step_hyp_30616 : 3 * norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ≤ E := by
    have h_scheme_hyp_52 : (k : ℝ) * (s + e₁) ≤ (k : ℝ) * (MatrixLinearNs540 * sc.T + e₁) := by
      have : s + e₁ ≤ MatrixLinearNs540 * sc.T + e₁ := by linarith only [h_step_hyp_11764]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h1 : 3 * ((k : ℝ) * (MatrixLinearNs540 * sc.T)) ≤ 300 * ((k : ℝ) ^ 2 * MatrixLinearNs540 * sc.T) := by
      nlinarith only [mul_le_mul_of_nonneg_right h_le_hyp_916 (by positivity : (0 : ℝ) ≤ MatrixLinearNs540 * sc.T), h_le_hyp_6168]
    have h2 : 3 * ((k : ℝ) * e₁) ≤ 100 * ((k : ℝ) ^ 2 * MatrixLinearNs540 * sc.T) * e₁ := by
      have h3 : (k : ℝ) * e₁ ≤ (k : ℝ) ^ 2 * e₁ := mul_le_mul_of_nonneg_right h_le_hyp_916 h_le_hyp_7030
      have h4 : (k : ℝ) ^ 2 * e₁ ≤ (k : ℝ) ^ 2 * (MatrixLinearNs540 * sc.T) * e₁ := by
        have h5 : 0 ≤ (k : ℝ) ^ 2 * e₁ := by positivity
        nlinarith only [h5, h_le_hyp_5322]
      nlinarith only [h3, h4, h_le_hyp_7030, h_le_hyp_6168]
    have core_arithmetic_eq_lem_23628 : 100 * ((k : ℝ) ^ 2 * MatrixLinearNs540 * sc.T) * e₁ + 300 * ((k : ℝ) ^ 2 * MatrixLinearNs540 * sc.T) =
        100 * (k : ℝ) ^ 2 * (e₁ + 3) * MatrixLinearNs540 * sc.T := by ring
    have h7 : 0 ≤ 10 * MatrixLinearNs540 ^ 2 * sc.T + 1 := by positivity
    nlinarith only [h_step_hyp_270, h_scheme_hyp_52, h1, h2, core_arithmetic_eq_lem_23628, h7, h_sum_hyp_8]
  refine ⟨fun v => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (hz2 v) core_arithmetic_eq_lem_1694
    linarith only [this, h_le_hyp_1228, h_le_hyp_8260]
  · linarith only [h_mem_hyp_2336, h_le_hyp_8260]
  · linarith only [matrix_linear_eq_lem_5466, h_le_hyp_1228, h_mem_hyp_2336, h_le_hyp_8260, h_step_hyp_4904]
  · linarith only [h_step_hyp_30616, h_le_hyp_8260]
  · have : MatrixLinearNs540 * sc.T = g.β * sc.T ^ 3 := by rw [h_step_hyp_11296]; ring
    linarith only [h_step_hyp_11764, this]
  · exact h_le_hyp_8260

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1452
