import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34

theorem core_arithmetic_eq_lem_17238 : IsCoreArithmeticEqPred2602 := by
  intro core_arithmetic_prop_lem_3032 h_step_hyp_32352 A d n K hK σ _ _ Z a b y y' e e' i i' c c' hF hy hy' hi hi' hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_step_hyp_10942, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_34740, hNM, -, -, h_le_hyp_2146, -, -⟩ :=
    core_arithmetic_prop_lem_3032.rep
  have hL := h_step_hyp_32352 K hK
  have hπ := hK.normDef_24.1
  have hμ := hK.core_arithmetic_le_lem_5734
  have h_le_hyp_4226 := hK.coreArithmeticDef_1400.2.1
  have h_eq_hyp_1646 := hK.coreArithmeticDef_1400.1
  have h_step_hyp_13680 : 0 ≤ (c : ℝ) * K.μ := mul_nonneg (Nat.cast_nonneg c) hμ
  have h_le_hyp_2384 : 0 ≤ (c' : ℝ) * K.μ := mul_nonneg (Nat.cast_nonneg c') hμ
  have h_le_hyp_9902 : 0 ≤ K.S.mvpoly_poly_eq_lem_4 := Real.sqrt_nonneg _
  have h_eq_hyp_1724 := hK.core_arithmetic_le_lem_2354
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.witt_subspace_le_of_submodule_lem_4 (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.convex_measure_le_lem_26 59
    push_cast at h₁
    linarith
  have h_card_lt_hyp : (c : ℝ) * K.μ + c' * K.μ + 0 + K.S.coreArithmeticDef_1400 < K.S.W.card := by
    refine hK.card_le_lem_334 ?_
    calc (c : ℝ) * K.μ + c' * K.μ + 0 + K.S.coreArithmeticDef_1400 ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have h_card_lt_hyp_20 : (c : ℝ) * K.μ + 0 < K.S.W.card := by
    refine lt_of_le_of_lt ?_ h_card_lt_hyp
    linarith
  have h_card_lt_hyp_14 : (c' : ℝ) * K.μ + 0 < K.S.W.card := by
    refine lt_of_le_of_lt ?_ h_card_lt_hyp
    linarith
  have h_step_hyp_9322 : 1 ≤ K.Q := le_trans (by norm_num) hK.prop_fld_278
  have h_le_hyp_11872 : c ≤ K.Q ^ 60 := le_trans (Nat.le_add_right c c') (hc.trans (pow_le_pow_right₀ h_step_hyp_9322 (by norm_num)))
  have h_le_hyp_10978 : c' ≤ K.Q ^ 60 := le_trans (Nat.le_add_left c' c) (hc.trans (pow_le_pow_right₀ h_step_hyp_9322 (by norm_num)))
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := hL.low c y hy.1 h_le_hyp_11872
  have h_eq_hyp_1262 := hL.low c' y' hy'.1 h_le_hyp_10978
  have hp : ∀ j : ℕ, 10 ≤ j → 10 * K.π ≤ (j : ℝ) * K.π := fun j hj =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have r : MatrixLinearCommNs K.S Z a y e (10 * K.π) (c * K.μ) :=
    h_step_hyp_10942 K.S Z (fun P E => K.S.ζ P E a) y e _ _ e _ _ hy.2 le_rfl (hp i hi) le_rfl
  have r' : MatrixLinearCommNs K.S Z b y' e' (10 * K.π) (c' * K.μ) :=
    h_step_hyp_10942 K.S Z (fun P E => K.S.ζ P E b) y' e' _ _ e' _ _ hy'.2 le_rfl (hp i' hi') le_rfl
  have hD := h_step_hyp_34740 K.S Z a b y y' e e' _ _ _ _ r r' polynomial_rings_le_of_mvpoly_poly_lem_152 h_eq_hyp_1262 hF h_card_lt_hyp
  have hN := hNM K.S Z a y e _ _ _ r hF h_card_lt_hyp_20
  have hN' := hNM K.S Z b y' e' _ _ _ r' hF h_card_lt_hyp_14
  have hI := h_le_hyp_2146 K.S Z a b y y' e e' _ _ _ _ r r' polynomial_rings_le_of_mvpoly_poly_lem_152 h_eq_hyp_1262 hF h_card_lt_hyp
  have matrix_linear_eq_zero_lem_1192 : 0 ≤ e' := (abs_nonneg _).trans hN'.2.2
  have hny : norm_integral_eq_of_measurable_lem y ≤ tac_step_4 K.S a 0 + e := by linarith [(abs_le.1 hN.1).2]
  refine ⟨hD.1.trans (by linarith), ?_, hN.2.1, hN.2.2, ?_⟩
  · refine hI.trans ?_
    have h₁ : e' * norm_integral_eq_of_measurable_lem y ≤ e' * (tac_step_4 K.S a 0 + e) := mul_le_mul_of_nonneg_left hny matrix_linear_eq_zero_lem_1192
    have h₂ : K.S.mvpoly_poly_eq_lem_4 ^ 2 / 2 ≤ 1 := by nlinarith
    nlinarith
  · simp [tac_step_4, polynomialRingsDef_1168]

end Arithmetic2.E.CoreArithmeticNs3364
