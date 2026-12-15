import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70

theorem core_arithmetic_eq_lem_17238 : IsCoreArithmeticEqPred2602 := by
  intro h_step_hyp_55342 h_eq_hyp_4872 h_step_hyp_24776 h_step_hyp_48850 h_step_hyp_32352 A n K hK 𝒜 σ _ _ _ _ Z w a b y y' e e' i i' c c' hF hy hy'
    hi hi' hc
  have hμ := hK.core_arithmetic_le_lem_5734
  have h_le_hyp_4226 := hK.core_arithmetic_le_lem_1576
  have h_le_hyp_9902 : 0 ≤ K.S.mvpoly_poly_eq_lem_4 := Real.sqrt_nonneg _
  have h_eq_hyp_1724 := hK.core_arithmetic_le_lem_2354
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.witt_subspace_le_of_submodule_lem_4 (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.convex_measure_le_lem_26 59
    push_cast at h₁
    linarith
  have h_card_lt_hyp : (c : ℝ) * K.μ + c' * K.μ + K.S.coreArithmeticDef_1400 < K.S.card := by
    refine hK.card_le_lem_334 ?_
    calc (c : ℝ) * K.μ + c' * K.μ + K.S.coreArithmeticDef_1400 ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have h_le_hyp_11786 : c + c' ≤ K.Q ^ 200 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [hK.prop_fld_278]) (by norm_num))
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := (h_step_hyp_32352 K hK).low c y hy.1 (le_trans (Nat.le_add_right c c') h_le_hyp_11786)
  have h_eq_hyp_1262 := (h_step_hyp_32352 K hK).low c' y' hy'.1 (le_trans (Nat.le_add_left c' c) h_le_hyp_11786)
  have hπ := hK.normDef_24.1
  have lower : ∀ (d : σ × Fin n → ℝ≥0) (x : A.M.F) (f : ℝ) (j m : ℕ), 10 ≤ j → K.CoreArithmeticNs3162 Z w d x f j m →
      K.S.MatrixLinearCommNs Z w d x f ((10 : ℕ) * K.π) (m * K.μ) := by
    intro d x f j m hj hx
    refine (h_step_hyp_55342 K.S).mono hx.2 le_rfl fun P hP hR => (h_step_hyp_24776 K.S P Z w d x f _ hP hR).sum_ne_zero_of_abs_lem x f _
      (by simp) ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have hM := h_step_hyp_48850 K.S Z w a b y y' e e' _ _ _ hF polynomial_rings_le_of_mvpoly_poly_lem_152 h_eq_hyp_1262 (lower a y e i c hi hy)
    (lower b y' e' i' c' hi' hy') h_card_lt_hyp
  refine ⟨hM.1.trans (by linarith), hM.2.1.trans (by nlinarith), hM.2.2.1, hM.2.2.2.2,
    (h_eq_hyp_4872 K.S a b).2.2⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
