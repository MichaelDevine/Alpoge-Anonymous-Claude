module

public import Proofs.CoreArithmetic.ChoiceCoreArithmeticEq

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.Choice
open Log2 CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)

variable {k : PolynomialRingsPointsNs} {linear_recurrence_eq_lem_844 : TensorLiouvilleStruct10} {P : CombinatoricsGraphNs} {g : CoreArithmeticStruct430} (h : Choice k linear_recurrence_eq_lem_844 P g)
include h

theorem core_arithmetic_le_lem_4728 : 1 ≤ P.I₂ := by tac_step_8 h
theorem core_arithmetic_le_lem_2850 : P.α k + 3 ≤ 2 ^ P.I₂ := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_3670 : 1 ≤ P.MatrixLinearNs356 := h.tensorPower.MatrixLinearNs356.lo.nat_deg_exists_lem_2
theorem core_arithmetic_le_lem_3792 : k.K * P.MatrixLinearNs356 ≤ P.val_fld_4370 := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_5312 : k.n₀ * (P.MatrixLinearNs356 + P.val_fld_4370) ^ 3 ≤ P.core_arithmetic_eq_lem_18448 := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_5848 : P.core_arithmetic_eq_lem_18448 ∣ 2 ^ P.l₂ := by
  rw [h.tensorPower.core_arithmetic_eq_lem_18448]
  exact pow_dvd_pow _ (by tac_step_8 h)
theorem core_arithmetic_le_lem_5370 : k.K * P.core_arithmetic_eq_lem_18448 ≤ 2 ^ P.l₂ := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_5186 : k.K * (P.MatrixLinearNs356 + P.val_fld_4370) * P.core_arithmetic_eq_lem_18448 ≤ P.D₁ := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_2266 : 1 ≤ P.γ₂ := h.tensorPower.γ₂.lo.nat_deg_exists_lem_2
theorem core_arithmetic_le_lem_6098 : P.γ₂ ≤ 2 ^ P.I₂ := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_1468 : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.prop_fld_1892 := by
  rw [h.lin.prop_fld_1892]
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_5274 : 1 ≤ P.y₂ k := h.core_arithmetic_eq_lem_9806.nat_deg_exists_lem_2
theorem core_arithmetic_le_lem_3478 : card (P.tensorLiouvilleDef_78 k) ≤ P.y₂ k := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_2594 : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂ := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_488 : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_6274 : P.c₂ + P.W₀ * 2 ^ P.T * P.tensorLiouvilleDef_186 k * (4 * (k.K * 2 ^ P.l₂ * matrixLinearDef_900 (2 ^ P.l₂)) + 3) + P.s ≤ P.val_fld_4052 := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_eq_lem_4596 : (tensorLiouvilleDef_166 k.K P.MatrixLinearNs356 P.val_fld_4370 P.l₂).MatrixLinearNs364 P.val_fld_4052 (P.W₀ * 2 ^ P.T * P.tensorLiouvilleDef_186 k) P.σ₂ := by
  have : CoreArithmeticNs3500 (P.MatrixLinearNs356 * 2 ^ P.l₂ / k.K) (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ + P.l₂ - g.ν) :=
    (h.tensorPower.MatrixLinearNs356.lo.mul (.core_arithmetic_eq_lem_12598 _)).core_arithmetic_eq_lem_300 h.core_arithmetic_eq_lem_25684.K h.K (by tac_step_8 h)
  have : CoreArithmeticNs3500 (P.val_fld_4370 * 2 ^ P.l₂ / k.K) (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ + P.l₂ - g.ν) :=
    (h.tensorPower.val_fld_4370.lo.mul (.core_arithmetic_eq_lem_12598 _)).core_arithmetic_eq_lem_300 h.core_arithmetic_eq_lem_25684.K h.K (by tac_step_8 h)
  simp only [TensorLiouvilleNs32.MatrixLinearNs364, tensorLiouvilleDef_166]
  tac_step_12 h
  constructor <;> tac_step_18 h
theorem core_arithmetic_le_lem_336 :
    2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.tensorLiouvilleDef_78 k) * 2 ^ P.T₂)) ≤ P.val_fld_6396 * (2 ^ (k.a * P.I₂ + 1) * P.γ₂) := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_4968 : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.val_fld_5202 * 2 ^ (k.a * P.I₂ + 1) := by
  tac_step_12 h
  tac_step_18 h
theorem abs_le_lem_1948 : ∀ b, 2 * (P.convexMeasureDef_660 b * (2 ^ (k.a * P.I₂ + 1) + card (P.tensorLiouvilleDef_142 k)) + P.tensorLiouvilleDef_118 k + 1) ≤ 2 ^ P.Λ := by
  tac_step_12 h
  rintro (_ | _) <;> simp only [CombinatoricsGraphNs.convexMeasureDef_660, Bool.cond_false, Bool.cond_true] <;> tac_step_18 h
theorem core_arithmetic_le_lem_6042 : P.tensorLiouvilleDef_186 k < 2 ^ P.Λ := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_2172 : P.q₂ k ≤ 2 ^ P.Λ := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_2844 : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.CoreArithmeticNs632 * 2 ^ P.T) := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_4686 : (P.W₀ + P.CoreArithmeticNs632 + 1) * P.T ^ 5 ≤ P.x₂ := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_644 : P.x₂ ≤ 2 ^ P.T := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_6394 : P.W₀ * P.tensorLiouvilleDef_186 k ≤ 2 ^ P.T := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_4148 : P.c + P.schemesCurvesDef_666 k * 2 ^ P.T ≤ P.c₂ := by
  tac_step_12 h
  tac_step_18 h

theorem convexMeasureDef_34 : P.D₁ * P.tensorLiouvilleDef_84 k + P.tensorLiouvilleDef_84 k < 2 ^ P.d := by
  tac_step_12 h
  tac_step_18 h
theorem deriv_eq_lem_18 : 2 ^ P.d ≤ P.D := h.tensorPower.D.lo
theorem combinatorics_graph_eq_lem_46 : card (P.tensorLiouvilleDef_142 k) + (P.tensorLiouvilleDef_188 k + 1) * (P.d + 1) + 3 ≤ P.IsCoreArithmeticLePred110 := by
  have := h.core_arithmetic_eq_lem_4132
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_3474 : 2 * P.tensorLiouvilleDef_34 ≤ P.W₃ * 2 ^ (2 * P.IsCoreArithmeticLePred110) := by
  have := h.sc.w₃
  exact core_arithmetic_le_lem_5160 (CoreArithmeticNs3786.IsCoreArithmeticEqPred2.mul h.core_arithmetic_eq_lem_536) (h.tensorPower.W₃.lo.mul (.core_arithmetic_eq_lem_12598 _)) (by tac_step_8 h)
theorem combinatorics_graph_eq_lem_3330 : P.c + (P.schemesCurvesDef_666 k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.tensorLiouvilleDef_34 * P.IsCoreArithmeticLePred110 + 1) * 2 ^ P.T + P.s ≤ P.val_fld_4052 := by
  have := h.core_arithmetic_eq_lem_20564
  tac_step_12 h
  tac_step_18 h

end PlacedTensorLiouville.PlaquetteModels.Choice
