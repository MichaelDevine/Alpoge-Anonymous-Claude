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

theorem core_arithmetic_le_lem_94 : 1 ≤ P.C₀ := h.tensorPower.C₀.lo.nat_deg_exists_lem_2
theorem core_arithmetic_le_lem_5742 : 32 * (linear_recurrence_eq_lem_844.x + 1 + 1) * (P.C₀ + linear_recurrence_eq_lem_844.β) ≤ P.C₀' := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_5916 : linear_recurrence_eq_lem_844.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_306 : P.Δ ≤ P.v₀ * 2 ^ P.T := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_2382 : 0 < P.n := h.tensorPower.n.lo.nat_deg_exists_lem_2
theorem core_arithmetic_le_lem_2118 : P.n ≤ P.T := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_1870 : 256 * linear_recurrence_eq_lem_844.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_5120 : 512 * linear_recurrence_eq_lem_844.C ^ 2 ≤ P.C₀ := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_310 : 256 * linear_recurrence_eq_lem_844.C ^ 2 * (linear_recurrence_eq_lem_844.x + 2) * (P.C₀ + linear_recurrence_eq_lem_844.β) ≤ P.C₀' := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_4272 : (P.C₀ + P.C₀' + linear_recurrence_eq_lem_844.β) * P.n ≤ P.D := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_728 : (P.T + P.T + P.T) ^ linear_recurrence_eq_lem_844.C₂ ≤ 2 ^ (P.l + 1) := core_arithmetic_le_lem_5160 (h.core_arithmetic_eq_lem_12754.pow _) (.core_arithmetic_eq_lem_12598 _) (by rw [h.lin.l]; omega)
theorem core_arithmetic_le_lem_3762 : (card P.IsMatrixLinearExistsPred280 * card (P.tensorLiouvilleDef_178 k) + (P.π + (P.CombinatoricsGraphNs470 + (P.ArtinGaloisNs2632 * 2 + P.matrix_linear_prop_lem_860)))) * 2 ^ (P.l + 1) ≤ P.v := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_4026 : 2 ^ (3 * P.T / 4 + linear_recurrence_eq_lem_844.C₂) * 2 ^ (P.l + 1) ≤ P.v := by
  have := h.sc.IsValIffPred12
  exact core_arithmetic_le_lem_5160 ((CoreArithmeticNs3786.core_arithmetic_eq_lem_12598 _).mul (.core_arithmetic_eq_lem_12598 _)) h.tensorPower.v.lo (by tac_step_8 h)
theorem core_arithmetic_le_lem_2336 : linear_recurrence_eq_lem_844.C₂ * P.v₀ ≤ P.v := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_2308 : linear_recurrence_eq_lem_844.C₂ * P.v ≤ 2 ^ P.T := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_4278 : (P.T + P.T + P.T) ^ linear_recurrence_eq_lem_844.C₂ ≤ P.tensorLiouvilleDef_56 k := core_arithmetic_le_lem_5160 (h.core_arithmetic_eq_lem_12754.pow _) core_arithmetic_eq_lem_7226 (by rw [h.lin.l]; omega)
theorem core_arithmetic_le_lem_4502 : (P.W₀ + P.CoreArithmeticNs632) * P.tensorLiouvilleDef_56 k ≤ P.v := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_3508 : 2 ^ (3 * P.T / 4 + linear_recurrence_eq_lem_844.C₂) * P.tensorLiouvilleDef_56 k ≤ P.v := by
  have := h.sc.IsValIffPred12
  exact core_arithmetic_le_lem_5160 ((CoreArithmeticNs3786.core_arithmetic_eq_lem_12598 _).mul h.core_arithmetic_eq_lem_24236) h.tensorPower.v.lo (by tac_step_8 h)
theorem core_arithmetic_le_lem_5934 : P.IsCoreArithmeticLePred110 ≤ P.T := by tac_step_8 h
theorem core_arithmetic_le_lem_1500 : P.IsCoreArithmeticLePred110 ^ 2 ≤ P.z ^ linear_recurrence_eq_lem_844.e' := core_arithmetic_le_lem_5160 (h.tensorPower.IsCoreArithmeticLePred110.up.pow _) (h.tensorPower.z.lo.pow _) h.sc.τ
theorem core_arithmetic_le_lem_2868 : linear_recurrence_eq_lem_844.C₃ ≤ P.z := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_4816 : (Nat.log 2 P.T + 2) ^ linear_recurrence_eq_lem_844.C₃ ≤ P.lam := core_arithmetic_le_lem_5160 (h.core_arithmetic_eq_lem_9118.pow _) h.tensorPower.lam.lo h.sc.ζ
theorem core_arithmetic_le_lem_3286 : linear_recurrence_eq_lem_844.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_2686 : P.W₃ * 2 ^ (2 * P.IsCoreArithmeticLePred110) * (P.IsCoreArithmeticLePred110 + 1) ≤ P.v := by
  have := h.sc.w₃
  exact core_arithmetic_le_lem_5160 ((h.tensorPower.W₃.up.mul (.core_arithmetic_eq_lem_12598 _)).mul (h.tensorPower.IsCoreArithmeticLePred110.up.add .mvpoly_poly_eq_lem)) h.tensorPower.v.lo (by tac_step_8 h)
theorem core_arithmetic_le_lem_648 : 2 ^ (P.T / 2 + 2 * P.IsCoreArithmeticLePred110 + P.kt) * P.T ^ linear_recurrence_eq_lem_844.C₃ ≤ P.v := by
  have := h.sc.IsValIffPred12
  have := h.sc.kt
  exact core_arithmetic_le_lem_5160 ((CoreArithmeticNs3786.core_arithmetic_eq_lem_12598 _).mul ((h.core_arithmetic_eq_lem_12754.core_arithmetic_le_lem_78 (by omega)).pow _)) h.tensorPower.v.lo (by tac_step_8 h)
theorem core_arithmetic_le_lem_2076 : linear_recurrence_eq_lem_844.C₃ * P.v₀ ≤ P.v := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_638 : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_6374 : 2 ≤ P.IsCoreArithmeticLePred110 := by tac_step_8 h

end PlacedTensorLiouville.PlaquetteModels.Choice
