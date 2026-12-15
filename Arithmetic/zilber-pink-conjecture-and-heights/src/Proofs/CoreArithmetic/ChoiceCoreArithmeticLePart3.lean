module
public import Proofs.CoreArithmetic.ChoiceCoreArithmeticEqPart2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.Choice
open Log2 CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)

variable {k : PolynomialRingsPointsNs} {linear_recurrence_eq_lem_844 : TensorLiouvilleStruct10} {P : CombinatoricsGraphNs} {g : CoreArithmeticStruct430} (h : Choice k linear_recurrence_eq_lem_844 P g)
include h

theorem core_arithmetic_le_lem_94 : 1 ≤ P.C₀ := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_5742 : 32 * (linear_recurrence_eq_lem_844.x + 1 + 1) * (P.C₀ + linear_recurrence_eq_lem_844.β) ≤ P.C₀' := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_5916 : linear_recurrence_eq_lem_844.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_306 : P.Δ ≤ P.v₀ * 2 ^ P.T := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_2382 : 0 < P.n := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_2118 : P.n ≤ P.T := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_1870 : 256 * linear_recurrence_eq_lem_844.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_5120 : 512 * linear_recurrence_eq_lem_844.C ^ 2 ≤ P.C₀ := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_310 : 256 * linear_recurrence_eq_lem_844.C ^ 2 * (linear_recurrence_eq_lem_844.x + 2) * (P.C₀ + linear_recurrence_eq_lem_844.β) ≤ P.C₀' := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_4272 : (P.C₀ + P.C₀' + linear_recurrence_eq_lem_844.β) * P.n ≤ P.D := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_728 : (P.T + P.T + P.T) ^ linear_recurrence_eq_lem_844.C₂ ≤ 2 ^ (P.l + 1) := by
  refine core_arithmetic_le_lem_5160 ((Choice.core_arithmetic_eq_lem_12754 h).pow _) (CoreArithmeticNs3500.core_arithmetic_eq_lem_12598 _) ?_
  have := (Choice.lin h).l; omega
theorem core_arithmetic_le_lem_3762 : (card P.IsMatrixLinearExistsPred280 * card (P.tensorLiouvilleDef_178 k) + (P.π + (P.CombinatoricsGraphNs470 + (P.ArtinGaloisNs2632 * 2 + P.matrix_linear_prop_lem_860)))) * 2 ^ (P.l + 1) ≤ P.v := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_4026 : 2 ^ (3 * P.T / 4 + linear_recurrence_eq_lem_844.C₂) * 2 ^ (P.l + 1) ≤ P.v := by
  refine core_arithmetic_le_lem_5160 (CoreArithmeticNs3786.mul (CoreArithmeticNs3786.core_arithmetic_eq_lem_12598 _) (CoreArithmeticNs3786.core_arithmetic_eq_lem_12598 _)) (Choice.tensorPower h).v.lo ?_
  have := (Choice.sc h).IsValIffPred12; tac_step_8 h
theorem core_arithmetic_le_lem_2336 : linear_recurrence_eq_lem_844.C₂ * P.v₀ ≤ P.v := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_2308 : linear_recurrence_eq_lem_844.C₂ * P.v ≤ 2 ^ P.T := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_4278 : (P.T + P.T + P.T) ^ linear_recurrence_eq_lem_844.C₂ ≤ P.tensorLiouvilleDef_56 k := by
  refine core_arithmetic_le_lem_5160 ((Choice.core_arithmetic_eq_lem_12754 h).pow _) Choice.core_arithmetic_eq_lem_7226 ?_
  have := (Choice.lin h).l; omega
theorem core_arithmetic_le_lem_4502 : (P.W₀ + P.CoreArithmeticNs632) * P.tensorLiouvilleDef_56 k ≤ P.v := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_3508 : 2 ^ (3 * P.T / 4 + linear_recurrence_eq_lem_844.C₂) * P.tensorLiouvilleDef_56 k ≤ P.v := by
  refine core_arithmetic_le_lem_5160 (CoreArithmeticNs3786.mul (CoreArithmeticNs3786.core_arithmetic_eq_lem_12598 _) (Choice.core_arithmetic_eq_lem_24236 h)) (Choice.tensorPower h).v.lo ?_
  have := (Choice.sc h).IsValIffPred12; tac_step_8 h
theorem core_arithmetic_le_lem_5934 : P.IsCoreArithmeticLePred110 ≤ P.T := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_1500 : P.IsCoreArithmeticLePred110 ^ 2 ≤ P.z ^ linear_recurrence_eq_lem_844.e' := by
  exact core_arithmetic_le_lem_5160 ((Choice.tensorPower h).IsCoreArithmeticLePred110.up.pow 2) ((Choice.tensorPower h).z.lo.pow _) (Choice.sc h).τ
theorem core_arithmetic_le_lem_2868 : linear_recurrence_eq_lem_844.C₃ ≤ P.z := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_4816 : (Nat.log 2 P.T + 2) ^ linear_recurrence_eq_lem_844.C₃ ≤ P.lam := by
  exact core_arithmetic_le_lem_5160 ((Choice.core_arithmetic_eq_lem_9118 h).pow _) (Choice.tensorPower h).lam.lo (Choice.sc h).ζ
theorem core_arithmetic_le_lem_3286 : linear_recurrence_eq_lem_844.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_2686 : P.W₃ * 2 ^ (2 * P.IsCoreArithmeticLePred110) * (P.IsCoreArithmeticLePred110 + 1) ≤ P.v := by
  refine core_arithmetic_le_lem_5160 (CoreArithmeticNs3786.mul (CoreArithmeticNs3786.mul (Choice.tensorPower h).W₃.up (CoreArithmeticNs3786.core_arithmetic_eq_lem_12598 _)) (CoreArithmeticNs3786.add (Choice.tensorPower h).IsCoreArithmeticLePred110.up CoreArithmeticNs3786.mvpoly_poly_eq_lem))
    (Choice.tensorPower h).v.lo ?_
  have := (Choice.sc h).w₃; tac_step_8 h
theorem core_arithmetic_le_lem_648 : 2 ^ (P.T / 2 + 2 * P.IsCoreArithmeticLePred110 + P.kt) * P.T ^ linear_recurrence_eq_lem_844.C₃ ≤ P.v := by
  have hτ : linear_recurrence_eq_lem_844.C₃ * (g.τ + 16) ≤ linear_recurrence_eq_lem_844.C₃ * (2 * g.τ) := Nat.mul_le_mul_left _ (by tac_step_8 h)
  refine core_arithmetic_le_lem_5160 (CoreArithmeticNs3786.mul (CoreArithmeticNs3786.core_arithmetic_eq_lem_12598 _) ((Choice.core_arithmetic_eq_lem_2012 h).pow _)) (Choice.tensorPower h).v.lo ?_
  have := (Choice.sc h).IsValIffPred12; have := (Choice.sc h).kt; tac_step_8 h
theorem core_arithmetic_le_lem_2076 : linear_recurrence_eq_lem_844.C₃ * P.v₀ ≤ P.v := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_638 : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_6374 : 2 ≤ P.IsCoreArithmeticLePred110 := by
  tac_step_12 h; tac_step_18 h

end PlacedTensorLiouville.PlaquetteModels.Choice
