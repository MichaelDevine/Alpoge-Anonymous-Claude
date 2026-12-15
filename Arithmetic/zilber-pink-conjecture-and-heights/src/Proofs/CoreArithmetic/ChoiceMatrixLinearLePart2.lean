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

theorem matrix_linear_le_lem_2040 : 1 ≤ P.I₁ := by
  tac_step_8 h
theorem polynomial_rings_le_lem_1078 : 0 + 3 ≤ 2 ^ P.I₁ := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_1400 : 1 ≤ P.Co := by
  exact h.tensorPower.Co.lo.nat_deg_exists_lem_2
theorem core_arithmetic_le_lem_2942 : k.K * P.Co ≤ P.IsArtinGaloisExistsPred436 := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_1704 : k.n₀ * (P.Co + P.IsArtinGaloisExistsPred436) ^ 3 ≤ P.no := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_6436 : P.no ∣ 2 ^ (P.l + 1) := by
  rw [show P.no = _ from h.tensorPower.no]; exact pow_dvd_pow 2 (by tac_step_8 h)
theorem core_arithmetic_le_lem_3714 : k.K * P.no ≤ 2 ^ (P.l + 1) := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_4550 : k.K * (P.Co + P.IsArtinGaloisExistsPred436) * P.no ≤ P.D₁ := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_5488 : 1 ≤ P.γ₁ := by
  exact h.tensorPower.γ₁.lo.nat_deg_exists_lem_2
theorem core_arithmetic_le_lem_2474 : P.γ₁ ≤ 2 ^ P.I₁ := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_6670 : 6561 + k.a * P.I₁ < 2 ^ P.val_fld_2772 := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_5788 : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1) := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_6556 : 6561 + k.a * P.I₁ + P.val_fld_2772 ≤ P.q₁ := by
  tac_step_8 h
theorem core_arithmetic_le_lem_3056 : 0 + k.a + 1000 ≤ P.q₁ := by
  have := h.sc.IsValIffPred12; tac_step_8 h
theorem core_arithmetic_le_lem_962 : P.l + 1 ≤ P.q₁ := by
  tac_step_8 h
theorem core_arithmetic_le_lem_6764 : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.matrix_linear_prop_lem_860) ≤ P.y := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_6744 : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T' := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_5412 : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁ := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_922 :
    P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * matrixLinearDef_900 (2 ^ (P.l + 1))) + 3) + P.s ≤ P.val_fld_5096 := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_eq_lem_21712 : (tensorLiouvilleDef_166 k.K P.Co P.IsArtinGaloisExistsPred436 (P.l + 1)).MatrixLinearNs364 P.val_fld_5096 (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁ := by
  have hK := h.K
  have e₁ : CoreArithmeticNs3500 (P.Co * 2 ^ (P.l + 1) / k.K) (2 * g.A₁ + 2 * g.ζ + (P.l + 1) - g.ν) :=
    CoreArithmeticNs3500.core_arithmetic_eq_lem_300 (CoreArithmeticNs3500.mul h.tensorPower.Co.lo (CoreArithmeticNs3500.core_arithmetic_eq_lem_12598 _)) h.core_arithmetic_eq_lem_25684.K (by omega) (by tac_step_8 h)
  have e₂ : CoreArithmeticNs3500 (P.IsArtinGaloisExistsPred436 * 2 ^ (P.l + 1) / k.K) (4 * g.A₁ + 3 * g.ζ + (P.l + 1) - g.ν) :=
    CoreArithmeticNs3500.core_arithmetic_eq_lem_300 (CoreArithmeticNs3500.mul h.tensorPower.IsArtinGaloisExistsPred436.lo (CoreArithmeticNs3500.core_arithmetic_eq_lem_12598 _)) h.core_arithmetic_eq_lem_25684.K (by omega) (by tac_step_8 h)
  simp only [TensorLiouvilleNs32.MatrixLinearNs364, tensorLiouvilleDef_166]
  constructor <;> (tac_step_12 h; tac_step_18 h)
theorem core_arithmetic_le_lem_5192 : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.matrix_linear_prop_lem_860) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.IsMatrixLinearExistsPred280) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁) := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_1694 : 1 ≤ P.y := by
  exact h.tensorPower.y.lo.nat_deg_exists_lem_2
theorem CoreArithmeticNs646 : 0 < P.D₁ := by
  exact h.tensorPower.D₁.lo.nat_deg_exists_lem_2
theorem MatrixLinearNs96 : P.D₁ ≤ P.D := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_108 : P.h ≤ P.val_fld_5096 := by
  tac_step_12 h; tac_step_18 h
theorem submoduleMatrixDef : P.val_fld_5096 ≤ P.val_fld_4052 := by
  tac_step_12 h; tac_step_18 h

theorem sum_le_lem_8 : 0 < P.q := by
  exact h.tensorPower.q.lo.nat_deg_exists_lem_2
theorem sqrtNormIntegralDef : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_1308 : (P.H + 1) * P.π + P.ArtinGaloisNs2632 * 2 + P.matrix_linear_prop_lem_860 ≤ 2 ^ P.T := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_2090 : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.CombinatoricsGraphNs470 := by
  have hq : CoreArithmeticNs3786 (Nat.log 2 P.q + 1) g.ν := h.small (by have := h.tensorPower.q.up.log_le_lem_222; tac_step_8 h)
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_6338 : P.CombinatoricsGraphNs470 ≤ (P.H + 1) * P.π := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_4034 : P.H + 1 ≤ 2 ^ P.b := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_1406 : P.b ≤ P.T := by
  tac_step_8 h
theorem MatrixLinearNs2180 : 10 ^ 8 ≤ P.T := by
  tac_step_12 h; tac_step_18 h
theorem mvpoly_poly_eq_lem_1986 : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T := by
  tac_step_12 h; tac_step_18 h
theorem polynomial_rings_eq_lem_4406 : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.ArtinGaloisNs2632 * 2 ^ P.T) := by
  tac_step_12 h; tac_step_18 h
theorem polynomial_rings_eq_lem_3516 : card (P.tensorLiouvilleDef_178 k) ≤ 2 ^ P.T := by
  tac_step_12 h; tac_step_18 h
theorem polynomial_rings_exists_lem_690 : (P.k₀ + k.e * P.I₁ + P.ArtinGaloisNs2632 + P.matrix_linear_prop_lem_860 + (P.H + 1) * (P.π + card P.IsMatrixLinearExistsPred280 *
      (2 ^ (k.a * P.I₁ + 1) + card (P.tensorLiouvilleDef_64 k) + card (P.tensorLiouvilleDef_178 k)) + 1)) *
      (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.val_fld_2772 +
        (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.wittSubspaceDef_1026 := by
  tac_step_12 h; tac_step_18 h
theorem core_arithmetic_le_lem_4402 : P.wittSubspaceDef_1026 ≤ 2 ^ P.T := by
  tac_step_12 h; tac_step_18 h

end PlacedTensorLiouville.PlaquetteModels.Choice
