module

public import Proofs.CoreArithmetic.ChoiceSmall

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.Choice
open Log2 CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)

variable {k : PolynomialRingsPointsNs} {linear_recurrence_eq_lem_844 : TensorLiouvilleStruct10} {P : CombinatoricsGraphNs} {g : CoreArithmeticStruct430} (h : Choice k linear_recurrence_eq_lem_844 P g)
include h

theorem core_arithmetic_eq_lem_18382 : CoreArithmeticNs3786 P.n₁ (g.Γ + g.p + P.T + g.ν) := by
  unfold CombinatoricsGraphNs.n₁
  tac_step_28 h
  tac_step_2 h
theorem core_arithmetic_eq_lem_11636 : CoreArithmeticNs3500 P.n₁ (g.Γ + g.p + P.T) := by
  have : CoreArithmeticNs3500 (0 + 3) 0 := .core_arithmetic_le_lem_112 (by omega)
  unfold CombinatoricsGraphNs.n₁
  tac_step_28 h
  tac_step_16 h
theorem core_arithmetic_eq_lem_2890 : CoreArithmeticNs3786 (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1) + 60 * g.ν) := by
  unfold CombinatoricsGraphNs.y₂
  tac_step_28 h
  tac_step_2 h
theorem core_arithmetic_eq_lem_9806 : CoreArithmeticNs3500 (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1)) := by
  have : CoreArithmeticNs3500 (k.a * P.I₁ + 2) 0 := .core_arithmetic_le_lem_112 (by omega)
  have : CoreArithmeticNs3500 P.q₁ 0 := .core_arithmetic_le_lem_112 (by tac_step_8 h)
  have := CoreArithmeticNs3500.matrixLinearDef_900 (2 ^ (P.l + 1))
  unfold CombinatoricsGraphNs.y₂
  tac_step_28 h
  tac_step_16 h
theorem core_arithmetic_eq_lem_15356 : CoreArithmeticNs3786 (P.tensorLiouvilleDef_68 k) (g.A₁ + g.Γ + (P.l + 1) + 10 * g.ν) := by
  unfold CombinatoricsGraphNs.tensorLiouvilleDef_68
  tac_step_28 h
  tac_step_2 h

theorem core_arithmetic_eq_lem_11156 : CoreArithmeticNs3786 (P.n₂ k) (g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  have := h.core_arithmetic_eq_lem_2890
  unfold CombinatoricsGraphNs.n₂
  tac_step_28 h
  tac_step_2 h
theorem core_arithmetic_eq_lem_3222 : CoreArithmeticNs3500 (P.n₂ k) (g.A₁ + g.Γ + (P.l + 1) + P.T₂) := by
  have := h.core_arithmetic_eq_lem_9806
  have : CoreArithmeticNs3500 (P.α k + 3) 0 := .core_arithmetic_le_lem_112 (by omega)
  unfold CombinatoricsGraphNs.n₂
  tac_step_16 h
theorem core_arithmetic_eq_lem_20578 : CoreArithmeticNs3786 (P.tensorLiouvilleDef_186 k) (g.A₂ + g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  have := h.core_arithmetic_eq_lem_11156
  unfold CombinatoricsGraphNs.tensorLiouvilleDef_186
  tac_step_2 h
theorem core_arithmetic_eq_lem_24828 : CoreArithmeticNs3786 (P.tensorLiouvilleDef_84 k) (g.A₂ + P.I₂ + g.α₀ + P.l₂) := by
  unfold CombinatoricsGraphNs.tensorLiouvilleDef_84
  tac_step_28 h
  tac_step_2 h
theorem core_arithmetic_eq_lem_15950 : CoreArithmeticNs3786 (P.q₂ k) (g.A₂ + P.I₂ + g.ν) := by
  unfold CombinatoricsGraphNs.q₂
  tac_step_28 h
  tac_step_2 h
theorem core_arithmetic_eq_lem_10424 : CoreArithmeticNs3786 (P.tensorLiouvilleDef_118 k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 4 * g.ν) := by
  have := h.core_arithmetic_eq_lem_7418
  unfold CombinatoricsGraphNs.tensorLiouvilleDef_118
  tac_step_2 h
theorem core_arithmetic_eq_lem_24236 : CoreArithmeticNs3786 (P.tensorLiouvilleDef_56 k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 5 * g.ν) := by
  have := h.core_arithmetic_eq_lem_10424
  have := h.core_arithmetic_eq_lem_20578
  unfold CombinatoricsGraphNs.tensorLiouvilleDef_56
  tac_step_2 h
omit h in
theorem core_arithmetic_eq_lem_7226 : CoreArithmeticNs3500 (P.tensorLiouvilleDef_56 k) (P.l + 1) := by
  unfold CombinatoricsGraphNs.tensorLiouvilleDef_56 CombinatoricsGraphNs.tensorLiouvilleDef_118
  exact card_eq_lem_590.core_arithmetic_le_lem_78 ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (Nat.le_add_left ..))
theorem core_arithmetic_eq_lem_12566 : CoreArithmeticNs3786 (matrixLinearDef_900 (P.tensorLiouvilleDef_56 k)) (3 * g.ν) := h.core_arithmetic_eq_lem_24236.matrixLinearDef_900 (h.small (by tac_step_8 h))
theorem core_arithmetic_eq_lem_1266 : CoreArithmeticNs3786 (P.matrix_linear_le_lem_4 k false) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.ζ + 12 * g.ν) := by
  have := h.core_arithmetic_eq_lem_15950; have := h.core_arithmetic_eq_lem_20578; have := h.card_eq_lem_360; have := h.core_arithmetic_eq_lem_10424
  simp only [CombinatoricsGraphNs.matrix_linear_le_lem_4, CombinatoricsGraphNs.convexMeasureDef_660, Bool.cond_false]
  tac_step_28 h
  tac_step_2 h
theorem core_arithmetic_eq_lem_13182 : CoreArithmeticNs3786 (P.matrix_linear_le_lem_4 k true) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + g.ζ + 12 * g.ν) := by
  have := h.core_arithmetic_eq_lem_15950; have := h.core_arithmetic_eq_lem_20578; have := h.card_eq_lem_360; have := h.core_arithmetic_eq_lem_10424
  simp only [CombinatoricsGraphNs.matrix_linear_le_lem_4, CombinatoricsGraphNs.convexMeasureDef_660, Bool.cond_true]
  tac_step_28 h
  tac_step_2 h
theorem core_arithmetic_eq_lem_536 : CoreArithmeticNs3786 P.tensorLiouvilleDef_34 (g.w₀ + 2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ + 1) := by
  unfold CombinatoricsGraphNs.tensorLiouvilleDef_34
  tac_step_28 h
  tac_step_2 h
theorem schemes_curves_eq_lem_1594 : CoreArithmeticNs3786 (P.schemesCurvesDef_666 k) (g.Ω + g.ζ + 3 * g.ν) := by
  have := h.card_eq_lem_54; have := h.core_arithmetic_eq_lem_21924
  unfold CombinatoricsGraphNs.schemesCurvesDef_666
  tac_step_2 h

macro "tac_step_12 " h:ident : tactic => `(tactic|
  (tac_step_28 $h
   have := Choice.core_arithmetic_eq_lem_21924 $h; have := Choice.core_arithmetic_eq_lem_11014 $h; have := Choice.core_arithmetic_eq_lem_7418 $h; have := Choice.card_eq_lem_360 $h
   have := Choice.card_eq_lem_54 $h; have := Choice.core_arithmetic_eq_lem_18382 $h; have := Choice.core_arithmetic_eq_lem_11636 $h; have := Choice.core_arithmetic_eq_lem_2890 $h
   have := Choice.core_arithmetic_eq_lem_9806 $h; have := Choice.core_arithmetic_eq_lem_15356 $h; have := Choice.core_arithmetic_eq_lem_11156 $h; have := Choice.core_arithmetic_eq_lem_3222 $h
   have := Choice.core_arithmetic_eq_lem_20578 $h; have := Choice.core_arithmetic_eq_lem_24828 $h; have := Choice.core_arithmetic_eq_lem_15950 $h; have := Choice.core_arithmetic_eq_lem_10424 $h
   have := Choice.core_arithmetic_eq_lem_24236 $h; have := Choice.core_arithmetic_eq_lem_536 $h; have := Choice.schemes_curves_eq_lem_1594 $h))

theorem core_arithmetic_eq_lem_20966 : CoreArithmeticNs3786 (P.p₂ k).s (g.Ω + 3 * g.ζ) := by
  have := h.core_arithmetic_eq_lem_1266; have := h.core_arithmetic_eq_lem_13182
  simp only [CombinatoricsGraphNs.p₂]
  tac_step_12 h
  tac_step_2 h
theorem core_arithmetic_eq_lem_18884 : CoreArithmeticNs3786 (P.p₂ k).α (g.w₀ + 8 * g.τ) := by
  simp only [CombinatoricsGraphNs.p₂]
  tac_step_12 h
  tac_step_2 h
theorem core_arithmetic_eq_lem_20564 : CoreArithmeticNs3786 (P.p₂ k).S (g.Ω + 3 * g.ζ) := by
  simp only [CombinatoricsGraphNs.p₂]
  tac_step_12 h
  tac_step_2 h
theorem core_arithmetic_eq_lem_12614 : CoreArithmeticNs3786 (P.pre k).cm (g.Ω + 4 * g.ζ) := by
  change CoreArithmeticNs3786 (0 + (0 + P.tensorLiouvilleDef_34 * P.IsCoreArithmeticLePred110)) _
  tac_step_12 h
  tac_step_2 h
theorem core_arithmetic_eq_lem_25804 : CoreArithmeticNs3786 (P.pre k).s (g.Ω + 4 * g.ζ) := by
  have := h.core_arithmetic_eq_lem_20966
  change CoreArithmeticNs3786 (P.schemesCurvesDef_666 k + ((P.p₂ k).s + 10 * (P.tensorLiouvilleDef_34 * P.IsCoreArithmeticLePred110 + 1))) _
  tac_step_12 h
  tac_step_2 h
theorem core_arithmetic_eq_lem_5006 : CoreArithmeticNs3786 (P.pre k).α (g.w₀ + 9 * g.τ) := by
  have := h.core_arithmetic_eq_lem_18884
  change CoreArithmeticNs3786 (0 + ((P.p₂ k).α + 0)) _
  tac_step_2 h
theorem core_arithmetic_eq_lem_23148 : CoreArithmeticNs3786 (P.pre k).S (g.Ω + 4 * g.ζ) := by
  have := h.core_arithmetic_eq_lem_20564
  change CoreArithmeticNs3786 (P.schemesCurvesDef_666 k + ((P.p₂ k).S + (P.tensorLiouvilleDef_34 * P.IsCoreArithmeticLePred110 + 1))) _
  tac_step_12 h
  tac_step_2 h

theorem core_arithmetic_eq_lem_9920 : CoreArithmeticNs3786 (P.p k linear_recurrence_eq_lem_844).tensor_liouville_eq_lem (g.ζ + g.ν) := by
  change CoreArithmeticNs3786 (3 * P.ConvexMeasureSitesNs + 0 + (3 * P.ConvexMeasureSitesNs + 0 + P.lam) + 0) _
  tac_step_28 h
  tac_step_2 h
theorem core_arithmetic_eq_lem_23136 : CoreArithmeticNs3786 (P.p k linear_recurrence_eq_lem_844).cm (g.Ω + 8 * g.ζ + 2 * g.ν) := by
  have := h.core_arithmetic_eq_lem_23148; have := h.core_arithmetic_eq_lem_12614; have := h.core_arithmetic_eq_lem_12566
  change CoreArithmeticNs3786 (linear_recurrence_eq_lem_844.C₂ * linear_recurrence_eq_lem_844.K * P.ConvexMeasureSitesNs * P.v * matrixLinearDef_900 (2 ^ (P.l + 1)) + 0 + (linear_recurrence_eq_lem_844.C₂ * linear_recurrence_eq_lem_844.K * P.ConvexMeasureSitesNs * P.v * matrixLinearDef_900 (P.tensorLiouvilleDef_56 k) + 0 +
    P.z ^ 2 * P.lam * linear_recurrence_eq_lem_844.K * P.v) + ((P.pre k).S + (P.pre k).cm)) _
  tac_step_28 h
  tac_step_2 h
theorem core_arithmetic_eq_lem_23814 : CoreArithmeticNs3786 (P.p k linear_recurrence_eq_lem_844).s (g.Ω + 156 * g.ζ + 2 * g.ν) := by
  have := h.core_arithmetic_eq_lem_23148; have := h.core_arithmetic_eq_lem_25804; have := h.core_arithmetic_eq_lem_12566
  change CoreArithmeticNs3786 (linear_recurrence_eq_lem_844.C₂ * linear_recurrence_eq_lem_844.K * P.ConvexMeasureSitesNs * P.v * matrixLinearDef_900 (2 ^ (P.l + 1)) + 0 + (linear_recurrence_eq_lem_844.C₂ * linear_recurrence_eq_lem_844.K * P.ConvexMeasureSitesNs * P.v * matrixLinearDef_900 (P.tensorLiouvilleDef_56 k) + 0 +
    P.z ^ 2 * P.lam * linear_recurrence_eq_lem_844.K * P.v * (P.kt + 1) ^ 2) + ((P.pre k).s + (P.pre k).S)) _
  tac_step_28 h
  tac_step_2 h
theorem core_arithmetic_eq_lem_7452 : CoreArithmeticNs3786 (P.p k linear_recurrence_eq_lem_844).α (g.p + 12 * g.τ) := by
  have := h.core_arithmetic_eq_lem_5006
  have : CoreArithmeticNs3786 (P.v / 2 ^ (P.l + 1)) (g.p + 5 * g.ζ) := (h.tensorPower.v.up.core_arithmetic_eq_lem_300 (.core_arithmetic_eq_lem_12598 _)).mono (by tac_step_8 h)
  have : CoreArithmeticNs3786 (P.v / P.tensorLiouvilleDef_56 k) (g.p + 5 * g.ζ) := (h.tensorPower.v.up.core_arithmetic_eq_lem_300 core_arithmetic_eq_lem_7226).mono (by tac_step_8 h)
  change CoreArithmeticNs3786 (0 + P.v / 2 ^ (P.l + 1) * (P.T + P.T + P.T) ^ 11 + (0 + P.v / P.tensorLiouvilleDef_56 k * (P.T + P.T + P.T) ^ 11 + 0) +
    (P.pre k).α) _
  tac_step_28 h
  tac_step_2 h
theorem core_arithmetic_eq_lem_17974 : CoreArithmeticNs3786 (P.p k linear_recurrence_eq_lem_844).S (g.Ω + 9 * g.ζ) := by
  change CoreArithmeticNs3786 (linear_recurrence_eq_lem_844.C₂ * P.ConvexMeasureSitesNs * P.v + 0 + (linear_recurrence_eq_lem_844.C₂ * P.ConvexMeasureSitesNs * P.v + 0 + P.z ^ 2 * P.lam * P.v) + 0) _
  tac_step_28 h
  tac_step_2 h

theorem core_arithmetic_eq_lem_4132 : CoreArithmeticNs3786 (P.tensorLiouvilleDef_188 k) (10 * g.ζ + 3 * g.ν) := by
  unfold CombinatoricsGraphNs.tensorLiouvilleDef_188 CombinatoricsGraphNs.i₁ CombinatoricsGraphNs.k₁
  tac_step_28 h
  tac_step_2 h
theorem core_arithmetic_eq_lem_24018 : CoreArithmeticNs3786 (P.r k linear_recurrence_eq_lem_844) (12 * g.ζ) := by
  have := h.core_arithmetic_eq_lem_4132; have := h.core_arithmetic_eq_lem_9920
  unfold CombinatoricsGraphNs.r
  tac_step_28 h
  tac_step_2 h

end PlacedTensorLiouville.PlaquetteModels.Choice
