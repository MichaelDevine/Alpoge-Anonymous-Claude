module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticStruct430Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.Choice
open Log2 CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)

variable {k : PolynomialRingsPointsNs} {linear_recurrence_eq_lem_844 : TensorLiouvilleStruct10} {P : CombinatoricsGraphNs} {g : CoreArithmeticStruct430} (h : Choice k linear_recurrence_eq_lem_844 P g)
include h

theorem small {x : ℕ} (hx : x ≤ g.μ) : CoreArithmeticNs3786 x g.ν := by
  exact h.tensorPower.μ.core_arithmetic_le_lem_78 hx

structure ConvexMeasurePermNs (k : PolynomialRingsPointsNs) (linear_recurrence_eq_lem_844 : TensorLiouvilleStruct10) (P : CombinatoricsGraphNs) (g : CoreArithmeticStruct430) : Prop where
  a : CoreArithmeticNs3786 k.a g.ν
  e : CoreArithmeticNs3786 k.e g.ν
  K : CoreArithmeticNs3786 k.K g.ν
  n₀ : CoreArithmeticNs3786 k.n₀ g.ν
  cp : CoreArithmeticNs3786 k.cp g.ν
  x : CoreArithmeticNs3786 linear_recurrence_eq_lem_844.x g.ν
  C : CoreArithmeticNs3786 linear_recurrence_eq_lem_844.C g.ν
  C₂ : CoreArithmeticNs3786 linear_recurrence_eq_lem_844.C₂ g.ν
  C₃ : CoreArithmeticNs3786 linear_recurrence_eq_lem_844.C₃ g.ν
  n₄ : CoreArithmeticNs3786 linear_recurrence_eq_lem_844.n₀ g.ν
  β : CoreArithmeticNs3786 linear_recurrence_eq_lem_844.β g.ν
  val_fld_1698 : CoreArithmeticNs3786 linear_recurrence_eq_lem_844.K g.ν
  ζ : CoreArithmeticNs3786 g.ζ g.ν
  τ : CoreArithmeticNs3786 g.τ g.ν
  I₁ : CoreArithmeticNs3786 P.I₁ g.ν
  I₂ : CoreArithmeticNs3786 P.I₂ g.ν
  l : CoreArithmeticNs3786 P.l g.ν
  l₂ : CoreArithmeticNs3786 P.l₂ g.ν
  val_fld_2772 : CoreArithmeticNs3786 P.val_fld_2772 g.ν
  q₁ : CoreArithmeticNs3786 P.q₁ g.ν
  d : CoreArithmeticNs3786 P.d g.ν
  Λ : CoreArithmeticNs3786 P.Λ g.ν

theorem core_arithmetic_eq_lem_25684 : ConvexMeasurePermNs k linear_recurrence_eq_lem_844 P g := by
  have := h.sc.IsValIffPred12
  constructor <;> apply small h <;> tac_step_8 h

macro "tac_step_20 " h:ident : tactic => `(tactic| (cases Choice.tensorPower $h; cases Choice.core_arithmetic_eq_lem_25684 $h))

theorem core_arithmetic_eq_lem_23930 : CoreArithmeticNs3500 k.K 0 := by
  exact CoreArithmeticNs3500.core_arithmetic_le_lem_112 h.K
theorem core_arithmetic_eq_lem_2012 : CoreArithmeticNs3786 P.T (g.τ + 16) := by
  have fl := h.flat; have := fl.T; have := fl.order
  rw [CoreArithmeticNs3786, pow_add, ← h.tensorPower.IsCoreArithmeticLePred110]; omega
theorem core_arithmetic_eq_lem_2416 : CoreArithmeticNs3500 P.T g.τ := by
  have fl := h.flat; have := fl.T; have := fl.order
  rw [CoreArithmeticNs3500, ← h.tensorPower.IsCoreArithmeticLePred110]; omega
theorem core_arithmetic_eq_lem_12754 : CoreArithmeticNs3786 (P.T + P.T + P.T) (2 * g.τ) := by
  have hT := core_arithmetic_eq_lem_2012 h; have o := h.flat.order
  rw [CoreArithmeticNs3786, pow_add, ← h.tensorPower.IsCoreArithmeticLePred110] at hT; rw [CoreArithmeticNs3786, two_mul, pow_add, ← h.tensorPower.IsCoreArithmeticLePred110]
  have : 196608 ≤ P.IsCoreArithmeticLePred110 := by omega
  norm_num at hT; nlinarith
theorem core_arithmetic_le_lem_2932 : Nat.log 2 P.T + 2 ≤ g.μ := by
  have := (core_arithmetic_eq_lem_2012 h).log_le_lem_222; have := h.flat.order; omega
theorem core_arithmetic_eq_lem_9118 : CoreArithmeticNs3786 (Nat.log 2 P.T + 2) g.ν := by
  exact small h (core_arithmetic_le_lem_2932 h)
theorem core_arithmetic_eq_lem_10804 : CoreArithmeticNs3786 P.ConvexMeasureSitesNs g.ν := by
  exact (core_arithmetic_eq_lem_9118 h).core_arithmetic_le_lem_78 (Nat.le_succ _)
theorem core_arithmetic_eq_lem_11746 : CoreArithmeticNs3786 P.H P.b := by
  exact h.tensorPower.H.up.core_arithmetic_le_lem_78 (Nat.le_succ _)
theorem core_arithmetic_eq_lem_13458 : CoreArithmeticNs3786 P.h (g.Ω + P.T + 22 * g.ζ + 1) := by
  rw [h.h]; tac_step_20 h; tac_step_2 h
theorem core_arithmetic_eq_lem_15364 : CoreArithmeticNs3786 (P.α k) (12 * g.A₁ + 10 * g.ζ + 2 * g.ν) := by
  tac_step_20 h; tac_step_2 h
theorem core_arithmetic_eq_lem_17768 : CoreArithmeticNs3786 P.prop_fld_1892 g.α₀ := by
  rw [h.lin.prop_fld_1892]; have := core_arithmetic_eq_lem_15364 h; tac_step_20 h; tac_step_2 h
theorem core_arithmetic_eq_lem_11006 : CoreArithmeticNs3786 (matrixLinearDef_900 (2 ^ (P.l + 1))) (3 * g.ν) := by
  exact (CoreArithmeticNs3786.core_arithmetic_eq_lem_12598 _).matrixLinearDef_900 (small h (by tac_step_8 h))
theorem abs_eq_lem_660 : CoreArithmeticNs3786 (matrixLinearDef_900 (2 ^ P.l₂)) (3 * g.ν) := by
  exact (CoreArithmeticNs3786.core_arithmetic_eq_lem_12598 _).matrixLinearDef_900 (small h (by tac_step_8 h))

macro "tac_step_28 " h:ident : tactic => `(tactic|
  (tac_step_20 $h
   have := Choice.core_arithmetic_eq_lem_23930 $h; have := Choice.core_arithmetic_eq_lem_2012 $h; have := Choice.core_arithmetic_eq_lem_2416 $h; have := Choice.core_arithmetic_eq_lem_9118 $h
   have := Choice.core_arithmetic_eq_lem_10804 $h; have := Choice.core_arithmetic_eq_lem_11746 $h; have := Choice.core_arithmetic_eq_lem_13458 $h; have := Choice.core_arithmetic_eq_lem_15364 $h
   have := Choice.core_arithmetic_eq_lem_17768 $h; have := Choice.core_arithmetic_eq_lem_11006 $h; have := Choice.abs_eq_lem_660 $h))

omit h in
theorem core_arithmetic_eq_lem_18334 (n : ℕ) : card (BitHypercube n) = 2 ^ n := by
  simp [BitHypercube]

theorem core_arithmetic_eq_lem_21924 : CoreArithmeticNs3786 (card (P.tensorLiouvilleDef_178 k)) (g.A₁ + 3 * g.ν) := by
  rw [card_le_lem_858 le_rfl]; tac_step_20 h; tac_step_2 h
theorem core_arithmetic_eq_lem_11014 : CoreArithmeticNs3786 (card (P.tensorLiouvilleDef_64 k)) (2 * g.A₁ + g.Γ + 7 * g.ν) := by
  refine CoreArithmeticNs3786.core_arithmetic_le_lem_78 ?_ (core_arithmetic_le_lem_724 le_rfl); tac_step_20 h; tac_step_2 h
theorem core_arithmetic_eq_lem_7418 : CoreArithmeticNs3786 (card (P.tensorLiouvilleDef_78 k)) (g.A₁ + (P.l + 1) + 4 * g.ν) := by
  rw [Fintype.card_sum, Fintype.card_prod (P.tensorLiouvilleDef_178 k), core_arithmetic_eq_lem_18334]; have := core_arithmetic_eq_lem_11014 h; have := core_arithmetic_eq_lem_21924 h; tac_step_28 h; tac_step_2 h
omit h in
theorem card_eq_lem_590 : CoreArithmeticNs3500 (card (P.tensorLiouvilleDef_78 k)) (P.l + 1) := by
  rw [CoreArithmeticNs3500, Fintype.card_sum, Fintype.card_prod (P.tensorLiouvilleDef_178 k), core_arithmetic_eq_lem_18334, card_le_lem_858 le_rfl]
  exact le_add_left (Nat.le_mul_of_pos_left _ (by positivity))
theorem card_eq_lem_360 : CoreArithmeticNs3786 (card (P.tensorLiouvilleDef_142 k)) (g.A₂ + P.l₂ + 4 * g.ν) := by
  rw [Fintype.card_sum, Fintype.card_prod (coreArithmeticDef_816 _ _), core_arithmetic_eq_lem_18334, card_le_lem_858 le_rfl]; tac_step_28 h
  refine CoreArithmeticNs3786.core_arithmetic_le_lem_78 ?_ (Nat.add_le_add_right (core_arithmetic_le_lem_724 le_rfl) _); tac_step_2 h
theorem card_eq_lem_54 : CoreArithmeticNs1346 (card P.IsMatrixLinearExistsPred280) (g.w₀ + P.T₂ + P.l₂) := by
  rw [CoreArithmeticNs1346, Fintype.card_prod, Fintype.card_fin, core_arithmetic_eq_lem_18334, h.tensorPower.W₀, ← pow_add, add_assoc]

end PlacedTensorLiouville.PlaquetteModels.Choice
