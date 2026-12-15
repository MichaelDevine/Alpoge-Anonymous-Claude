module

public import Proofs.CoreArithmetic.ChoiceMatrixLinearLe

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.Choice
open Log2 CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)

variable {k : PolynomialRingsPointsNs} {linear_recurrence_eq_lem_844 : TensorLiouvilleStruct10} {P : CombinatoricsGraphNs} {g : CoreArithmeticStruct430} (h : Choice k linear_recurrence_eq_lem_844 P g)
include h

section
variable (ε ψ cn)

theorem card_eq_lem_288 : CoreArithmeticNs3786 (card (P.tensorLiouvilleDef_52 k ε ψ cn).coreArithmeticDef_1170) (P.b + g.p) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact h.tensorPower.H.up.mul h.tensorPower.π.up
theorem card_eq_lem_272 : CoreArithmeticNs3786 (card (P.tensorLiouvilleDef_52 k ε ψ cn).coreArithmeticDef_2472) (g.R + 2) := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  change CoreArithmeticNs3786 (P.CombinatoricsGraphNs470 + (P.ArtinGaloisNs2632 + P.matrix_linear_prop_lem_860)) _
  tac_step_20 h
  tac_step_2 h
omit h in
theorem core_arithmetic_eq_lem_15380 : card (P.tensorLiouvilleDef_52 k ε ψ cn).MatrixLinearNs1762 = P.H * (P.π * 2 ^ P.l) := by simp
theorem core_arithmetic_eq_lem_17058 : CoreArithmeticNs3786 (card (P.tensorLiouvilleDef_52 k ε ψ cn).MatrixLinearNs1762) (g.Ω + 10 * g.ζ) := by
  rw [core_arithmetic_eq_lem_15380]
  tac_step_28 h
  tac_step_2 h
theorem core_arithmetic_eq_lem_23482 : CoreArithmeticNs3500 (card (P.tensorLiouvilleDef_52 k ε ψ cn).MatrixLinearNs1762) (g.Ω + 9 * g.ζ + g.ν) := by
  have : CoreArithmeticNs3500 P.H (P.b - 1) := by
    have e : P.H + 1 = 2 ^ (P.b - 1) * 2 := by rw [h.tensorPower.H, ← pow_succ, Nat.sub_add_cancel (by tac_step_8 h)]
    have := Nat.two_pow_pos (P.b - 1)
    unfold CoreArithmeticNs3500
    omega
  rw [core_arithmetic_eq_lem_15380]
  tac_step_20 h
  tac_step_16 h
theorem core_arithmetic_eq_lem_15154 : CoreArithmeticNs3786 (card (P.tensorLiouvilleDef_52 k ε ψ cn).CoreArithmeticNs226) (g.Ω + 11 * g.ζ) := by
  have e : card (P.tensorLiouvilleDef_52 k ε ψ cn).CoreArithmeticNs226 = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.matrix_linear_prop_lem_860) := by simp
  rw [e]
  tac_step_20 h
  tac_step_2 h
theorem core_arithmetic_eq_lem_3470 : CoreArithmeticNs3786 (card (P.tensorLiouvilleDef_52 k ε ψ cn).CoreArithmeticNs966) (g.p + 2 * g.τ) := by
  have e : card (P.tensorLiouvilleDef_52 k ε ψ cn).CoreArithmeticNs966 = card P.IsMatrixLinearExistsPred280 * card (P.tensorLiouvilleDef_64 k) +
      (card P.IsMatrixLinearExistsPred280 * card (P.tensorLiouvilleDef_178 k) + (P.π + (P.CombinatoricsGraphNs470 + (P.ArtinGaloisNs2632 * 2 + P.matrix_linear_prop_lem_860)))) * (2 + (P.T + P.T)) := by
    simp only [Fintype.card_sum, Fintype.card_prod P.IsMatrixLinearExistsPred280, Fintype.card_prod (P.tensorLiouvilleDef_52 k ε ψ cn).MatrixLinearNs2282,
      Fintype.card_prod (Fin P.ArtinGaloisNs2632), Fintype.card_fin, Fintype.card_bool]
  rw [e]
  tac_step_12 h
  tac_step_2 h
end

omit h in
theorem core_arithmetic_le_lem_6174 : P.tensorLiouvilleDef_188 k < P.r k linear_recurrence_eq_lem_844 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right ..)

omit h in
theorem core_arithmetic_le_lem_5398 {j : ℕ} (hj : P.tensorLiouvilleDef_188 k ≤ j) : (P.MatrixLinearNs718 k).H j = P.h := by
  have : P.i₁ k ≤ P.tensorLiouvilleDef_188 k := Nat.le_add_right ..
  simp only [CombinatoricsGraphNs.MatrixLinearNs718]
  split_ifs <;> omega

theorem abs_le_lem_2276 (j : ℕ) : (P.MatrixLinearNs718 k).H j < 2 ^ P.w := by
  simp only [CombinatoricsGraphNs.MatrixLinearNs718]
  tac_step_28 h
  split_ifs <;> tac_step_18 h

omit h in
theorem abs_le_lem_1588 (d : ℕ) (v : Fin (d + 1) → F) : |(TensorLiouvilleStruct2 d v).2| ≤ ((2 ^ d : ℕ) : ℤ) := by
  have : (Comp.matrixDef_726 v : ℤ) < 2 ^ (d + 1) := by exact_mod_cast Comp.sum_lt_lem_102 v
  rw [TensorLiouvilleStruct2, abs_le]
  push_cast
  omega

theorem core_arithmetic_le_of_abs_lem_16 {φ} (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : (P.tensorLiouvilleDef_40 k linear_recurrence_eq_lem_844 φ).ConvexMeasureSitesNs2 P.D 0 (P.r k linear_recurrence_eq_lem_844) :=
  (Val.tensor_liouville_eq_of_abs_lem hφ (Nat.zero_le _) le_rfl).core_arithmetic_prop_lem_8
    (Val.tensor_liouville_eq_of_abs_lem (fun v => h.tensorPower.D ▸ abs_le_lem_1588 P.d v) le_rfl ((Nat.zero_add _).trans_le core_arithmetic_le_lem_6174))

theorem core_arithmetic_le_lem_5366 (φ) : card (P.tensorLiouvilleDef_40 k linear_recurrence_eq_lem_844 φ).IsPolynomialRingsExistsPred124 * 2 ^ (P.tensorLiouvilleDef_40 k linear_recurrence_eq_lem_844 φ).a ≤ 2 ^ P.matrix_det_ne_zero_of_lin_indep_lem_4 := by
  have tensor_liouville_prop_lem_72 : card (P.tensorLiouvilleDef_40 k linear_recurrence_eq_lem_844 φ).IsPolynomialRingsExistsPred124 = P.r k linear_recurrence_eq_lem_844 := by
    change card (Fin ((P.H + 1) * (P.p k linear_recurrence_eq_lem_844).tensor_liouville_eq_lem) ⊕ Fin (P.tensorLiouvilleDef_188 k + 1)) = _
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm, CombinatoricsGraphNs.r]
  refine core_arithmetic_le_lem_5160 ((tensor_liouville_prop_lem_72 ▸ h.core_arithmetic_eq_lem_24018).mul (.core_arithmetic_eq_lem_12598 _)) (.core_arithmetic_eq_lem_12598 _) ?_
  change 12 * g.ζ + (8 * P.n + 8 + (P.d + 1)) ≤ _
  rw [h.lin.matrix_det_ne_zero_of_lin_indep_lem_4]
  tac_step_20 h
  tac_step_18 h

theorem core_arithmetic_eq_lem_8192 : CoreArithmeticNs3786 (P.h / P.D) (g.Ω + P.T) := (h.core_arithmetic_eq_lem_13458.core_arithmetic_eq_lem_300 h.tensorPower.D.lo).mono (by tac_step_8 h)
theorem core_arithmetic_eq_lem_9116 : CoreArithmeticNs3786 P.matrix_det_ne_zero_of_lin_indep_lem_4 (74 * g.ζ) := h.lin.matrix_det_ne_zero_of_lin_indep_lem_4 ▸ h.tensorPower.kt.up
theorem core_arithmetic_eq_lem_17052 : CoreArithmeticNs3786 (2 ^ P.matrix_det_ne_zero_of_lin_indep_lem_4) g.Ω := (CoreArithmeticNs3786.core_arithmetic_eq_lem_12598 _).mono (by have := h.sc.kt; tac_step_8 h)
theorem abs_eq_lem_100 : CoreArithmeticNs3786 P.w (g.τ + g.ν) := by
  rw [h.lin.w]
  tac_step_28 h
  tac_step_2 h

section
variable (ε ψ cn)

local macro "tac_step_6" : tactic => `(tactic|
  (tac_step_12 h
   have := h.card_eq_lem_288 ε ψ cn; have := h.card_eq_lem_272 ε ψ cn; have := h.core_arithmetic_eq_lem_17058 ε ψ cn; have := h.core_arithmetic_eq_lem_15154 ε ψ cn
   have := h.core_arithmetic_eq_lem_3470 ε ψ cn; have := h.core_arithmetic_eq_lem_8192; have := h.core_arithmetic_eq_lem_9116; have := h.core_arithmetic_eq_lem_17052; have := h.abs_eq_lem_100
   have := h.core_arithmetic_eq_lem_23148; have := h.core_arithmetic_eq_lem_12614; have := h.core_arithmetic_eq_lem_23136; have := h.core_arithmetic_eq_lem_23814; have := h.core_arithmetic_eq_lem_7452; have := h.core_arithmetic_eq_lem_24018))

theorem core_arithmetic_le_lem_3216 : (P.k₀ + (P.H + 1) * (card (P.tensorLiouvilleDef_52 k ε ψ cn).CoreArithmeticNs966 + 1) +
    (k.cp * P.q ^ 2 + 1) * (card (P.tensorLiouvilleDef_52 k ε ψ cn).coreArithmeticDef_1170 + 1)) * P.T ^ 5 ≤ P.wittSubspaceDef_1026 := by
  tac_step_6
  tac_step_18 h
theorem core_arithmetic_le_lem_520 : (P.p k linear_recurrence_eq_lem_844).S ≤ card (P.tensorLiouvilleDef_52 k ε ψ cn).MatrixLinearNs1762 := core_arithmetic_le_lem_5160 h.core_arithmetic_eq_lem_17974 (h.core_arithmetic_eq_lem_23482 ε ψ cn) (by omega)
theorem core_arithmetic_le_lem_3932 : 20 * P.wittSubspaceDef_1026 * P.T ^ 4 + (P.H + 1) * ((P.p k linear_recurrence_eq_lem_844).s + card (P.tensorLiouvilleDef_52 k ε ψ cn).MatrixLinearNs1762) +
    10 ^ 4 * 2 ^ P.l * ((k.cp * P.q ^ 2 + P.l + P.H + 2) * card (P.tensorLiouvilleDef_52 k ε ψ cn).coreArithmeticDef_1170 +
      (P.l + 2) * card (P.tensorLiouvilleDef_52 k ε ψ cn).coreArithmeticDef_2472) ≤ P.coreArithmeticDef_2286 := by
  tac_step_6
  tac_step_18 h
theorem core_arithmetic_lt_lem_420 : (10 ^ 5 * (P.coreArithmeticDef_2286 + 2 ^ P.matrix_det_ne_zero_of_lin_indep_lem_4) * (P.matrix_det_ne_zero_of_lin_indep_lem_4 + 1) ^ 3 + 1) * 2 ^ (P.matrix_det_ne_zero_of_lin_indep_lem_4 + P.T) + P.D < 2 ^ P.w := by
  have kt := h.sc.kt
  have := h.core_arithmetic_eq_lem_9116; have := h.core_arithmetic_eq_lem_17052
  tac_step_20 h
  apply core_arithmetic_le_lem_5768
  · tac_step_24
  · tac_step_32
  · clear * - h kt
    tac_step_8 h
theorem core_arithmetic_eq_lem_22500 : 10 ^ 7 * (10 ^ 5 * (P.coreArithmeticDef_2286 + 2 ^ P.matrix_det_ne_zero_of_lin_indep_lem_4) * (P.matrix_det_ne_zero_of_lin_indep_lem_4 + 1) ^ 4 +
    P.r k linear_recurrence_eq_lem_844 * (P.T + P.r k linear_recurrence_eq_lem_844 + 1) * (P.w + P.r k linear_recurrence_eq_lem_844 + 1) + P.h₀ + card (P.tensorLiouvilleDef_52 k ε ψ cn).CoreArithmeticNs226 + P.T) ≤ P.y := by
  tac_step_6
  tac_step_18 h
theorem core_arithmetic_le_lem_6026 : 3 * P.wittSubspaceDef_1026 * P.T ^ 2 + (P.H + 1) * (P.p k linear_recurrence_eq_lem_844).α + P.T ≤ 2 ^ (P.l + 1) * P.matrix_linear_prop_lem_860 := by
  have := h.core_arithmetic_eq_lem_7452
  tac_step_28 h
  tac_step_18 h
theorem core_arithmetic_le_lem_5964 : P.h / P.D + 1 ≤ P.c₁ := core_arithmetic_le_lem_5160 (h.core_arithmetic_eq_lem_8192.add .mvpoly_poly_eq_lem) h.tensorPower.c₁.lo (by tac_step_8 h)
theorem core_arithmetic_le_lem_5404 : (P.k₀ + card (P.tensorLiouvilleDef_52 k ε ψ cn).coreArithmeticDef_2472 * 2 ^ (P.l + 1) + card (P.tensorLiouvilleDef_52 k ε ψ cn).coreArithmeticDef_1170 * 2 ^ P.l) * 2 ^ P.T ≤
    P.g := by
  tac_step_6
  tac_step_18 h
theorem core_arithmetic_le_lem_2036 : card P.IsMatrixLinearExistsPred280 * (card (P.tensorLiouvilleDef_178 k) * 2 ^ (P.l + 1) + P.tensorLiouvilleDef_68 k) * 2 ^ P.T + P.m₃ ≤ P.m₁ := by
  tac_step_12 h
  tac_step_18 h
theorem core_arithmetic_le_lem_1910 : (P.H + 3) * (P.g + P.m₁) ≤ P.c := by
  tac_step_28 h
  tac_step_18 h
theorem core_arithmetic_le_lem_3578 : ((P.pre k).S + (P.pre k).cm + (P.p k linear_recurrence_eq_lem_844).cm) * 2 ^ P.T + P.h / P.D + 1 ≤ P.m₃ := by
  have := h.core_arithmetic_eq_lem_23148; have := h.core_arithmetic_eq_lem_12614; have := h.core_arithmetic_eq_lem_23136; have := h.core_arithmetic_eq_lem_8192
  tac_step_20 h
  tac_step_18 h
theorem core_arithmetic_le_lem_1520 : (P.H + 4) * (P.g + P.m₃) + P.s ≤ P.h := by
  have : CoreArithmeticNs3500 P.h (g.Ω + 22 * g.ζ + P.T) := (h.tensorPower.h₀.lo.mul (.core_arithmetic_eq_lem_12598 _)).core_arithmetic_le_lem_78 (h.h ▸ Nat.le_succ _)
  tac_step_28 h
  tac_step_18 h
theorem core_arithmetic_le_lem_672 : 64 * P.r k linear_recurrence_eq_lem_844 * 2 ^ (card (P.tensorLiouvilleDef_52 k ε ψ cn).coreArithmeticDef_1170 * 2 ^ P.l * 2 ^ P.T) ≤ 2 ^ P.s := by
  refine core_arithmetic_le_lem_5160 (((CoreArithmeticNs3786.core_arithmetic_eq_lem_126 _ : CoreArithmeticNs3786 64 64).mul h.core_arithmetic_eq_lem_24018).mul (.core_arithmetic_eq_lem_12598 _)) (.core_arithmetic_eq_lem_12598 _) ?_
  tac_step_6
  tac_step_18 h
theorem core_arithmetic_lt_lem_880 : 4 * P.r k linear_recurrence_eq_lem_844 * (2 * (P.D * P.h) + 1) ^ P.r k linear_recurrence_eq_lem_844 *
    2 ^ ((P.k₀ + card (P.tensorLiouvilleDef_52 k ε ψ cn).coreArithmeticDef_2472 * 2 ^ (P.l + 1)) * 2 ^ P.T) *
    (P.h + P.r k linear_recurrence_eq_lem_844 + card (P.tensorLiouvilleDef_52 k ε ψ cn).coreArithmeticDef_1170 * 2 ^ P.l * 2 ^ P.T + 9) < 2 ^ P.Δ := by
  tac_step_6
  have range : CoreArithmeticNs3786 (2 * (P.D * P.h) + 1) P.w := by tac_step_2 h
  have count : CoreArithmeticNs3786 (P.h + P.r k linear_recurrence_eq_lem_844 + card (P.tensorLiouvilleDef_52 k ε ψ cn).coreArithmeticDef_1170 * 2 ^ P.l * 2 ^ P.T + 9) P.w := by tac_step_2 h
  refine core_arithmetic_le_lem_5768 (((((CoreArithmeticNs3786.core_arithmetic_eq_lem_126 _ : CoreArithmeticNs3786 4 4).mul h.core_arithmetic_eq_lem_24018).mul (range.pow _)).mul (.core_arithmetic_eq_lem_12598 _)).mul count) (.core_arithmetic_eq_lem_12598 _) ?_
  tac_step_18 h
end

theorem core_arithmetic_prop_of_abs_lem_20 (ε ψ cn φ) (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : CoreArithmeticNs2764 (P.tensorLiouvilleDef_52 k ε ψ cn) (P.tensorLiouvilleDef_40 k linear_recurrence_eq_lem_844 φ) (P.MatrixLinearNs718 k) (P.p k linear_recurrence_eq_lem_844) P.y
    (k.e * P.I₁) (P.k₁ k) (P.r k linear_recurrence_eq_lem_844) P.h P.h₀ P.wittSubspaceDef_1026 (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.tensorLiouvilleDef_68 k)
    P.g P.m₁ P.m₃ P.matrix_det_ne_zero_of_lin_indep_lem_4 P.w P.coreArithmeticDef_2286 where
  hr := rfl
  hh := h.h
  H0 := by simp [CombinatoricsGraphNs.MatrixLinearNs718]
  H1 := core_arithmetic_le_lem_5398 le_rfl
  H2 := core_arithmetic_le_lem_5398 (Nat.le_sub_one_of_lt core_arithmetic_le_lem_6174)
  Hw := h.abs_le_lem_2276
  ok := h.core_arithmetic_le_of_abs_lem_16 hφ
  mvpoly_poly_eq_lem_1986 := h.core_arithmetic_le_lem_5366 φ
  polynomial_rings_eq_lem_4406 := core_arithmetic_le_lem_5768 (CoreArithmeticNs3786.IsCoreArithmeticEqPred2.mul h.tensorPower.D.up) (.core_arithmetic_eq_lem_12598 _) (by have := h.sc.kt; tac_step_8 h)
  cells := h.core_arithmetic_le_lem_4034
  MatrixLinearNs2180 := h.MatrixLinearNs2180
  matrixLinearDef_164 := h.core_arithmetic_le_lem_1406
  x1 := h.core_arithmetic_le_lem_3216 ε ψ cn
  core_arithmetic_le_lem_5742 := h.core_arithmetic_le_lem_4402
  faces := h.core_arithmetic_le_lem_520 ε ψ cn
  size := h.core_arithmetic_le_lem_3932 ε ψ cn
  abelianHeightsDef_260 := h.core_arithmetic_lt_lem_420
  core_arithmetic_eq_lem_23790 := h.core_arithmetic_eq_lem_22500 ε ψ cn
  val_fld_2226 := h.core_arithmetic_le_lem_6026
  c1 := h.core_arithmetic_le_lem_5964
  g1 := h.core_arithmetic_le_lem_5404 ε ψ cn
  val_fld_146 := h.core_arithmetic_le_lem_2036
  val_fld_3750 := h.core_arithmetic_le_lem_1910
  prop_fld_1770 := h.core_arithmetic_le_lem_3578
  prop_fld_1600 := h.core_arithmetic_le_lem_1520
  acc := h.core_arithmetic_le_lem_672 ε ψ cn
  wittSubspaceDef_534 := h.core_arithmetic_lt_lem_880 ε ψ cn

end PlacedTensorLiouville.PlaquetteModels.Choice
