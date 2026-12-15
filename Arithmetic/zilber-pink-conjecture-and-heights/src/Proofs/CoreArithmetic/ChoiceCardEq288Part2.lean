module
public import Proofs.CoreArithmetic.ChoiceMatrixLinearLePart2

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
  simp only [CoreArithmeticNs1872.coreArithmeticDef_1170, Fintype.card_prod, Fintype.card_fin]
  exact CoreArithmeticNs3786.mul h.tensorPower.H.up h.tensorPower.π.up
theorem card_eq_lem_272 : CoreArithmeticNs3786 (card (P.tensorLiouvilleDef_52 k ε ψ cn).coreArithmeticDef_2472) (g.R + 2) := by
  simp only [CoreArithmeticNs1872.coreArithmeticDef_2472, Fintype.card_sum, Fintype.card_fin]
  exact (CoreArithmeticNs3786.add h.tensorPower.CombinatoricsGraphNs470.up (CoreArithmeticNs3786.add h.tensorPower.ArtinGaloisNs2632.up h.tensorPower.matrix_linear_prop_lem_860.up)).mono (by omega)
omit h in
theorem core_arithmetic_eq_lem_15380 : card (P.tensorLiouvilleDef_52 k ε ψ cn).MatrixLinearNs1762 = P.H * (P.π * 2 ^ P.l) := by
  simp only [CoreArithmeticNs1872.MatrixLinearNs1762, Fintype.card_prod, Fintype.card_fin, core_arithmetic_eq_lem_18334]
theorem core_arithmetic_eq_lem_17058 : CoreArithmeticNs3786 (card (P.tensorLiouvilleDef_52 k ε ψ cn).MatrixLinearNs1762) (g.Ω + 10 * g.ζ) := by
  rw [core_arithmetic_eq_lem_15380]
  tac_step_28 h
  tac_step_2 h
theorem core_arithmetic_eq_lem_23482 : CoreArithmeticNs3500 (card (P.tensorLiouvilleDef_52 k ε ψ cn).MatrixLinearNs1762) (g.Ω + 9 * g.ζ + g.ν) := by
  rw [core_arithmetic_eq_lem_15380]
  tac_step_28 h
  have hb : CoreArithmeticNs3500 P.H (P.b - 1) := by
    have := h.tensorPower.H
    unfold CoreArithmeticNs1346 at this; unfold CoreArithmeticNs3500
    have hb1 : 1 ≤ P.b := by tac_step_8 h
    obtain ⟨c, hc⟩ : ∃ c, P.b = c + 1 := ⟨P.b - 1, by omega⟩
    rw [hc, pow_succ] at this; rw [hc]; simp only [Nat.add_sub_cancel]
    have : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    omega
  tac_step_16 h
theorem core_arithmetic_eq_lem_15154 : CoreArithmeticNs3786 (card (P.tensorLiouvilleDef_52 k ε ψ cn).CoreArithmeticNs226) (g.Ω + 11 * g.ζ) := by
  simp only [CoreArithmeticNs1872.CoreArithmeticNs226, CoreArithmeticNs1872.coreArithmeticDef_1170, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, core_arithmetic_eq_lem_18334]
  tac_step_28 h
  tac_step_2 h
theorem core_arithmetic_eq_lem_3470 : CoreArithmeticNs3786 (card (P.tensorLiouvilleDef_52 k ε ψ cn).CoreArithmeticNs966) (g.p + 2 * g.τ) := by
  rw [show card (P.tensorLiouvilleDef_52 k ε ψ cn).CoreArithmeticNs966 = card P.IsMatrixLinearExistsPred280 * card (P.tensorLiouvilleDef_64 k) + (card P.IsMatrixLinearExistsPred280 * card (P.tensorLiouvilleDef_178 k) +
      (P.π + (P.CombinatoricsGraphNs470 + (P.ArtinGaloisNs2632 * 2 + P.matrix_linear_prop_lem_860)))) * (2 + (P.T + P.T)) by
    simp only [CoreArithmeticNs1872.CoreArithmeticNs966, CoreArithmeticNs1872.MatrixLinearNs2282, CoreArithmeticNs1872.WittSubspaceNs754, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]]
  tac_step_12 h
  tac_step_2 h
end

omit h in
theorem core_arithmetic_le_lem_6174 : P.tensorLiouvilleDef_188 k < P.r k linear_recurrence_eq_lem_844 := by
  unfold CombinatoricsGraphNs.r; omega

omit h in
theorem core_arithmetic_le_lem_5398 {j : ℕ} (hj : P.tensorLiouvilleDef_188 k ≤ j) : (P.MatrixLinearNs718 k).H j = P.h := by
  simp only [CombinatoricsGraphNs.MatrixLinearNs718, CombinatoricsGraphNs.tensorLiouvilleDef_188, CombinatoricsGraphNs.i₁] at hj ⊢
  have h1 : ¬ j < 1 + k.e * P.I₁ := by omega
  have h2 : ¬ j < 1 + k.e * P.I₁ + (P.H + 1) * P.k₁ k := by omega
  simp [h1, h2]

theorem abs_le_lem_2276 (j : ℕ) : (P.MatrixLinearNs718 k).H j < 2 ^ P.w := by
  simp only [CombinatoricsGraphNs.MatrixLinearNs718]
  tac_step_28 h
  split_ifs
  · tac_step_18 h
  · tac_step_18 h
  · tac_step_18 h
  · tac_step_18 h

omit h in
theorem abs_le_lem_1588 (d : ℕ) (v : Fin (d + 1) → F) : |(TensorLiouvilleStruct2 d v).2| ≤ ((2 ^ d : ℕ) : ℤ) := by
  simp only [TensorLiouvilleStruct2]
  have h1 := Comp.sum_lt_lem_102 v
  rw [pow_succ] at h1
  have h2 : ((Comp.matrixDef_726 v : ℕ) : ℤ) < 2 ^ d * 2 := by exact_mod_cast h1
  have h3 : (0 : ℤ) ≤ Comp.matrixDef_726 v := Nat.cast_nonneg _
  push_cast
  rw [abs_le]; constructor <;> linarith

theorem core_arithmetic_le_of_abs_lem_16 {φ} (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : (P.tensorLiouvilleDef_40 k linear_recurrence_eq_lem_844 φ).ConvexMeasureSitesNs2 P.D 0 (P.r k linear_recurrence_eq_lem_844) := by
  apply Val.ConvexMeasureSitesNs2.core_arithmetic_prop_lem_8
  · exact Val.tensor_liouville_eq_of_abs_lem hφ (Nat.zero_le _) (by unfold CombinatoricsGraphNs.r; omega)
  · refine Val.tensor_liouville_eq_of_abs_lem (fun v => (abs_le_lem_1588 _ v).trans ?_) le_rfl (by unfold CombinatoricsGraphNs.r; omega)
    exact_mod_cast (le_of_eq (h.tensorPower.D : P.D = 2 ^ P.d).symm)

theorem core_arithmetic_le_lem_5366 (φ) : card (P.tensorLiouvilleDef_40 k linear_recurrence_eq_lem_844 φ).IsPolynomialRingsExistsPred124 * 2 ^ (P.tensorLiouvilleDef_40 k linear_recurrence_eq_lem_844 φ).a ≤ 2 ^ P.matrix_det_ne_zero_of_lin_indep_lem_4 := by
  have hr : card (P.tensorLiouvilleDef_40 k linear_recurrence_eq_lem_844 φ).IsPolynomialRingsExistsPred124 = P.r k linear_recurrence_eq_lem_844 := by
    show card (Fin ((P.H + 1) * (P.p k linear_recurrence_eq_lem_844).tensor_liouville_eq_lem) ⊕ Fin (P.tensorLiouvilleDef_188 k + 1)) = _
    simp only [Fintype.card_sum, Fintype.card_fin, CombinatoricsGraphNs.r]; omega
  rw [hr]
  show P.r k linear_recurrence_eq_lem_844 * 2 ^ ((8 * P.n + 8) + (P.d + 1)) ≤ 2 ^ P.matrix_det_ne_zero_of_lin_indep_lem_4
  calc P.r k linear_recurrence_eq_lem_844 * 2 ^ ((8 * P.n + 8) + (P.d + 1)) ≤ 2 ^ (12 * g.ζ) * 2 ^ ((8 * P.n + 8) + (P.d + 1)) :=
        Nat.mul_le_mul_right _ h.core_arithmetic_eq_lem_24018
    _ = 2 ^ (12 * g.ζ + ((8 * P.n + 8) + (P.d + 1))) := by rw [← pow_add]
    _ ≤ 2 ^ P.matrix_det_ne_zero_of_lin_indep_lem_4 := Nat.pow_le_pow_right (by norm_num) ?_
  rw [h.lin.matrix_det_ne_zero_of_lin_indep_lem_4]
  tac_step_28 h
  tac_step_18 h

theorem core_arithmetic_eq_lem_8192 : CoreArithmeticNs3786 (P.h / P.D) (g.Ω + P.T) := by
  tac_step_28 h
  have := h.tensorPower.D.lo
  tac_step_2 h
theorem core_arithmetic_eq_lem_9116 : CoreArithmeticNs3786 P.matrix_det_ne_zero_of_lin_indep_lem_4 (74 * g.ζ) := by
  rw [h.lin.matrix_det_ne_zero_of_lin_indep_lem_4]; exact h.tensorPower.kt.up
theorem core_arithmetic_eq_lem_17052 : CoreArithmeticNs3786 (2 ^ P.matrix_det_ne_zero_of_lin_indep_lem_4) g.Ω := by
  apply (CoreArithmeticNs3786.core_arithmetic_eq_lem_12598 _).mono
  rw [h.lin.matrix_det_ne_zero_of_lin_indep_lem_4]
  have h1 := h.sc.kt.2
  have h2 := h.sc.order.2.2.2.2.2
  omega
theorem abs_eq_lem_100 : CoreArithmeticNs3786 P.w (g.τ + g.ν) := by
  rw [h.lin.w]
  exact (CoreArithmeticNs3786.mul (CoreArithmeticNs3786.core_arithmetic_le_lem_78 (CoreArithmeticNs3786.core_arithmetic_eq_lem_12598 2) (by norm_num : 3 ≤ 2 ^ 2)) h.core_arithmetic_eq_lem_2012).mono (by have := h.sc.order.1; omega)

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
theorem core_arithmetic_le_lem_3932 : 20 * P.wittSubspaceDef_1026 * P.T ^ 4 + (P.H + 1) * ((P.p k linear_recurrence_eq_lem_844).s + card (P.tensorLiouvilleDef_52 k ε ψ cn).MatrixLinearNs1762) +
    10 ^ 4 * 2 ^ P.l * ((k.cp * P.q ^ 2 + P.l + P.H + 2) * card (P.tensorLiouvilleDef_52 k ε ψ cn).coreArithmeticDef_1170 +
      (P.l + 2) * card (P.tensorLiouvilleDef_52 k ε ψ cn).coreArithmeticDef_2472) ≤ P.coreArithmeticDef_2286 := by
  tac_step_6
  tac_step_18 h
theorem core_arithmetic_lt_lem_420 : (10 ^ 5 * (P.coreArithmeticDef_2286 + 2 ^ P.matrix_det_ne_zero_of_lin_indep_lem_4) * (P.matrix_det_ne_zero_of_lin_indep_lem_4 + 1) ^ 3 + 1) * 2 ^ (P.matrix_det_ne_zero_of_lin_indep_lem_4 + P.T) + P.D < 2 ^ P.w := by
  tac_step_12 h
  have := h.core_arithmetic_eq_lem_9116; have := h.core_arithmetic_eq_lem_17052
  apply core_arithmetic_le_lem_5768
  · tac_step_24
  · tac_step_32
  · clear * - h
    have := h.sc.kt
    tac_step_8 h
theorem core_arithmetic_eq_lem_22500 : 10 ^ 7 * (10 ^ 5 * (P.coreArithmeticDef_2286 + 2 ^ P.matrix_det_ne_zero_of_lin_indep_lem_4) * (P.matrix_det_ne_zero_of_lin_indep_lem_4 + 1) ^ 4 +
    P.r k linear_recurrence_eq_lem_844 * (P.T + P.r k linear_recurrence_eq_lem_844 + 1) * (P.w + P.r k linear_recurrence_eq_lem_844 + 1) + P.h₀ + card (P.tensorLiouvilleDef_52 k ε ψ cn).CoreArithmeticNs226 + P.T) ≤ P.y := by
  tac_step_6
  tac_step_18 h
theorem core_arithmetic_le_lem_6026 : 3 * P.wittSubspaceDef_1026 * P.T ^ 2 + (P.H + 1) * (P.p k linear_recurrence_eq_lem_844).α + P.T ≤ 2 ^ (P.l + 1) * P.matrix_linear_prop_lem_860 := by
  tac_step_12 h
  have := h.core_arithmetic_eq_lem_7452
  tac_step_18 h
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
  tac_step_12 h
  have := h.core_arithmetic_eq_lem_23148; have := h.core_arithmetic_eq_lem_12614; have := h.core_arithmetic_eq_lem_23136; have := h.core_arithmetic_eq_lem_8192
  tac_step_18 h
theorem core_arithmetic_le_lem_1520 : (P.H + 4) * (P.g + P.m₃) + P.s ≤ P.h := by
  tac_step_28 h
  have hh : CoreArithmeticNs3500 P.h (g.Ω + 22 * g.ζ + P.T) := by
    unfold CoreArithmeticNs3500; rw [h.h, (h.tensorPower.h₀ : P.h₀ = _), ← pow_add]; omega
  tac_step_18 h
theorem core_arithmetic_le_lem_672 : 64 * P.r k linear_recurrence_eq_lem_844 * 2 ^ (card (P.tensorLiouvilleDef_52 k ε ψ cn).coreArithmeticDef_1170 * 2 ^ P.l * 2 ^ P.T) ≤ 2 ^ P.s := by
  tac_step_6
  apply core_arithmetic_le_lem_5160 (CoreArithmeticNs3786.mul (CoreArithmeticNs3786.mul (CoreArithmeticNs3786.core_arithmetic_le_lem_78 (CoreArithmeticNs3786.core_arithmetic_eq_lem_12598 6) (by norm_num)) h.core_arithmetic_eq_lem_24018) (CoreArithmeticNs3786.core_arithmetic_eq_lem_12598 _)) (CoreArithmeticNs3500.core_arithmetic_eq_lem_12598 _)
  tac_step_18 h
theorem core_arithmetic_lt_lem_880 : 4 * P.r k linear_recurrence_eq_lem_844 * (2 * (P.D * P.h) + 1) ^ P.r k linear_recurrence_eq_lem_844 *
    2 ^ ((P.k₀ + card (P.tensorLiouvilleDef_52 k ε ψ cn).coreArithmeticDef_2472 * 2 ^ (P.l + 1)) * 2 ^ P.T) *
    (P.h + P.r k linear_recurrence_eq_lem_844 + card (P.tensorLiouvilleDef_52 k ε ψ cn).coreArithmeticDef_1170 * 2 ^ P.l * 2 ^ P.T + 9) < 2 ^ P.Δ := by
  tac_step_6
  have hD : CoreArithmeticNs3786 (2 * (P.D * P.h) + 1) P.w := by tac_step_2 h
  have hc : CoreArithmeticNs3786 (P.h + P.r k linear_recurrence_eq_lem_844 + card (P.tensorLiouvilleDef_52 k ε ψ cn).coreArithmeticDef_1170 * 2 ^ P.l * 2 ^ P.T + 9) P.w := by tac_step_2 h
  apply core_arithmetic_le_lem_5768 (CoreArithmeticNs3786.mul (CoreArithmeticNs3786.mul (CoreArithmeticNs3786.mul (CoreArithmeticNs3786.mul (CoreArithmeticNs3786.core_arithmetic_le_lem_78 (CoreArithmeticNs3786.core_arithmetic_eq_lem_12598 2) (by norm_num)) h.core_arithmetic_eq_lem_24018) (CoreArithmeticNs3786.pow hD _))
    (CoreArithmeticNs3786.core_arithmetic_eq_lem_12598 _)) hc) (CoreArithmeticNs3500.core_arithmetic_eq_lem_12598 _)
  tac_step_18 h
end

theorem core_arithmetic_prop_of_abs_lem_20 (ε ψ cn φ) (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : CoreArithmeticNs2764 (P.tensorLiouvilleDef_52 k ε ψ cn) (P.tensorLiouvilleDef_40 k linear_recurrence_eq_lem_844 φ) (P.MatrixLinearNs718 k) (P.p k linear_recurrence_eq_lem_844) P.y
    (k.e * P.I₁) (P.k₁ k) (P.r k linear_recurrence_eq_lem_844) P.h P.h₀ P.wittSubspaceDef_1026 (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.tensorLiouvilleDef_68 k)
    P.g P.m₁ P.m₃ P.matrix_det_ne_zero_of_lin_indep_lem_4 P.w P.coreArithmeticDef_2286 := by
  exact {
    hr := rfl
    hh := h.h
    H0 := by simp [CombinatoricsGraphNs.MatrixLinearNs718]
    H1 := core_arithmetic_le_lem_5398 (by simp [CombinatoricsGraphNs.tensorLiouvilleDef_188, CombinatoricsGraphNs.i₁])
    H2 := core_arithmetic_le_lem_5398 (by unfold CombinatoricsGraphNs.r; omega)
    Hw := h.abs_le_lem_2276
    ok := h.core_arithmetic_le_of_abs_lem_16 hφ
    mvpoly_poly_eq_lem_1986 := h.core_arithmetic_le_lem_5366 φ
    polynomial_rings_eq_lem_4406 := core_arithmetic_le_lem_5768 (CoreArithmeticNs3786.mul CoreArithmeticNs3786.IsCoreArithmeticEqPred2 h.tensorPower.D.up) (CoreArithmeticNs3500.core_arithmetic_eq_lem_12598 _) (by have := h.sc.kt; tac_step_8 h)
    cells := h.core_arithmetic_le_lem_4034
    MatrixLinearNs2180 := h.MatrixLinearNs2180
    matrixLinearDef_164 := h.core_arithmetic_le_lem_1406
    x1 := h.core_arithmetic_le_lem_3216 ε ψ cn
    core_arithmetic_le_lem_5742 := h.core_arithmetic_le_lem_4402
    faces := core_arithmetic_le_lem_5160 h.core_arithmetic_eq_lem_17974 (h.core_arithmetic_eq_lem_23482 ε ψ cn) (by omega)
    size := h.core_arithmetic_le_lem_3932 ε ψ cn
    abelianHeightsDef_260 := h.core_arithmetic_lt_lem_420
    core_arithmetic_eq_lem_23790 := h.core_arithmetic_eq_lem_22500 ε ψ cn
    val_fld_2226 := h.core_arithmetic_le_lem_6026
    c1 := core_arithmetic_le_lem_5160 (CoreArithmeticNs3786.add h.core_arithmetic_eq_lem_8192 CoreArithmeticNs3786.mvpoly_poly_eq_lem) h.tensorPower.c₁.lo (by tac_step_8 h)
    g1 := h.core_arithmetic_le_lem_5404 ε ψ cn
    val_fld_146 := h.core_arithmetic_le_lem_2036
    val_fld_3750 := h.core_arithmetic_le_lem_1910
    prop_fld_1770 := h.core_arithmetic_le_lem_3578
    prop_fld_1600 := h.core_arithmetic_le_lem_1520
    acc := h.core_arithmetic_le_lem_672 ε ψ cn
    wittSubspaceDef_534 := h.core_arithmetic_lt_lem_880 ε ψ cn }

end PlacedTensorLiouville.PlaquetteModels.Choice
