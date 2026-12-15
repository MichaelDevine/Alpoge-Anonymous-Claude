import Proofs.AbelianHeights.MatrixLinearNs2836VectorMatrixLinearNs2306
import Proofs.CoreArithmetic.ConvexMeasureNs2232CoreArithmeticLe
import Proofs.AbelianHeights.CombinatoricsGraphNs334LogHeightLe
import Proofs.CoreArithmetic.CoreArithmeticNs2522PolynomialRingsNe
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticMatrixPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522AbsEq1052

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MvPolynomial Arithmetic2.V.EffectiveForm NumberField Height Module Fintype CoreArithmeticNs2522 CombinatoricsGraphNs334 CoreArithmeticNs1168.K
open scoped Nat

namespace AbelianHeightsNs504

variable {H : ℕ → ℕ} {b n x : ℕ} (h : CoreArithmeticNs3170 H)
include h

theorem core_arithmetic_le_lem_2160 (hx : x ≤ H^[n] b) : abelianHeightsDef_400 x ≤ H^[n + 30] b := by
  unfold abelianHeightsDef_400
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232.sum_le_lem_896 h (by decide) (by omega)
    | apply Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232.core_arithmetic_le_lem_762 h | apply Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232.core_arithmetic_le_lem_5086 h
    | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_4050 (hx : x ≤ H^[n] b) : abelianHeightsDef_44 x ≤ H^[n + 32] b := by
  unfold abelianHeightsDef_44
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply core_arithmetic_le_lem_2160 h | apply Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232.core_arithmetic_le_lem_5086 h
    | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

end AbelianHeightsNs504

theorem abelian_heights_eq_lem_1540 : AbelianHeightsNs504 := by
  intro G G' hG hF g M k n A δ _ Φ hM h₄ hk hcov hsize e r hr h_step_hyp_42784 τ hτ
  obtain ⟨S, _, X, hA, decay, abs_le_lem_2164, fibre, -, s, hX⟩ := hF g M k n A δ Φ hM h₄ hk hcov hsize
  have h_step_hyp_8892 : M ≠ 0 := by
    have : 0 < coreArithmeticDef_1530 g := by
      unfold coreArithmeticDef_1530
      positivity
    omega
  obtain ⟨ξ, hξ, h₀, h₁⟩ := hX τ hτ
  obtain ⟨c, hc, hl⟩ := abs_le_lem_2164 r hr
  obtain ⟨s', val_fld_48, h_step_hyp_30254, c', d', c₀, -, -, -, hf⟩ := X.reduce s ξ hξ
  obtain ⟨j, hj⟩ := hl s' val_fld_48 h_step_hyp_30254
  have coeff_ne_zero_of_val_lem : X.form s' val_fld_48 j ≠ 0 := norm_pos_iff.1 ((mul_pos hc (Real.exp_pos _)).trans_le hj)
  have hΦ : Φ τ j ≠ 0 := by
    intro z
    have := congrFun hf j
    rw [h₁] at this
    simp only [z, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Pi.smul_apply,
      smul_eq_mul, pow_zero, mul_one] at this
    exact mul_ne_zero (pow_ne_zero _ c₀) coeff_ne_zero_of_val_lem this.symm
  refine ⟨fun z => hΦ (congrFun z j), ?_⟩
  rintro L _ _ i y w ⟨κ, hy⟩ ⟨κ', hw⟩
  obtain ⟨χ, hχ, ne⟩ := core_arithmetic_ne_zero_lem_420 core_arithmetic_eq_lem_21238 core_arithmetic_eq_lem_9618 h_step_hyp_8892 h₄ hτ
  have hle : 4 ^ g ≤ 4 * k * (4 ^ g * (e + 1)) := by
    have : 1 ≤ 4 * k * (e + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc 4 ^ g = 1 * 4 ^ g := (one_mul _).symm
      _ ≤ 4 * k * (e + 1) * 4 ^ g := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have card : Fintype.card (MatrixLinearNs1568 (Fin g) 2) + (4 * k * (4 ^ g * (e + 1)) - 4 ^ g) = 4 * k * (4 ^ g * (e + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
    omega
  have IsCoreArithmeticLePred472 : ((4 ^ g * (e + 1) : ℕ) : ℝ) * (4 * r) < Real.pi / (32 * ((g + 1)! : ℝ)) := by
    push_cast
    linarith
  have key := X.log_height_le_of_discr_finrank_lem hA (decay χ hχ) (abs_le_lem_2164 r hr) IsCoreArithmeticLePred472 card L i y 1 (w ^ 4) s ξ hξ κ 1
    ((n : ℂ) ^ 4 * κ' ^ 4) (h₀.trans hy) ((fibre s ξ).trans (funext fun _ => by simp))
    (h₁.trans (funext fun f => by simp [hw, mul_pow, mul_assoc])) fun c => by
      rw [h₀, core_arithmetic_eq_lem_9660 hτ.1]
      exact mul_ne_zero (Complex.exp_ne_zero _) (ne c)
  have hC : (abelianHeightsDef_44 (coreArithmeticDef_1312 (G (g + M + A)) (4 * k) 0 (4 ^ g * (e + 1))) : ℝ) ≤
      G' (g + M + k + A + e) := by
    have g₀ := hG.1
    have a₁ : G (g + M + A) ≤ G^[4] (g + M + k + A + e) :=
      g₀.up (i := 1) (g₀.1 (by omega : g + M + A ≤ g + M + k + A + e)) (by norm_num)
    have a₂ : 4 * k ≤ G^[4] (g + M + k + A + e) :=
      g₀.tensor_liouville_le_lem_8 (Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232.sum_le_lem_896 g₀ (by norm_num) (by norm_num))
        ((by omega : k ≤ g + M + k + A + e).trans (g₀.core_arithmetic_le_lem_262 3 _))
    have a₃ : 4 ^ g * (e + 1) ≤ G^[4] (g + M + k + A + e) :=
      g₀.tensor_liouville_le_lem_8 (g₀.artin_galois_le_of_nat_deg_lem (Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232.sum_le_lem_896 g₀ (by norm_num) (by norm_num))
          ((by omega : g ≤ g + M + k + A + e).trans (g₀.core_arithmetic_le_lem_262 2 _)))
        (g₀.log_le_lem_14 ((by omega : e ≤ g + M + k + A + e).trans (g₀.core_arithmetic_le_lem_262 2 _))
          (Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232.sum_le_lem_896 g₀ (by norm_num) (by norm_num)))
    have a₄ := Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232.core_arithmetic_le_lem_4080 g₀ a₁ a₂ (Nat.zero_le _) a₃
    exact_mod_cast hG.le (AbelianHeightsNs504.core_arithmetic_le_lem_4050 g₀ a₄) (by norm_num)
  rw [logHeight_pow, Nat.cast_sub hle] at key
  simp only [CharP.cast_eq_zero, zero_mul, add_zero] at key
  push_cast at key
  have d : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have Y := logHeight_nonneg y
  have P : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have u : (1 : ℝ) ≤ e + 1 := by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  generalize (4 : ℝ) ^ g = E at key P
  generalize (e : ℝ) + 1 = U at key u ⊢
  generalize (abelianHeightsDef_44 (coreArithmeticDef_1312 (G (g + M + A)) (4 * k) 0 (4 ^ g * (e + 1))) : ℝ) = C at key hC
  have q : (0 : ℝ) < 4 * E * U := mul_pos (by linarith) (by linarith)
  have v : ((k : ℝ) - 1 / U) * logHeight y * (4 * E * U) = 4 * k * (E * U) * logHeight y - 4 * E * logHeight y := by
    field_simp
  refine le_of_mul_le_mul_right ?_ q
  rw [v]
  have r₁ : C * finrank ℚ L ≤ 4 * E * U * (G' (g + M + k + A + e) * finrank ℚ L) := by
    have : (1 : ℝ) ≤ 4 * E * U := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hC d, mul_nonneg (Nat.cast_nonneg (α := ℝ) (G' (g + M + k + A + e))) d]
  nlinarith

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
