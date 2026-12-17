module

public import Proofs.Measure.MeasureMatrixEventually
import Proofs.Matrix.MatrixDetLog

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs273
variable {A : aux_sym_279} (d : AuxNs273 A)

theorem eventually_filter_lem_2 : ∀ᶠ C in atTop, d.coprimeLogDef_2 C := by
  obtain ⟨C₁, star, hC₁⟩ := (d.eventually_filter_lem_35.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, aux_sym_9676, hC₂⟩ := (d.eventually_filter_lem_4.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₃, h_step_28926, h_step_27921⟩ := d.log_le_lem_195
  filter_upwards [eventually_ge_atTop (C₁ + 8 * C₂ + 2 * C₃ + 329)] with C hC a b c E R₀ R₁ ν ha hab add aux_sym_1175 hR₀ hR₁
    fin range aux_sym_6674 off
  have h : AuxNs2728.AuxNs391 a b c E R₀ R₁ ν := ⟨ha, hab, add, aux_sym_1175, hR₀, hR₁, fin, range, aux_sym_6674, off⟩
  have aux_sym_5734 := h.aux_sym_5734
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have aux_sym_8097 := h_step_27921 _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at aux_sym_8097
  have above := h.aux_sym_325 d star
  have below := h.aux_sym_277 d aux_sym_8097
  have sections := aux_sym_9676 h.aux_sym_162 ν (2 * E.aux_sym_5734) (by rw [h.aux_eq_lem_12829]; omega)
  simp only [AuxNs2728.AuxNs391.aux_sym_162, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.logSumDef_23 ν (h.aux_sym_162.aux_decl_973 (2 * E.aux_sym_5734)) at sections
  have m₁ := AuxNs2728.aux_le_lem_5963 (m := 2 * E.aux_sym_5734 + 2 * R₁) (n := E.aux_sym_5734) (by omega) (by nlinarith)
  have m₂ := AuxNs2728.aux_le_lem_5963 (m := 4 * R₀ + 3) (n := E.aux_sym_5734) (by omega) (by nlinarith)
  have m₃ := AuxNs2728.aux_le_lem_5963 (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.aux_sym_5734 + 2 * R₁)) (n := E.aux_sym_5734) (by omega) (by nlinarith)
  have n₀ : (R₀ : ℝ) ≤ E.aux_sym_5734 := by exact_mod_cast (by omega : R₀ ≤ E.aux_sym_5734)
  have n₁ : (R₁ : ℝ) ≤ E.aux_sym_5734 := by exact_mod_cast (by omega : R₁ ≤ E.aux_sym_5734)
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have r₁ : (0 : ℝ) ≤ R₁ := R₁.cast_nonneg
  generalize (E.aux_sym_5734 : ℝ) = n at *
  have hn : 1 ≤ n := r₀.trans n₀
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have l₀ : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log two_pos (by linarith)
  have l₁ : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have l₂ : Real.log (2 * (2 * n)) ≤ 2 * Real.log (2 * n) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith
  have l₃ : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  generalize Real.log (2 * n) = L at *
  have hL : 0 ≤ L := two.trans l₀
  have aux_sym_8728 : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by norm_num)) hL
  have e₁ : Real.log 2 * (R₁ * n) ≤ L * (n * n) := by gcongr
  have e₂ : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ L * (4 * n * (n + n)) := by gcongr
  have e₃ : 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * aux_sym_9945 (4 * R₀ + 3)) ≤
      2 * n * (C₃ * n ^ 2 * L + 3 * (32 * n ^ 2 * L)) := by
    have := aux_le_lem_949 (4 * R₀ + 3)
    gcongr
  have e₄ : C₂ * (2 * n) ^ 2 * Real.log (2 * (2 * n)) ≤ C₂ * (2 * n) ^ 2 * (2 * L) := by gcongr
  have e₅ := mul_le_mul_of_nonneg_left aux_sym_8728 hC₁
  have e₆ := mul_le_mul_of_nonneg_left aux_sym_8728 hC₂
  have e₇ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ n ^ 3 * L)
  have e₈ : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg c)
  linarith

end AuxNs273
end aux_sym_4249
