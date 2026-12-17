module
public import Proofs.Measure.MeasureIntegralFilterExists2
public import Proofs.Measure.MeasureIntegrableIntegralLe53
import Proofs.Measure.MeasurableMeasureIntegrableDefs4

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs3481
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833.Field

variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏)

theorem le_of_nnreal_lem_72 {x F : aux_sym_6440 𝔏} (hx : x.aux_sym_181 = 0) (hF : F.aux_sym_181 = 0) {ρ : ℝ≥0} (hρ : 0 < ρ) (a : ℝ≥0) :
    v.b (x ⊞₂ ρ • F) (v.aux_sym_344 (a • F)) ≤
      a * (ρ * aux_sym_2804 F ^ 2 + aux_sym_6129 x F + aux_sym_2804 x ^ 2 / (2 * ρ)) := by
  have hm := v.aux_sym_1852
  have h_step_39170 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have h_step_9341 : (x ⊞₂ ρ • F).aux_sym_181 = 0 := by
    rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, hx, hF]; simp
  have haM : (a • F).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hF]; simp
  have hb := (le_abs_self _).trans (v.dist_le_lem_175 (x ⊞₂ ρ • F) (v.aux_sym_344 (a • F)))
  rw [v.dist_eq_lem_21] at hb
  set Y := aux_sym_2804 (x ⊞₂ ρ • F).aux_sym_2728 with h_step_47949
  set N := aux_sym_2804 (a • F).aux_sym_2728 with h_step_50861
  have h_step_33655 : 0 ≤ Y := aux_sym_6881 _
  have aux_sym_6804 : 0 ≤ N := aux_sym_6881 _
  have hF0 : 0 ≤ aux_sym_2804 F := aux_sym_6881 _
  have h_step_33477 : Y ^ 2 = aux_sym_2804 x ^ 2 + (ρ : ℝ) ^ 2 * aux_sym_2804 F ^ 2 + 2 * ρ * aux_sym_6129 x F := by
    rw [h_step_47949, aux_sym_6440.aux_eq_lem_10909 hm, h_step_9341, aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359]; ring
  have hN2 : N ^ 2 = ((a : ℝ) * aux_sym_2804 F) ^ 2 := by
    rw [h_step_50861, aux_sym_6440.aux_eq_lem_10909 hm, haM, aux_eq_lem_14871]; ring
  have haF : 0 ≤ (a : ℝ) * aux_sym_2804 F := mul_nonneg a.2 hF0
  have hN : N = a * aux_sym_2804 F := by
    nlinarith [sq_nonneg (N - a * aux_sym_2804 F), sq_nonneg (N + a * aux_sym_2804 F)]
  have key : Y * aux_sym_2804 F ≤ Y ^ 2 / (2 * ρ) + ρ * aux_sym_2804 F ^ 2 / 2 := by
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Y - ρ * aux_sym_2804 F), h_step_39170]
  have heq : Y ^ 2 / (2 * ρ) + ρ * aux_sym_2804 F ^ 2 / 2 = ρ * aux_sym_2804 F ^ 2 + aux_sym_6129 x F + aux_sym_2804 x ^ 2 / (2 * ρ) := by
    rw [h_step_33477]; field_simp; ring
  calc v.b (x ⊞₂ ρ • F) (v.aux_sym_344 (a • F)) ≤ Y * N := hb
    _ = a * (Y * aux_sym_2804 F) := by rw [hN]; ring
    _ ≤ a * (Y ^ 2 / (2 * ρ) + ρ * aux_sym_2804 F ^ 2 / 2) := mul_le_mul_of_nonneg_left key a.2
    _ = _ := by rw [heq]

theorem aux_le_lem_8508 {F : aux_sym_6440 𝔏} (hF : F.aux_sym_181 = 0) (ρ a : ℝ≥0) :
    a * ρ * aux_sym_2804 F ^ 2 ≤ v.b (ρ • F) (v.aux_sym_344 (a • F)) := by
  have hm := v.aux_sym_1852
  have h := (v.dist_eq_zero_lem_4 (ρ • F) (a • F)).1
  rw [aux_sym_6440.aux_eq_lem_6867 hm, aux_sym_3973, aux_sym_2604, aux_sym_6440.aux_sym_1080, aux_sym_6440.aux_sym_1080, hF] at h
  nlinarith [h]

end aux_sym_9833.Field.AuxNs305.AuxNs3481
