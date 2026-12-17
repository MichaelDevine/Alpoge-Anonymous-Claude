module
public import Proofs.Measure.MeasureMatrixEventually3
import Proofs.Matrix.MatrixDetLog5

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs273
variable {A : aux_sym_279} (d : AuxNs273 A)

private theorem aux_le_lem_2947 {R R₀ R₁ : ℕ} {C₁ C₂ C₃ C : ℝ} (h₀ : 1 ≤ R₀) (h₁ : 1 ≤ R₁) (c₁ : 0 ≤ C₁) (c₂ : 0 ≤ C₂)
    (c₃ : 0 ≤ C₃) (hC : 329 + 8 * C₁ + C₂ + 2 * C₃ ≤ C) (hR : R = 3 * R₀ + R₁) :
    Real.log 2 * (R₁ * R) + C₂ * R ^ 2 * Real.log (2 * R) + (Real.log 2 * (4 * R₁ * (R + R₀)) +
        aux_sym_9945 (2 * R + 2 * R₁) + 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * aux_sym_9945 (4 * R₀ + 3)) +
        3 * aux_sym_9945 ((2 * R₀ + 2) * (2 * R₁) + (2 * R + 2 * R₁))) +
      C₁ * ((2 * R : ℕ) : ℝ) ^ 2 * Real.log (2 * ((1 : ℕ) : ℝ) * ((2 * R : ℕ) : ℝ)) ≤
      C * R ^ 3 * Real.log (2 * R) := by
  have n : 1 ≤ R := by omega
  have m₁ := AuxNs2728.aux_le_lem_5963 (m := 2 * R + 2 * R₁) n (by subst hR; nlinarith)
  have m₂ := AuxNs2728.aux_le_lem_5963 (m := 4 * R₀ + 3) n (by subst hR; nlinarith)
  have m₃ := AuxNs2728.aux_le_lem_5963 (m := (2 * R₀ + 2) * (2 * R₁) + (2 * R + 2 * R₁)) n (by subst hR; nlinarith)
  have hR' : (R : ℝ) = 3 * R₀ + R₁ := by exact_mod_cast hR
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast h₀
  have r₁ : (1 : ℝ) ≤ R₁ := by exact_mod_cast h₁
  push_cast
  set r : ℝ := (R : ℝ)
  set L := Real.log (2 * r)
  have l₂ : Real.log 2 ≤ L := Real.log_le_log two_pos (by linarith)
  have l₀ : Real.log (2 * R₀) ≤ L := Real.log_le_log (by linarith) (by linarith)
  have l₄ : Real.log (2 * 1 * (2 * r)) ≤ 2 * L := by
    rw [two_mul L, ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have L₀ : 0 ≤ L := l₂.trans' (Real.log_nonneg one_le_two)
  have Q₀ : 0 ≤ r ^ 2 * L := by positivity
  have Q₁ : r ^ 2 * L ≤ r * (r ^ 2 * L) := le_mul_of_one_le_left Q₀ (by linarith)
  have t₁ := mul_le_mul l₂ (show (R₁ : ℝ) * r ≤ r ^ 2 by nlinarith) (by positivity) L₀
  have t₃ := mul_le_mul l₂ (show 4 * (R₁ : ℝ) * (r + R₀) ≤ 8 * r ^ 2 by nlinarith) (by positivity) L₀
  have h_step_11215 := mul_le_mul_of_nonneg_left l₄ (show 0 ≤ C₁ * (2 * r) ^ 2 by positivity)
  have tm : C₃ * (R₀ ^ 2 * Real.log (2 * R₀)) ≤ C₃ * (r ^ 2 * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (by nlinarith) l₀ (Real.log_nonneg (by linarith)) (by positivity)) c₃
  have inner : C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * aux_sym_9945 (4 * R₀ + 3) ≤ (C₃ + 96) * (r ^ 2 * L) := by
    push_cast at m₂
    linarith
  have t₅ := (mul_le_mul_of_nonneg_left inner (show (0 : ℝ) ≤ 2 * R₁ by positivity)).trans
    (mul_le_mul_of_nonneg_right (show (2 : ℝ) * R₁ ≤ 2 * r by linarith) (by positivity))
  have k₁ := mul_le_mul_of_nonneg_left Q₁ c₁
  have k₂ := mul_le_mul_of_nonneg_left Q₁ c₂
  have aux_sym_7269 := mul_le_mul_of_nonneg_right hC (show 0 ≤ r * (r ^ 2 * L) by positivity)
  push_cast at m₁ m₃
  nlinarith

theorem eventually_filter_lem_2 : ∀ᶠ C in atTop, d.coprimeLogDef_2 C := by
  obtain ⟨C₁, aux_sym_9676, hC₁⟩ := (d.eventually_filter_lem_4.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, aux_sym_9551, hC₂⟩ := (d.eventually_filter_lem_35.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₃, h_step_28926, tow⟩ := d.log_le_lem_195
  filter_upwards [eventually_ge_atTop (329 + 8 * C₁ + C₂ + 2 * C₃)] with C hC
  intro a b c E R₀ R₁ ν a_pos hab add aux_sym_1175 aux_sym_7542 aux_sym_5161 fin range aux_sym_6674 off
  have h : AuxNs2728.AuxNs391 a b c E R₀ R₁ ν := ⟨a_pos, hab, add, aux_sym_1175, aux_sym_7542, aux_sym_5161, fin, range, aux_sym_6674, off⟩
  have hac : a ≤ c := add ▸ Nat.le_add_right a b
  have ha : (0 : ℝ) < a := by exact_mod_cast a_pos
  have hc : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hx : (1 : ℚ) ≤ |(c / a : ℚ)| := by
    rw [abs_of_nonneg (by positivity), one_le_div (by exact_mod_cast a_pos)]
    exact_mod_cast hac
  have h_step_27921 := tow (E.z 0) R₀ (c / a) (fin 0) (by simpa using h.int 0) hx
  rw [show |((c / a : ℚ) : ℝ)| = c / a by push_cast; exact abs_of_pos (div_pos hc ha)] at h_step_27921
  have lo := h.aux_sym_277 d h_step_27921
  have up := h.aux_sym_325 d aux_sym_9551
  have G := aux_sym_9676 h.aux_sym_162 ν (2 * E.aux_sym_5734) (by rw [h.aux_eq_lem_12829, h.aux_sym_5734]; omega)
  have H₁ : h.aux_sym_162.H = 1 := rfl
  simp only [show ∀ v, h.aux_sym_162.z v = E.z v.castSucc from fun _ => rfl, H₁, Fin.sum_univ_three,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc] at G
  have M := aux_le_lem_2947 aux_sym_7542 aux_sym_5161 hC₁ hC₂ h_step_28926 hC h.aux_sym_5734
  have lc := mul_nonneg (sq_nonneg (R₁ : ℝ)) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c) : (1 : ℝ) ≤ c))
  linarith

end AuxNs273
end aux_sym_4249
