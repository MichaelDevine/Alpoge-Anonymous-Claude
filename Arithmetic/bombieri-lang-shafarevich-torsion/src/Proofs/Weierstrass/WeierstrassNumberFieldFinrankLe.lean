module
public import Proofs.NumberField.NumberFieldComputableCard

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 NumberField Real Module

private lemma aux_le_lem_1122 {n X T a D : ℝ} (hn : 0 ≤ n) (ha : 0 ≤ a) (hD : 0 ≤ D)
    (h : (1 - 5 * (1 / (36 * n + 40 + 1))) / 6 * X ≤
      (1 + 1 / (36 * n + 40 + 1)) * (T + 8) + a * (1 + D)) :
    X ≤ (6 + 1 / (n + 1)) * T + 56 + 7 * (a * (1 + D)) := by
  have hc : 0 < 36 * n + 41 := by linarith
  have hm : 0 < n + 1 := by linarith
  have e1 : (1 - 5 * (1 / (36 * n + 40 + 1))) / 6 = 6 * (n + 1) / (36 * n + 41) := by
    field_simp; ring
  have e2 : 1 + 1 / (36 * n + 40 + 1) = (36 * n + 42) / (36 * n + 41) := by
    field_simp; ring
  rw [e1, e2] at h
  have hk : 0 < (36 * n + 41) / (6 * (n + 1)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left h hk.le
  have l1 : (36 * n + 41) / (6 * (n + 1)) * (6 * (n + 1) / (36 * n + 41) * X) = X := by
    field_simp
  have aux_sym_1247 : (36 * n + 41) / (6 * (n + 1)) *
      ((36 * n + 42) / (36 * n + 41) * (T + 8) + a * (1 + D)) =
        (6 + 1 / (n + 1)) * (T + 8) + (36 * n + 41) / (6 * (n + 1)) * (a * (1 + D)) := by
    field_simp; ring
  rw [l1, aux_sym_1247] at hmul
  have h_step_5530 : (36 * n + 41) / (6 * (n + 1)) ≤ 7 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hp : 0 ≤ a * (1 + D) := by positivity
  have h_step_33795 : (36 * n + 41) / (6 * (n + 1)) * (a * (1 + D)) ≤ 7 * (a * (1 + D)) :=
    mul_le_mul_of_nonneg_right h_step_5530 hp
  have hδ : 1 / (n + 1) ≤ 1 := by rw [div_le_one hm]; linarith
  have h_step_21241 : (6 + 1 / (n + 1)) * (T + 8) = (6 + 1 / (n + 1)) * T + 8 * (6 + 1 / (n + 1)) := by
    ring
  linarith

private lemma log_le_lem_384 (F : Type) [Field F] [NumberField F] :
    0 ≤ log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

private lemma log_le_lem_736 : log (1728 : ℝ) ≤ 28 := by
  have h1 : log (1728 : ℝ) ≤ log ((2 : ℝ) ^ 11) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  have h2 := Real.log_two_lt_d9
  push_cast at h1
  linarith

theorem aux_lem_31483 : auxDef_1712 := by
  intro h_step_31185 h_step_22293 h_step_4434 h_step_400 A hA
  have key : ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
        max (logMinDisc_2 W) (ht (aux_sym_4971 W) - log 1728) ≤
          (6 + 1 / ((m : ℝ) + 1)) * logTameCond_2 W + 56 +
            7 * ((A d (szpiroIndex_2 m) : ℝ) * (1 + log |(discr F : ℝ)|)) := by
    intro d m F _ _ hd W hΔ
    have hidx : ((szpiroIndex_2 m : ℕ) : ℝ) = 36 * (m : ℝ) + 40 := by
      simp only [szpiroIndex_2]; push_cast; ring
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hε0 : (0 : ℝ) < 1 / ((szpiroIndex_2 m : ℝ) + 1) := by rw [hidx]; positivity
    have aux_sym_3785 : 1 / ((szpiroIndex_2 m : ℝ) + 1) < 1 / 5 := by
      rw [hidx, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h := h_step_31185 d _ _ hε0 aux_sym_3785 (hA d (szpiroIndex_2 m)) h_step_22293 h_step_4434 h_step_400 F hd W hΔ
    rw [hidx] at h
    exact aux_le_lem_1122 hm (Nat.cast_nonneg _) (log_le_lem_384 F) h
  have hfin : ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
        max (logMinDisc_2 W) (ht (aux_sym_4971 W) - log 1728) + log 1728 ≤
          (6 + 1 / ((m : ℝ) + 1)) * logTameCond_2 W +
            (auxDef_13226 A d m : ℝ) * (1 + log |(discr F : ℝ)|) := by
    intro d m F _ _ hd W hΔ
    have hk := key d m F hd W hΔ
    have hD := log_le_lem_384 F
    have hl := log_le_lem_736
    simp only [auxDef_13226]
    push_cast
    have e : 7 * ((A d (szpiroIndex_2 m) : ℝ) + 12) * (1 + log |(discr F : ℝ)|) =
        7 * ((A d (szpiroIndex_2 m) : ℝ) * (1 + log |(discr F : ℝ)|)) + 84 +
          84 * log |(discr F : ℝ)| := by ring
    rw [e]
    linarith
  have aux_sym_5417 : 0 ≤ log (1728 : ℝ) := Real.log_nonneg (by norm_num)
  refine ⟨fun d m F _ _ hd W hΔ => ?_, fun d m F _ _ hd W hΔ => ?_⟩
  · have := hfin d m F hd W hΔ
    have := le_max_left (logMinDisc_2 W) (ht (aux_sym_4971 W) - log 1728)
    linarith
  · have := hfin d m F hd W hΔ
    have := le_max_right (logMinDisc_2 W) (ht (aux_sym_4971 W) - log 1728)
    linarith

end AuxNs3019
