module

public import Proofs.Complex.ComplexCardSum
public import Proofs.Measure.MeasurableMeasureIntegrableEq38
public import Proofs.Measure.MeasureIntegrableIntegral67

@[expose] public section

namespace aux_sym_10207

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

theorem AuxNs208.integral_card_lem (D : AuxNs208 sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    1 / (2 * Real.pi) * ∫ t : ℝ, D.complexCardSumDef σ ξ h (2 + t * I) =
      complexDef_342 ξ h 1 / Fintype.card G +
        1 / (2 * Real.pi) * ∫ t : ℝ, D.complexCardSumDef σ ξ h (3 / 5 + t * I) := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set c : ℂ := complexDef_342 ξ h 1 / Fintype.card G with hc
  have aux_sym_2202 : ∀ s : ℂ, s ≠ 1 → s + 1 ≠ 0 → D.complexCardSumDef σ ξ h s =
      AuxNs3429.complexCardSumDef_2 D σ ξ h s + c * ((2 : ℂ) / ((s - 1) * (s + 1))) := by
    intro s hs1 aux_sym_4074
    have h_step_28023 : s - 1 ≠ 0 := sub_ne_zero.2 hs1
    unfold AuxNs208.complexCardSumDef AuxNs3429.complexCardSumDef_2
    rw [dslope_of_ne _ hs1, slope_def_field]
    rw [hc]
    norm_num
    field_simp
    ring
  have h_step_39849 : ∀ x : ℝ, x ≠ 1 → x ≠ -1 → ∀ t : ℝ, D.complexCardSumDef σ ξ h (x + t * I) =
      AuxNs3429.complexCardSumDef_2 D σ ξ h (x + t * I) + c * ((2 : ℂ) / ((x + t * I - 1) * (x + t * I + 1))) := by
    intro x hx1 hx2 t
    refine aux_sym_2202 _ (fun e => hx1 ?_) (fun e => hx2 ?_)
    · have := congrArg Complex.re e
      simpa using this
    · have := congrArg Complex.re e
      simp at this
      linarith
  obtain ⟨hM2, h_step_10840, hM⟩ := AuxNs3429.integrable_integral_eq_lem_3
  obtain ⟨h_step_43708, h_step_53069, hH⟩ := AuxNs3429.integrable_integral_eq_lem_9 D σ hξ hh
  have e2 : ∫ t : ℝ, D.complexCardSumDef σ ξ h (2 + t * I) =
      (∫ t : ℝ, AuxNs3429.complexCardSumDef_2 D σ ξ h (2 + t * I)) +
        c * ∫ t : ℝ, (2 : ℂ) / ((2 + t * I - 1) * (2 + t * I + 1)) := by
    rw [← integral_const_mul, ← integral_add h_step_43708 (hM2.const_mul c)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have := h_step_39849 2 (by norm_num) (by norm_num) t
    push_cast at this
    exact this
  have h_step_41536 : ∫ t : ℝ, D.complexCardSumDef σ ξ h (3 / 5 + t * I) =
      (∫ t : ℝ, AuxNs3429.complexCardSumDef_2 D σ ξ h (3 / 5 + t * I)) +
        c * ∫ t : ℝ, (2 : ℂ) / ((3 / 5 + t * I - 1) * (3 / 5 + t * I + 1)) := by
    rw [← integral_const_mul, ← integral_add h_step_53069 (h_step_10840.const_mul c)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have := h_step_39849 (3 / 5) (by norm_num) (by norm_num) t
    push_cast at this
    exact this
  rw [e2, h_step_41536, hH]
  linear_combination c * hM

end aux_sym_10207
