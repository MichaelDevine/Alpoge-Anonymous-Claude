import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.NumberField.NumberFieldPlaceIdealEq24

namespace AuxNs288

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace aux_sym_193

theorem complex_norm_le_of_number_field_lem_2 (hFE : numberFieldComplexDerivDef) (hO : CompletedCharacterGrowth) (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ s : ℂ, ‖aux_sym_7919 hFE K s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) := by
  set D : ℝ := |(discr K : ℝ)| with h_step_7547
  have hD1 : (1 : ℝ) ≤ D := by
    rw [h_step_7547, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hD0 : (0 : ℝ) < D := lt_of_lt_of_le one_pos hD1
  have ha : ((D : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD0.ne'
  set ℓ : ℝ := Real.log D with hℓ
  have h_step_6812 : 0 ≤ ℓ := Real.log_nonneg hD1
  set h_step_30717 : ℂ → ℂ := fun s => ((D : ℝ) : ℂ) ^ (-(s / 2)) * aux_sym_7919 hFE K s with h_step_17685
  have hdiff : Differentiable ℂ h_step_30717 := by
    intro s
    refine DifferentiableAt.mul ?_ (complex_deriv_lem_117 hFE K s)
    exact DifferentiableAt.const_cpow ((differentiableAt_id.div_const 2).neg) (Or.inl ha)
  have hmul : ∀ s : ℂ, ((D : ℝ) : ℂ) ^ (-(s / 2)) * ((D : ℝ) : ℂ) ^ (s / 2) = 1 := by
    intro s
    rw [Complex.cpow_neg]
    refine inv_mul_cancel₀ ?_
    rw [Complex.cpow_def_of_ne_zero ha]
    exact Complex.exp_ne_zero _
  have heq : ∀ s : ℂ, 1 < s.re →
      h_step_30717 s = s * (s - 1) * (aux_sym_851.aux_sym_62 K).aux_sym_146 s * (aux_sym_851.aux_sym_62 K).complexCoeffDef s := by
    intro s hs
    simp only [h_step_17685]
    rw [complex_eq_lem_151 hFE K hs, aux_sym_851.complex_eq_lem_204, aux_sym_851.aux_sym_7032]
    have h1 := hmul s
    calc ((D : ℝ) : ℂ) ^ (-(s / 2)) * (s * (s - 1) * ((D : ℝ) : ℂ) ^ (s / 2) *
          Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s)
        = (((D : ℝ) : ℂ) ^ (-(s / 2)) * ((D : ℝ) : ℂ) ^ (s / 2)) * (s * (s - 1) *
          (Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s) := by
          ring
      _ = _ := by rw [h1, one_mul]
  obtain ⟨C₀, hC₀⟩ := hO K (aux_sym_851.aux_sym_62 K) h_step_30717 hdiff heq
  set C₁ : ℝ := max C₀ 1 with hC₁
  have h_step_37859 : (1 : ℝ) ≤ C₁ := le_max_right _ _
  have h_step_12040 : (0 : ℝ) ≤ C₁ := zero_le_one.trans h_step_37859
  have hb₁ : ∀ s : ℂ, ‖h_step_30717 s‖ ≤ C₁ * Real.exp (C₁ * ‖s‖ ^ (3 / 2 : ℝ)) := by
    intro s
    have ht : 0 ≤ ‖s‖ ^ (3 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg s) _
    calc ‖h_step_30717 s‖ ≤ C₀ * Real.exp (C₀ * ‖s‖ ^ (3 / 2 : ℝ)) := hC₀ s
      _ ≤ C₁ * Real.exp (C₀ * ‖s‖ ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ C₁ * Real.exp (C₁ * ‖s‖ ^ (3 / 2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ h_step_12040
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)
  refine ⟨C₁ * Real.exp ℓ + C₁ + ℓ, fun s => ?_⟩
  set t : ℝ := ‖s‖ ^ (3 / 2 : ℝ) with h_step_40009
  have ht : 0 ≤ t := Real.rpow_nonneg (norm_nonneg s) _
  have hst : ‖s‖ ≤ 1 + t := by
    rcases le_total ‖s‖ 1 with h | h
    · linarith
    · have : ‖s‖ ^ (1 : ℝ) ≤ ‖s‖ ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h (by norm_num)
      rw [Real.rpow_one] at this
      linarith
  have aux_sym_8919 : (s / 2).re ≤ 1 + t := by
    have h1 : s.re ≤ ‖s‖ := Complex.re_le_norm s
    have h2 : (s / 2).re = s.re / 2 := by simp
    rw [h2]
    have := norm_nonneg s
    linarith
  have hsplit : aux_sym_7919 hFE K s = ((D : ℝ) : ℂ) ^ (s / 2) * h_step_30717 s := by
    simp only [h_step_17685]
    rw [← mul_assoc, mul_comm (((D : ℝ) : ℂ) ^ (s / 2)), hmul s, one_mul]
  have aux_sym_5406 : ‖((D : ℝ) : ℂ) ^ (s / 2)‖ ≤ Real.exp ℓ * Real.exp (ℓ * t) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hD0, Real.rpow_def_of_pos hD0, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [← hℓ]
    nlinarith
  have h_step_4308 : 0 ≤ C₁ * Real.exp ℓ := mul_nonneg h_step_12040 (Real.exp_pos _).le
  rw [hsplit, norm_mul]
  calc ‖((D : ℝ) : ℂ) ^ (s / 2)‖ * ‖h_step_30717 s‖
      ≤ (Real.exp ℓ * Real.exp (ℓ * t)) * (C₁ * Real.exp (C₁ * t)) :=
        mul_le_mul aux_sym_5406 (hb₁ s) (norm_nonneg _) (by positivity)
    _ = (C₁ * Real.exp ℓ) * Real.exp ((ℓ + C₁) * t) := by
        rw [add_mul, Real.exp_add]; ring
    _ ≤ (C₁ * Real.exp ℓ + C₁ + ℓ) * Real.exp ((C₁ * Real.exp ℓ + C₁ + ℓ) * t) := by
        refine mul_le_mul (by linarith) ?_ (Real.exp_pos _).le (by linarith)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht)

end aux_sym_193

end AuxNs288
