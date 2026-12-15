module
public import Proofs.LinearRecurrence.ExplicitInequalitiesCoreArithmeticNs2778
import Proofs.LinearRecurrence.LinearRecurrenceNs154LinearRecurrenceEq

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities

open Polynomial

namespace CoreArithmeticNs2778

theorem log_le_lem_1168 {f : ℤ[X]} (hf : f ≠ 0) {H : ℕ} (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) :
    (1 : ℝ) ≤ H := by
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have h1 : (1 : ℤ) ≤ |f.leadingCoeff| := Int.one_le_abs hlc
  have h2 : (1 : ℤ) ≤ (H : ℤ) := h1.trans (hH f.natDegree)
  exact_mod_cast h2

theorem log_abs_le_lem_94 {c : ℤ} {H : ℕ} (h_le_hyp_1782 : (1 : ℝ) ≤ H) (hc : |c| ≤ (H : ℤ)) :
    Real.log (max 1 |(c : ℝ)|) ≤ Real.log H := by
  have hcR : |(c : ℝ)| ≤ (H : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast hc
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le h_le_hyp_1782 hcR)

end CoreArithmeticNs2778

open CoreArithmeticNs2778 in
theorem core_arithmetic_eq_lem_4072 : CoreArithmeticNs2778 := by
  intro T hT f hsep hd H n hH a b hab coeff_ne_zero_of_val_lem
  set d := f.natDegree
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    simp [d] at hd
  have h_le_hyp_1782 := log_le_lem_1168 core_arithmetic_eq_zero_lem_46 hH
  have hδ : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hA : (0 : ℝ) ≤ (T (d + 1) n : ℝ) := Nat.cast_nonneg _
  have hF := hT (d + 1) n (by omega)
  have key := Arithmetic2.LinearRecurrenceNs154.exp_abs_le_of_log_coprime_lem (n := d) hd hδ hA hF rfl hsep
    (B := Real.log H) (fun i => log_abs_le_lem_94 h_le_hyp_1782 (hH i)) hab coeff_ne_zero_of_val_lem
  set x : ℝ := ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * (T (d + 1) n : ℝ) * (1 + Real.log H)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1))
      = Real.exp x * (Real.exp (-x) * max |(a : ℝ)| |(b : ℝ)| ^ ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1))) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ Real.exp x * (AbcStatement.naturalRadical (b * Corollaries.coeffNatDegSumDef_18 f a b).natAbs : ℝ) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
