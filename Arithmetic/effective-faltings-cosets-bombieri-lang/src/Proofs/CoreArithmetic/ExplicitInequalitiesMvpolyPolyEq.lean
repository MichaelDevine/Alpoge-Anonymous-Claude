module
public import Proofs.LinearRecurrence.ExplicitInequalitiesLinearRecurrence126
public import Proofs.LinearRecurrence.LinearRecurrenceNs154Separable18

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
open Polynomial Arithmetic2.LinearRecurrenceNs154

namespace CoreArithmeticNs346

theorem mvpoly_poly_eq_lem_186 (f : ℤ[X]) (c : ℚ) (z : ℂ) :
    aeval z ((f.map (Int.castRingHom ℚ)).comp (X + C c)) = aeval (z + (c : ℂ)) f := by
  rw [aeval_comp]
  have e : f.map (Int.castRingHom ℚ) = f.map (algebraMap ℤ ℚ) := rfl
  rw [e, aeval_map_algebraMap]
  simp

theorem coprime_prop_of_coeff_abs_lem (hR : CoreArithmeticNs456) {f : ℤ[X]} {H : ℕ} (hf : f ≠ 0)
    (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) {s t : ℤ} (hst : ((2 * H + 2 : ℕ) : ℤ) < |s - t|) :
    IsCoprime ((f.map (Int.castRingHom ℚ)).comp (X + C (s : ℚ)))
      ((f.map (Int.castRingHom ℚ)).comp (X + C (t : ℚ))) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
  intro z
  by_contra h
  push Not at h
  rw [mvpoly_poly_eq_lem_186, mvpoly_poly_eq_lem_186] at h
  have hs := hR f H hf hH _ h.1
  have ht := hR f H hf hH _ h.2
  have e : (z + (((s : ℚ)) : ℂ)) - (z + (((t : ℚ)) : ℂ)) = ((s - t : ℤ) : ℂ) := by push_cast; ring
  have hle : ‖((s - t : ℤ) : ℂ)‖ ≤ 2 * (H : ℝ) + 2 := by
    rw [← e]
    calc _ ≤ ‖z + (((s : ℚ)) : ℂ)‖ + ‖z + (((t : ℚ)) : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  rw [Complex.norm_intCast] at hle
  have hst' : (2 * (H : ℝ) + 2) < |((s - t : ℤ) : ℝ)| := by exact_mod_cast hst
  linarith

end CoreArithmeticNs346

theorem core_arithmetic_ne_zero_lem_94 (hR : CoreArithmeticNs456) : CoreArithmeticNs346 := by
  intro f H hf hH S hS
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (Polynomial.map_zero _)
  rw [LinearRecurrenceNs132.prod_mem_lem_100]
  exact separable_prod' (fun s hs t ht coeff_ne_zero_of_val_lem => CoreArithmeticNs346.coprime_prop_of_coeff_abs_lem hR core_arithmetic_eq_zero_lem_46 hH (hS s hs t ht coeff_ne_zero_of_val_lem))
    (fun s _ => LinearRecurrenceNs132.separable_prop_lem_18 hf _)

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
