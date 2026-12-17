module
public import Proofs.Polynomial.PolyExpLog
import Proofs.NumberField.NumberFieldPolyPrime2

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439

open Polynomial

namespace AuxNs4742

theorem aux_le_lem_7521 {f : ℤ[X]} (hf : f ≠ 0) {H : ℕ} (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) :
    (1 : ℝ) ≤ H := by
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have h1 : (1 : ℤ) ≤ |f.leadingCoeff| := Int.one_le_abs hlc
  have h2 : (1 : ℤ) ≤ (H : ℤ) := h1.trans (hH f.natDegree)
  exact_mod_cast h2

theorem log_le_lem_391 {c : ℤ} {H : ℕ} (h_step_6656 : (1 : ℝ) ≤ H) (hc : |c| ≤ (H : ℤ)) :
    Real.log (max 1 |(c : ℝ)|) ≤ Real.log H := by
  have hcR : |(c : ℝ)| ≤ (H : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast hc
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le h_step_6656 hcR)

end AuxNs4742

open AuxNs4742 in
theorem aux_lem_5300 : AuxNs4742 := by
  intro T hT f hsep hd H n hH a b hab aux_sym_8036
  set d := f.natDegree
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    simp [d] at hd
  have h_step_6656 := aux_le_lem_7521 aux_sym_706 hH
  have hδ : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hA : (0 : ℝ) ≤ (T (d + 1) n : ℝ) := Nat.cast_nonneg _
  have hF := hT (d + 1) n (by omega)
  have key := aux_sym_5167.AuxNs6011.exp_le_of_poly_log_lem (n := d) hd hδ hA hF rfl hsep
    (B := Real.log H) (fun i => log_le_lem_391 h_step_6656 (hH i)) hab aux_sym_8036
  set x : ℝ := ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * (T (d + 1) n : ℝ) * (1 + Real.log H)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1))
      = Real.exp x * (Real.exp (-x) * max |(a : ℝ)| |(b : ℝ)| ^ ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1))) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ Real.exp x * (aux_sym_4157.aux_sym_9553 (b * AuxNs3019.aux_decl_911 f a b).natAbs : ℝ) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le

end aux_sym_5167.AuxNs6011.AuxNs3439
