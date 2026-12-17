import Proofs.Measure.MeasurableMeasureIntegral49

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

namespace AuxNs2005

variable {κ : Type} [Field κ]

lemma aux_lem_14325 : aux_sym_3862.map (Int.castRingHom κ) =
    25 * X ^ 4 + 127 * X ^ 3 + 240 * X ^ 2 + 200 * X + 62 := by
  simp [aux_sym_3862]

lemma aux_lem_14419 : derivative (aux_sym_3862.map (Int.castRingHom κ)) =
    100 * X ^ 3 + 381 * X ^ 2 + 480 * X + 200 := by
  rw [aux_lem_14325]
  simp only [derivative_add, derivative_mul, derivative_X_pow, derivative_ofNat, derivative_X,
    Nat.cast_ofNat, C_ofNat]
  ring

lemma aux_lem_26827 (aux_sym_10106 : (6 : κ) ≠ 0) : IsCoprime (aux_sym_3862.map (Int.castRingHom κ))
    (derivative (aux_sym_3862.map (Int.castRingHom κ))) := by
  have h : C (6 : κ)⁻¹ * (6 : κ[X]) = 1 := by
    rw [← C_ofNat, ← C_mul, inv_mul_cancel₀ aux_sym_10106, C_1]
  refine ⟨C (6 : κ)⁻¹ * (10000 * X ^ 2 + 25400 * X + 15613),
    C (6 : κ)⁻¹ * (-2500 * X ^ 3 - 9525 * X ^ 2 - 11871 * X - 4840), ?_⟩
  rw [aux_lem_14419, aux_lem_14325]
  linear_combination h

lemma aux_ne_zero_lem_557 {a b c : κ} (h : c ≠ 0) (e : c = a * b) : a ≠ 0 := by
  rintro rfl
  exact h (by rw [e, zero_mul])

lemma aux_lem_20108 (r : ℕ) (hr : 0 < r) (h : (930 : κ) * r ≠ 0) :
    AuxNs168 (2 * r - 1) ((aux_sym_3862.map (Int.castRingHom κ)).comp (X ^ r)) := by
  have h_step_15525 : (930 : κ) ≠ 0 := left_ne_zero_of_mul h
  have hr' : (r : κ) ≠ 0 := right_ne_zero_of_mul h
  have h2 : (2 : κ) ≠ 0 := aux_ne_zero_lem_557 (b := 465) h_step_15525 (by norm_num)
  have h3 : (3 : κ) ≠ 0 := aux_ne_zero_lem_557 (b := 310) h_step_15525 (by norm_num)
  have h5 : (5 : κ) ≠ 0 := aux_ne_zero_lem_557 (b := 186) h_step_15525 (by norm_num)
  have h31 : (31 : κ) ≠ 0 := aux_ne_zero_lem_557 (b := 30) h_step_15525 (by norm_num)
  have aux_sym_10106 : (6 : κ) ≠ 0 := by
    rw [show (6 : κ) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have h_step_34886 : (62 : κ) ≠ 0 := by
    rw [show (62 : κ) = 2 * 31 by norm_num]; exact mul_ne_zero h2 h31
  have h_step_24191 : (25 : κ) ≠ 0 := by
    rw [show (25 : κ) = 5 * 5 by norm_num]; exact mul_ne_zero h5 h5
  have aux_sym_8921 : (aux_sym_3862.map (Int.castRingHom κ)).natDegree = 4 := by
    rw [aux_lem_14325]; compute_degree!
  have hlead : (aux_sym_3862.map (Int.castRingHom κ)).leadingCoeff = 25 := by
    rw [leadingCoeff, aux_sym_8921, aux_lem_14325]
    simp [coeff_X_pow, coeff_X]
  refine ⟨h2, ?_, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := aux_lem_26827 aux_sym_10106
    rw [Separable, derivative_comp, derivative_X_pow]
    refine IsCoprime.mul_right (IsCoprime.mul_right ?_ ?_) ?_
    · exact ⟨0, C (r : κ)⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hr', C_1]⟩
    · refine IsCoprime.pow_right (IsCoprime.symm ?_)
      refine (irreducible_X.coprime_iff_not_dvd).mpr ?_
      rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_comp, eval_pow, eval_X, zero_pow hr.ne',
        aux_lem_14325]
      simpa using h_step_34886
    · exact ⟨a.comp (X ^ r), b.comp (X ^ r), by
        rw [← mul_comp, ← mul_comp, ← add_comp, hab, one_comp]⟩
  · rw [natDegree_comp, aux_sym_8921, natDegree_X_pow]; omega
  · rw [leadingCoeff_comp (by rw [natDegree_X_pow]; omega), hlead, leadingCoeff_X_pow, one_pow,
      mul_one]
    exact ⟨5, by norm_num⟩

end AuxNs2005

theorem AuxNs2005 : AuxNs295 := by
  refine ⟨fun κ _ h => ?_, fun r hr κ _ h => ?_⟩
  · have aux_sym_10106 : (6 : κ) ≠ 0 := by exact_mod_cast h
    have h2 : (2 : κ) ≠ 0 := AuxNs2005.aux_ne_zero_lem_557 (b := 3) aux_sym_10106 (by norm_num)
    have hm : (X ^ 6 - 2 : ℤ[X]).map  (Int.castRingHom κ) = X ^ 6 - C 2 := by
      rw [C_ofNat]; simp
    refine ⟨h2, ?_, ?_, ?_⟩
    · rw [hm]; exact separable_X_pow_sub_C 2 (by exact_mod_cast aux_sym_10106) h2
    · rw [hm]; compute_degree!
    · rw [hm, leadingCoeff_X_pow_sub_C (by norm_num)]; exact ⟨1, by ring⟩
  · rw [Polynomial.map_comp, Polynomial.map_pow, map_X]
    exact AuxNs2005.aux_lem_20108 r hr (by exact_mod_cast h)

end aux_sym_5167.aux_sym_7962.AuxNs1254
