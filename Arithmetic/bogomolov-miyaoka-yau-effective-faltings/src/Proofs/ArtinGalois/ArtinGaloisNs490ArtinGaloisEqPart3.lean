import Proofs.WittSubspace.ArtinGaloisNs490ArtinGaloisNs20

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

namespace ArtinGaloisNs838

variable {κ : Type} [Field κ]

lemma artin_galois_eq_lem_4414 : sum_eq_lem_856.map (Int.castRingHom κ) =
    25 * X ^ 4 + 127 * X ^ 3 + 240 * X ^ 2 + 200 * X + 62 := by
  simp [sum_eq_lem_856]

lemma deriv_eq_lem_404 : derivative (sum_eq_lem_856.map (Int.castRingHom κ)) =
    100 * X ^ 3 + 381 * X ^ 2 + 480 * X + 200 := by
  rw [artin_galois_eq_lem_4414]
  simp only [derivative_add, derivative_mul, derivative_X_pow, derivative_ofNat, derivative_X,
    Nat.cast_ofNat, C_ofNat]
  ring

lemma deriv_coprime_prop_lem (core_arithmetic_eq_lem_23628 : (6 : κ) ≠ 0) : IsCoprime (sum_eq_lem_856.map (Int.castRingHom κ))
    (derivative (sum_eq_lem_856.map (Int.castRingHom κ))) := by
  have h : C (6 : κ)⁻¹ * (6 : κ[X]) = 1 := by
    rw [← C_ofNat, ← C_mul, inv_mul_cancel₀ core_arithmetic_eq_lem_23628, C_1]
  refine ⟨C (6 : κ)⁻¹ * (10000 * X ^ 2 + 25400 * X + 15613),
    C (6 : κ)⁻¹ * (-2500 * X ^ 3 - 9525 * X ^ 2 - 11871 * X - 4840), ?_⟩
  rw [deriv_eq_lem_404, artin_galois_eq_lem_4414]
  linear_combination h

lemma artin_galois_ne_zero_lem_412 {a b c : κ} (h : c ≠ 0) (e : c = a * b) : a ≠ 0 := by
  rintro rfl
  exact h (by rw [e, zero_mul])

lemma witt_subspace_prop_of_fin_place_lem_16 (r : ℕ) (hr : 0 < r) (h : (930 : κ) * r ≠ 0) :
    ArtinGaloisNs20 (2 * r - 1) ((sum_eq_lem_856.map (Int.castRingHom κ)).comp (X ^ r)) := by
  have h_ne_zero_hyp_542 : (930 : κ) ≠ 0 := left_ne_zero_of_mul h
  have hr' : (r : κ) ≠ 0 := right_ne_zero_of_mul h
  have h2 : (2 : κ) ≠ 0 := artin_galois_ne_zero_lem_412 (b := 465) h_ne_zero_hyp_542 (by norm_num)
  have h3 : (3 : κ) ≠ 0 := artin_galois_ne_zero_lem_412 (b := 310) h_ne_zero_hyp_542 (by norm_num)
  have h5 : (5 : κ) ≠ 0 := artin_galois_ne_zero_lem_412 (b := 186) h_ne_zero_hyp_542 (by norm_num)
  have h31 : (31 : κ) ≠ 0 := artin_galois_ne_zero_lem_412 (b := 30) h_ne_zero_hyp_542 (by norm_num)
  have core_arithmetic_eq_lem_23628 : (6 : κ) ≠ 0 := by
    rw [show (6 : κ) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have h_le_hyp_9790 : (62 : κ) ≠ 0 := by
    rw [show (62 : κ) = 2 * 31 by norm_num]; exact mul_ne_zero h2 h31
  have h_le_hyp_6742 : (25 : κ) ≠ 0 := by
    rw [show (25 : κ) = 5 * 5 by norm_num]; exact mul_ne_zero h5 h5
  have IsPolyCoeffNatDegLePred6 : (sum_eq_lem_856.map (Int.castRingHom κ)).natDegree = 4 := by
    rw [artin_galois_eq_lem_4414]; compute_degree!
  have hlead : (sum_eq_lem_856.map (Int.castRingHom κ)).leadingCoeff = 25 := by
    rw [leadingCoeff, IsPolyCoeffNatDegLePred6, artin_galois_eq_lem_4414]
    simp [coeff_X_pow, coeff_X]
  refine ⟨h2, ?_, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := deriv_coprime_prop_lem core_arithmetic_eq_lem_23628
    rw [Separable, derivative_comp, derivative_X_pow]
    refine IsCoprime.mul_right (IsCoprime.mul_right ?_ ?_) ?_
    · exact ⟨0, C (r : κ)⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hr', C_1]⟩
    · refine IsCoprime.pow_right (IsCoprime.symm ?_)
      refine (irreducible_X.coprime_iff_not_dvd).mpr ?_
      rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_comp, eval_pow, eval_X, zero_pow hr.ne',
        artin_galois_eq_lem_4414]
      simpa using h_le_hyp_9790
    · exact ⟨a.comp (X ^ r), b.comp (X ^ r), by
        rw [← mul_comp, ← mul_comp, ← add_comp, hab, one_comp]⟩
  · rw [natDegree_comp, IsPolyCoeffNatDegLePred6, natDegree_X_pow]; omega
  · rw [leadingCoeff_comp (by rw [natDegree_X_pow]; omega), hlead, leadingCoeff_X_pow, one_pow,
      mul_one]
    exact ⟨5, by norm_num⟩

end ArtinGaloisNs838

theorem ArtinGaloisNs838 : CoreArithmeticNs150 := by
  refine ⟨fun κ _ h => ?_, fun r hr κ _ h => ?_⟩
  · have core_arithmetic_eq_lem_23628 : (6 : κ) ≠ 0 := by exact_mod_cast h
    have h2 : (2 : κ) ≠ 0 := ArtinGaloisNs838.artin_galois_ne_zero_lem_412 (b := 3) core_arithmetic_eq_lem_23628 (by norm_num)
    have hm : (X ^ 6 - 2 : ℤ[X]).map  (Int.castRingHom κ) = X ^ 6 - C 2 := by
      rw [C_ofNat]; simp
    refine ⟨h2, ?_, ?_, ?_⟩
    · rw [hm]; exact separable_X_pow_sub_C 2 (by exact_mod_cast core_arithmetic_eq_lem_23628) h2
    · rw [hm]; compute_degree!
    · rw [hm, leadingCoeff_X_pow_sub_C (by norm_num)]; exact ⟨1, by ring⟩
  · rw [Polynomial.map_comp, Polynomial.map_pow, map_X]
    exact ArtinGaloisNs838.witt_subspace_prop_of_fin_place_lem_16 r hr (by exact_mod_cast h)

end Arithmetic2.MilnorWood.ArtinGaloisNs490
