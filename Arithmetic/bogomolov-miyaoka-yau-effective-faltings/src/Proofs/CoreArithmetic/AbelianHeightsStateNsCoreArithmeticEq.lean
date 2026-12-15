import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



theorem core_arithmetic_eq_lem_10222 : IsCoreArithmeticEqPred1090 := by
  intro _ _ hV X _ n n' c s r k _ hP E _ p a b m ha hb
  obtain ⟨φ, hφ, h_ne_zero_hyp_34⟩ := (hV X E p).1
  obtain ⟨u0, ⟨hs0, i0, matrix_linear_eq_zero_lem_1390⟩, ⟨hr0, ideal_zmod_eventually_lem, hj0⟩⟩ := hP (sum_eq_lem_44 p)
  obtain ⟨ha0, u, hu⟩ := ha
  obtain ⟨polynomial_rings_eq_lem_496, v, core_arithmetic_eq_lem_15176⟩ := hb
  obtain ⟨core_arithmetic_le_lem_4728, hi1⟩ : ∃ i, a i ≠ 0 := by
    by_contra h; exact ha0 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  obtain ⟨mvpolyPolyDef_950, hj1⟩ : ∃ j, b j ≠ 0 := by
    by_contra h; exact polynomial_rings_eq_lem_496 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  have witt_subspace_eq_lem_1808 : ∀ f z, Value2 p f z → z ≠ 0 → IsUnitAt (sum_eq_lem_44 p) f := by
    intro f z hf hz
    obtain ⟨h, rfl⟩ := (hφ f z).1 hf
    exact (h_ne_zero_hyp_34 ⟨f, h⟩).1 hz
  have h_mem_hyp_3598 : ∀ f z, Value2 p f z → f ∈ localRing (sum_eq_lem_44 p) := fun f z hf => ((hφ f z).1 hf).1
  have PolynomialRingsNs994 := witt_subspace_eq_lem_1808 _ _ (hu core_arithmetic_le_lem_4728) hi1
  have PolynomialRingsNs1990 := witt_subspace_eq_lem_1808 _ _ (core_arithmetic_eq_lem_15176 mvpolyPolyDef_950) hj1
  have hu0 : u0 ≠ 0 := left_ne_zero_of_mul matrix_linear_eq_zero_lem_1390.1
  have h_ne_zero_hyp_1942 : s i0 ≠ 0 := right_ne_zero_of_mul matrix_linear_eq_zero_lem_1390.1
  have h_eq_hyp_9468 : c (sum_eq_lem_44 p) ^ k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hj0.1)
  have h_ne_zero_hyp_1304 : r ideal_zmod_eventually_lem ≠ 0 := right_ne_zero_of_mul hj0.1
  have h_nat_deg_hyp_74 : u ≠ 0 := left_ne_zero_of_mul PolynomialRingsNs994.1
  have h_ne_zero_hyp_2040 : s core_arithmetic_le_lem_4728 ≠ 0 := right_ne_zero_of_mul PolynomialRingsNs994.1
  have h_eq_hyp_8526 : v ≠ 0 := left_ne_zero_of_mul PolynomialRingsNs1990.1
  have h_ne_zero_hyp_1274 : r mvpolyPolyDef_950 ≠ 0 := right_ne_zero_of_mul PolynomialRingsNs1990.1
  set w := u * c (sum_eq_lem_44 p) ^ k / v with hw
  have hw1 : w = (u * s i0) * (u0 * s i0)⁻¹ * (u0 * c (sum_eq_lem_44 p) ^ k * r mvpolyPolyDef_950) * (v * r mvpolyPolyDef_950)⁻¹ := by
    rw [hw]; field_simp
  have core_arithmetic_exists_lem_718 : w⁻¹ = (v * r ideal_zmod_eventually_lem) * (u0 * c (sum_eq_lem_44 p) ^ k * r ideal_zmod_eventually_lem)⁻¹ * (u0 * s core_arithmetic_le_lem_4728) * (u * s core_arithmetic_le_lem_4728)⁻¹ := by
    rw [hw]; field_simp
  have h_step_hyp_28538 : w ∈ localRing (sum_eq_lem_44 p) := by
    rw [hw1]
    exact mul_mem (mul_mem (mul_mem (h_mem_hyp_3598 _ _ (hu i0)) matrix_linear_eq_zero_lem_1390.2.2) (hr0 mvpolyPolyDef_950)) PolynomialRingsNs1990.2.2
  have hwI : w⁻¹ ∈ localRing (sum_eq_lem_44 p) := by
    rw [core_arithmetic_exists_lem_718]
    exact mul_mem (mul_mem (mul_mem (h_mem_hyp_3598 _ _ (core_arithmetic_eq_lem_15176 ideal_zmod_eventually_lem)) hj0.2.2) (hs0 core_arithmetic_le_lem_4728)) PolynomialRingsNs994.2.2
  have h_mem_hyp_2694 : IsUnitAt (sum_eq_lem_44 p) w := ⟨div_ne_zero (mul_ne_zero h_nat_deg_hyp_74 h_eq_hyp_9468) h_eq_hyp_8526, h_step_hyp_28538, hwI⟩
  have hω : φ ⟨w, h_step_hyp_28538⟩ ≠ 0 := (h_ne_zero_hyp_34 ⟨w, h_step_hyp_28538⟩).2 h_mem_hyp_2694
  refine ⟨(φ ⟨w, h_step_hyp_28538⟩ ^ m)⁻¹, inv_ne_zero (pow_ne_zero _ hω), ?_⟩
  intro η G α G' i j hrel hG hα
  obtain ⟨h_step_hyp_61504, rfl⟩ := (hφ _ _).1 hG
  obtain ⟨h_step_hyp_13466, rfl⟩ := (hφ _ _).1 hα
  obtain ⟨h_mem_hyp_1580, hae⟩ := (hφ _ _).1 (hu i)
  obtain ⟨h_step_hyp_29220, hbe⟩ := (hφ _ _).1 (core_arithmetic_eq_lem_15176 j)
  rw [← hae, ← hbe]
  have deriv_coeff_nat_deg_le_lem_6 : (c (sum_eq_lem_44 p) ^ k) ^ m * (η / c (sum_eq_lem_44 p) ^ m) ^ k = η ^ k := by
    rcases eq_or_ne (c (sum_eq_lem_44 p)) 0 with h0 | h0
    · have hk : k = 0 := by
        by_contra hk; exact h_eq_hyp_9468 (by simp [h0, hk])
      subst hk; simp
    · rw [div_pow, ← pow_mul, ← pow_mul, mul_comm m k]
      field_simp
  have coreArithmeticDef_2274 : (u * s i) ^ m = w ^ m * ((v * r j) ^ m * (η / c (sum_eq_lem_44 p) ^ m) ^ k * G) := by
    have hwv : w * v = u * c (sum_eq_lem_44 p) ^ k := by rw [hw]; field_simp
    calc (u * s i) ^ m = u ^ m * (G * r j ^ m * η ^ k) := by rw [mul_pow, hrel]
      _ = u ^ m * r j ^ m * ((c (sum_eq_lem_44 p) ^ k) ^ m * (η / c (sum_eq_lem_44 p) ^ m) ^ k) * G := by
          rw [deriv_coeff_nat_deg_le_lem_6]; ring
      _ = (w * v) ^ m * r j ^ m * (η / c (sum_eq_lem_44 p) ^ m) ^ k * G := by
          rw [hwv]; ring
      _ = _ := by ring
  have hsub : (⟨(u * s i) ^ m, pow_mem h_mem_hyp_1580 m⟩ : localRing (sum_eq_lem_44 p)) =
      ⟨w, h_step_hyp_28538⟩ ^ m * (⟨v * r j, h_step_hyp_29220⟩ ^ m * ⟨η / c (sum_eq_lem_44 p) ^ m, h_step_hyp_13466⟩ ^ k * ⟨G, h_step_hyp_61504⟩) :=
    Subtype.ext (by simpa using coreArithmeticDef_2274)
  have mvpoly_poly_coeff_eq_lem_106 := congrArg φ hsub
  simp only [map_mul, map_pow] at mvpoly_poly_coeff_eq_lem_106
  have h_step_hyp_11792 : φ ⟨(u * s i) ^ m, pow_mem h_mem_hyp_1580 m⟩ = φ ⟨u * s i, h_mem_hyp_1580⟩ ^ m := by
    rw [← map_pow]; rfl
  rw [h_step_hyp_11792] at mvpoly_poly_coeff_eq_lem_106
  rw [mvpoly_poly_coeff_eq_lem_106]
  field_simp

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
