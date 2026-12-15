module
public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues
open Polynomial

namespace ConvexMeasureNs18

theorem poly_deriv_supp_eq_lem_6 (G : BinaryPolynomial) (n : ℕ) : (mvpoly_poly_tot_deg_le_lem G).coeff n = derivative (G.coeff n) := by
  unfold mvpoly_poly_tot_deg_le_lem
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, derivative_zero]

theorem deriv_coeff_eq_lem_68 (a b : BinaryPolynomial) : mvpoly_poly_tot_deg_le_lem (a * b) = mvpoly_poly_tot_deg_le_lem a * b + a * mvpoly_poly_tot_deg_le_lem b := by
  ext1 n
  simp only [poly_deriv_supp_eq_lem_6, coeff_add, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

theorem core_arithmetic_eq_lem_13820 {G H : BinaryPolynomial} (hG : Smooth2 G) (hH : H * H ∣ G) : IsUnit H := by
  obtain ⟨p, q, r, h⟩ := hG
  obtain ⟨M, rfl⟩ := hH
  refine isUnit_of_dvd_one ?_
  rw [← h, deriv_coeff_eq_lem_68, deriv_coeff_eq_lem_68, derivative_mul, derivative_mul]
  exact ⟨p * (mvpoly_poly_tot_deg_le_lem H * M + mvpoly_poly_tot_deg_le_lem H * M + H * mvpoly_poly_tot_deg_le_lem M) + q * (derivative H * M + derivative H * M +
    H * derivative M) + r * H * M, by ring⟩

theorem mvpoly_poly_prop_lem_236 {G : BinaryPolynomial} (hm : G.Monic) (hG : Smooth2 G) :
    Squarefree (G.map (algebraMap ℚ[X] (FractionRing ℚ[X]))) := by
  intro h hh
  have h0 : h ≠ 0 := by
    rintro rfl
    exact (hm.map _).ne_zero (zero_dvd_iff.1 (by simpa using hh))
  apply isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R := ℚ[X]) h0
  set H := (IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) h).primPart
  have h_log_height_le_hyp_16 : H.map (algebraMap ℚ[X] (FractionRing ℚ[X])) ∣ h := by
    obtain ⟨b, hb, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) h
    have hu : IsUnit (C (algebraMap ℚ[X] (FractionRing ℚ[X]) b)) :=
      isUnit_C.2 (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] _)).2
        (nonZeroDivisors.ne_zero hb)))
    rw [← hu.dvd_mul_left, ← smul_eq_C_mul, algebraMap_smul, ← e,
      (IsLocalization.integerNormalization _ h).eq_C_content_mul_primPart, Polynomial.map_mul]
    exact dvd_mul_left _ _
  apply core_arithmetic_eq_lem_13820 hG
  refine ((isPrimitive_primPart _).mul
    (isPrimitive_primPart _)).dvd_of_fraction_map_dvd_fraction_map (K := FractionRing ℚ[X]) ?_
  rw [Polynomial.map_mul]
  exact (mul_dvd_mul h_log_height_le_hyp_16 h_log_height_le_hyp_16).trans hh

end ConvexMeasureNs18

theorem poly_deriv_ne_zero_lem : ConvexMeasureNs18 := by
  intro G hm hG
  have : CharZero (FractionRing ℚ[X]) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))
  obtain ⟨a, b, e⟩ := PerfectField.separable_iff_squarefree.2 (ConvexMeasureNs18.mvpoly_poly_prop_lem_236 hm hG)
  obtain ⟨s, hs, matrix_linear_eq_lem_13958⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) a
  obtain ⟨t, ht, artin_galois_le_lem_2990⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) b
  refine ⟨s * t, C t * IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) a,
    C s * IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) b,
    mul_ne_zero (nonZeroDivisors.ne_zero hs) (nonZeroDivisors.ne_zero ht), ?_⟩
  apply map_injective _ (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))
  rw [derivative_map] at e
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, map_mul]
  rw [← algebraMap_smul (FractionRing ℚ[X]) s a, ← algebraMap_smul (FractionRing ℚ[X]) t b,
    smul_eq_C_mul, smul_eq_C_mul]
  linear_combination (C (algebraMap ℚ[X] (FractionRing ℚ[X]) s) *
    C (algebraMap ℚ[X] (FractionRing ℚ[X]) t)) * e

end Arithmetic2.Deduction.RationalValues
