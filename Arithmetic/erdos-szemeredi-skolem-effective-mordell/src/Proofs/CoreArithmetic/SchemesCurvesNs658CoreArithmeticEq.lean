module
public import Proofs.SchemesCurves.SchemesCurvesNs658PrimeSpectrumStruct18

noncomputable section

namespace Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs658

open IsLocalRing

public theorem core_arithmetic_eq_lem_4868 : PolyIdealDerivStruct := by
  intro V O _ _ _ _ _ _ h
  refine ⟨fun y => ?_⟩
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨q, polynomial_rings_eq_lem_1442, polynomial_rings_eq_lem_774⟩ := h x
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ p : Polynomial V, Polynomial.aeval (residue O x) (p.map (algebraMap V (ResidueField V))) =
      residue O (Polynomial.aeval x p) := fun p => by
    rw [Polynomial.aeval_map_algebraMap]
    exact Polynomial.aeval_algebraMap_apply (B := ResidueField O) x p
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : Polynomial.aeval (residue O x) (q.map (algebraMap V (ResidueField V))) = 0 := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, IsLocalRing.residue_eq_zero_iff]; exact polynomial_rings_eq_lem_1442
  have diff_deriv_eq_lem_12 : Polynomial.aeval (residue O x)
      (Polynomial.derivative (q.map (algebraMap V (ResidueField V)))) ≠ 0 := by
    rw [Polynomial.derivative_map, matrix_linear_eq_of_mvpoly_poly_lem_12, IsLocalRing.residue_ne_zero_iff_isUnit]; exact polynomial_rings_eq_lem_774
  have coeff_ne_zero_of_val_lem : q.map (algebraMap V (ResidueField V)) ≠ 0 := by
    intro h0; rw [h0, Polynomial.derivative_zero, map_zero] at diff_deriv_eq_lem_12; exact diff_deriv_eq_lem_12 rfl
  have hint : IsIntegral (ResidueField V) (residue O x) :=
    IsAlgebraic.isIntegral (⟨_, coeff_ne_zero_of_val_lem, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ : IsAlgebraic (ResidueField V) (residue O x))
  obtain ⟨r, hr⟩ := minpoly.dvd (ResidueField V) (residue O x) witt_subspace_prop_of_mvpoly_poly_lem_138
  refine (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 fun h0 => diff_deriv_eq_lem_12 ?_
  rw [hr, Polynomial.derivative_mul, h0, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]

end Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs658
