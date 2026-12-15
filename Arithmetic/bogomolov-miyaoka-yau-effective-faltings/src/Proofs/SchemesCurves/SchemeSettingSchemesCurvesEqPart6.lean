module
public import Proofs.SchemesCurves.SchemeSettingMvpolyPolySubmodule

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private instance schemes_curves_prop_of_mvpoly_poly_lem_38 (i : Fin 2) :
    Nontrivial (HomogeneousLocalization.Away mvpolyPolySubmoduleDef_20 (X i)) := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have h' := congrArg HomogeneousLocalization.val h
  rw [HomogeneousLocalization.val_zero, HomogeneousLocalization.val_one] at h'
  have hX : (X i : MvPolynomial (Fin 2) ℚ) ≠ 0 := X_ne_zero i
  have hinj := IsLocalization.injective (Localization.Away (X i : MvPolynomial (Fin 2) ℚ))
    (powers_le_nonZeroDivisors_of_noZeroDivisors hX)
  exact zero_ne_one (hinj (by rw [map_zero, map_one]; exact h'))

theorem schemes_curves_eq_lem_3334 : IsSchemesCurvesEqPred82 := by
  intro i
  obtain ⟨p⟩ : Nonempty (Spec (CommRingCat.of (HomogeneousLocalization.Away mvpolyPolySubmoduleDef_20 (X i)))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum _))
  have hp : Proj.awayι mvpolyPolySubmoduleDef_20 (X i) (mvpoly_poly_mem_lem_104 i) one_pos p ∈
      (Proj.awayι mvpolyPolySubmoduleDef_20 (X i) (mvpoly_poly_mem_lem_104 i) one_pos).opensRange := ⟨p, rfl⟩
  rw [Proj.opensRange_awayι] at hp
  exact ⟨⟨_, hp⟩⟩

end Arithmetic2.V.SchemeSetting
