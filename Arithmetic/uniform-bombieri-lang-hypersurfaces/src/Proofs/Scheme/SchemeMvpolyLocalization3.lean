module
public import Proofs.Scheme.SchemeKaehlerMvpoly

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private instance of_mvpoly_lem_160 (i : Fin 2) :
    Nontrivial (HomogeneousLocalization.Away aux_sym_8591 (X i)) := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have h' := congrArg HomogeneousLocalization.val h
  rw [HomogeneousLocalization.val_zero, HomogeneousLocalization.val_one] at h'
  have hX : (X i : MvPolynomial (Fin 2) ℚ) ≠ 0 := X_ne_zero i
  have hinj := IsLocalization.injective (Localization.Away (X i : MvPolynomial (Fin 2) ℚ))
    (powers_le_nonZeroDivisors_of_noZeroDivisors hX)
  exact zero_ne_one (hinj (by rw [map_zero, map_one]; exact h'))

theorem aux_lem_27615 : auxDef_3032 := by
  intro i
  obtain ⟨p⟩ : Nonempty (Spec (CommRingCat.of (HomogeneousLocalization.Away aux_sym_8591 (X i)))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum _))
  have hp : Proj.awayι aux_sym_8591 (X i) (aux_sym_3373 i) one_pos p ∈
      (Proj.awayι aux_sym_8591 (X i) (aux_sym_3373 i) one_pos).opensRange := ⟨p, rfl⟩
  rw [Proj.opensRange_awayι] at hp
  exact ⟨⟨_, hp⟩⟩

end aux_sym_5167.V.aux_sym_956
