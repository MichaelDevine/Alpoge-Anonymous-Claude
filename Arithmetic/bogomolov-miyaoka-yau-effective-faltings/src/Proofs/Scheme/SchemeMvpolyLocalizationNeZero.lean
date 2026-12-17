module
public import Proofs.Scheme.SchemeKaehlerMvpoly

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma aux_ne_zero_lem_786 :
    HomogeneousLocalization.Away.mk aux_sym_8591 (aux_sym_3373 0) 1 (X 1)
      (by simpa using aux_sym_3373 1) ≠ 0 := by
  intro h
  have h' := congrArg HomogeneousLocalization.val h
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero,
    Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at h'
  obtain ⟨⟨m, hm⟩, hm0⟩ := h'
  obtain ⟨k, rfl⟩ := hm
  simp only [mul_eq_zero, pow_eq_zero_iff', X_ne_zero, false_and, or_self] at hm0

theorem aux_lem_12798 : auxDef_793 := by
  intro _ _ h
  apply aux_ne_zero_lem_786
  unfold auxDef_1694 at h
  have h1 := ((Scheme.germToFunctionField_injective aux_sym_3157 (auxDef_10157 0)).eq_iff'
    (map_zero _)).mp h
  have h2 := congrArg
    (Proj.basicOpenIsoAway aux_sym_8591 (X 0) (aux_sym_3373 0) one_pos).inv.hom h1
  simpa using h2

end aux_sym_5167.V.aux_sym_956
