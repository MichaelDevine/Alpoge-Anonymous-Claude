module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly25
public import Proofs.MvPolynomial.MvpolyIdealFinsupp

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry

section

attribute [-instance] AuxNs4306.witt_lem_2

private theorem of_poly_ring_hom_lem_39 (b : Fin 2)
    (e : Γ(aux_sym_3157, auxDef_10157 b) ≃+* Polynomial ℚ) :
    IsRegularRing Γ(aux_sym_3157, (auxDef_5081 b).1) :=
  IsRegularRing.of_ringEquiv e.symm

private theorem aux_lem_28108 (U : aux_sym_3157.affineOpens)
    [IsRegularRing Γ(aux_sym_3157, U.1)] (y : aux_sym_3157) (hy : y ∈ U.1) :
    IsRegularLocalRing (aux_sym_3157.presheaf.stalk y) := by
  let p := (U.2.primeIdealOf ⟨y, hy⟩).asIdeal
  let := aux_sym_3157.presheaf.algebra_section_stalk (⟨y, hy⟩ : U.1)
  have := U.2.isLocalization_stalk ⟨y, hy⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
      (aux_sym_3157.presheaf.stalk (⟨y, hy⟩ : U.1))).toRingEquiv

theorem aux_lem_33382 : auxDef_1258 := by
  intro h y
  obtain hy | hy := aux_sym_5552 y
  · obtain ⟨e, -⟩ := h 0
    have := of_poly_ring_hom_lem_39 0 e
    exact aux_lem_28108 (auxDef_5081 0) y hy
  · obtain ⟨e, -⟩ := h 1
    have := of_poly_ring_hom_lem_39 1 e
    exact aux_lem_28108 (auxDef_5081 1) y hy

end

end aux_sym_5167.V.aux_sym_956
