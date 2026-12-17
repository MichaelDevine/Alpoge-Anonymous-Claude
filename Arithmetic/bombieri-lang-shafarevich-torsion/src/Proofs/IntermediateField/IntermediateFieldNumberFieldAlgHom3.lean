import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly36
import Proofs.NumberField.NumberFieldMvpolyMatrix
set_option autoImplicit false

open Module in
theorem aux_sym_3085.P.aux_lem_311 : aux_sym_3085.auxDef_260 := by
  intro ι F _ _ _ i y
  have := Fintype.ofFinite ι
  have f : FiniteDimensional ℚ i.toRatAlgHom.fieldRange := (AlgHom.equivFieldRange _).toLinearEquiv.finiteDimensional
  have n : NumberField i.toRatAlgHom.fieldRange := { to_finiteDimensional := f }
  unfold aux_sym_3085.ht
  refine IsGreatest.csSup_eq ⟨⟨i.toRatAlgHom.fieldRange, n, i.codRestrict i.toRatAlgHom.fieldRange (fun a => ⟨a, rfl⟩) ∘ y, rfl, (aux_sym_10004.of_ring_hom_lem_126 _ y).symm⟩, ?_⟩
  rintro _ ⟨K, _, z, e, rfl⟩
  refine le_of_eq ?_
  have : FiniteDimensional ℚ K := NumberField.to_finiteDimensional
  have : NumberField (K ⊔ i.toRatAlgHom.fieldRange : aux_sym_3085.aux_sym_789) := { to_finiteDimensional := IntermediateField.finiteDimensional_sup _ _ }
  exact (aux_sym_10004.of_ring_hom_lem_126 (IntermediateField.inclusion (le_sup_left : K ≤ K ⊔ i.toRatAlgHom.fieldRange)).toRingHom z).symm.trans
    ((congrArg aux_sym_10004.aux_sym_2211 (funext fun j => Subtype.ext (congrFun e j).symm)).trans
      (aux_sym_10004.of_ring_hom_lem_126 (i.codRestrict (K ⊔ i.toRatAlgHom.fieldRange : aux_sym_3085.aux_sym_789) fun a => (le_sup_right : i.toRatAlgHom.fieldRange ≤ K ⊔ i.toRatAlgHom.fieldRange) (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩)) y))
