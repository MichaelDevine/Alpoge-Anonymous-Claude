import Proofs.MatrixLinear.CanonicalHeightsArtinGaloisNs220
import Proofs.AbelianHeights.ArtinGaloisNs2890LogHeightFinrank
set_option autoImplicit false

open Module in
theorem CanonicalHeights.P.matrix_linear_mem_lem_16 : CanonicalHeights.wittDef := by
  intro ι F _ _ _ i y
  have := Fintype.ofFinite ι
  have f : FiniteDimensional ℚ i.toRatAlgHom.fieldRange := (AlgHom.equivFieldRange _).toLinearEquiv.finiteDimensional
  have n : NumberField i.toRatAlgHom.fieldRange := { to_finiteDimensional := f }
  unfold CanonicalHeights.ht
  refine IsGreatest.csSup_eq ⟨⟨i.toRatAlgHom.fieldRange, n, i.codRestrict i.toRatAlgHom.fieldRange (fun a => ⟨a, rfl⟩) ∘ y, rfl, (ArtinGaloisNs2890.log_height_eq_zero_lem_26 _ y).symm⟩, ?_⟩
  rintro _ ⟨K, _, z, e, rfl⟩
  refine le_of_eq ?_
  have : FiniteDimensional ℚ K := NumberField.to_finiteDimensional
  have : NumberField (K ⊔ i.toRatAlgHom.fieldRange : CanonicalHeights.ArtinGaloisNs220) := { to_finiteDimensional := IntermediateField.finiteDimensional_sup _ _ }
  exact (ArtinGaloisNs2890.log_height_eq_zero_lem_26 (IntermediateField.inclusion (le_sup_left : K ≤ K ⊔ i.toRatAlgHom.fieldRange)).toRingHom z).symm.trans
    ((congrArg ArtinGaloisNs2890.logHeightFinrankDef_2 (funext fun j => Subtype.ext (congrFun e j).symm)).trans
      (ArtinGaloisNs2890.log_height_eq_zero_lem_26 (i.codRestrict (K ⊔ i.toRatAlgHom.fieldRange : CanonicalHeights.ArtinGaloisNs220) fun a => (le_sup_right : i.toRatAlgHom.fieldRange ≤ K ⊔ i.toRatAlgHom.fieldRange) (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩)) y))
