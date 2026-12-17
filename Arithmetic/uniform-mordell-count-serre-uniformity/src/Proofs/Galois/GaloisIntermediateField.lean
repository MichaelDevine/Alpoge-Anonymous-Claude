module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField4
public import Mathlib.FieldTheory.Galois.Infinite

public section

namespace AuxNs3019.AuxNs6114.AuxNs3397

private theorem galois_lem_5 : IsGalois ℚ aux_sym_335 :=
  isGalois_iff.mpr ⟨IsAlgClosure.separable ℚ aux_sym_335, IsAlgClosure.normal ℚ aux_sym_335⟩

theorem aux_lem_15543 : galoisIntermediateFieldDef_2 := by
  intro L x hx
  have := galois_lem_5
  rw [← InfiniteGalois.fixedField_fixingSubgroup L]
  exact (IntermediateField.mem_fixedField_iff _ _).mpr hx

end AuxNs3019.AuxNs6114.AuxNs3397
