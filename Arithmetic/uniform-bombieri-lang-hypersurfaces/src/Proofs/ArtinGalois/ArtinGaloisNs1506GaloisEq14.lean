module
public import Proofs.ArtinGalois.ArtinGaloisNs1506MvpolyPoly500
public import Mathlib.FieldTheory.Galois.Infinite

public section

namespace Corollaries.CoreArithmeticNs3564.ArtinGaloisNs1506

private theorem galois_eq_lem_14 : IsGalois ℚ Algebraic2 :=
  isGalois_iff.mpr ⟨IsAlgClosure.separable ℚ Algebraic2, IsAlgClosure.normal ℚ Algebraic2⟩

theorem artin_galois_eq_lem_4786 : IsArtinGaloisMemPred64 := by
  intro L x hx
  have := galois_eq_lem_14
  rw [← InfiniteGalois.fixedField_fixingSubgroup L]
  exact (IntermediateField.mem_fixedField_iff _ _).mpr hx

end Corollaries.CoreArithmeticNs3564.ArtinGaloisNs1506
