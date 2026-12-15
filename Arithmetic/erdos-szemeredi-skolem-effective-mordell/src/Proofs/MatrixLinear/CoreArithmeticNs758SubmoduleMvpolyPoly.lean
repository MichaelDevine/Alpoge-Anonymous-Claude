module
public import Proofs.PolynomialRings.CoreArithmeticNs758MvpolyPolyIdeal

public section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem submodule_prop_of_mvpoly_poly_lem_4 {ι R : Type} [CommRing R]
    {I : Ideal (MvPolynomial ι R)} (h : ∀ H ∈ I, ∀ m, homogeneousComponent m H ∈ I) :
    I.IsHomogeneous (homogeneousSubmodule ι R) := fun i r hr => by
  convert h r hr i using 1
  exact decomposition.decompose'_apply r i

theorem matrix_linear_eq_lem_8854 : IsMvpolyPolyIdealMemPred4 := by
  intro B T ι _ _ φ 𝔞 prop_fld_466
  have hI := (submodule_prop_of_mvpoly_poly_lem_4 prop_fld_466).toIdeal_homogeneousCore_eq_self
  have matrix_eq_zero_lem_168 : (𝔞.map (MvPolynomial.map φ)).IsHomogeneous (homogeneousSubmodule ι T) := by
    rw [← hI]
    change (Ideal.span _).map _ |>.IsHomogeneous _
    rw [Ideal.map_span]
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨_, ⟨⟨a, d, hd⟩, -, rfl⟩, rfl⟩
    exact ⟨d, (mem_homogeneousSubmodule d _).2 (((mem_homogeneousSubmodule d a).1 hd).map φ)⟩
  exact fun H hH m => homogeneousComponent_mem_of_mem matrix_eq_zero_lem_168 hH m

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
