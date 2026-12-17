module
public import Proofs.MvPolynomial.MvpolyLinearMapIdeal

public section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem of_mvpoly_ideal_lem_30 {ι R : Type} [CommRing R]
    {I : Ideal (MvPolynomial ι R)} (h : ∀ H ∈ I, ∀ m, homogeneousComponent m H ∈ I) :
    I.IsHomogeneous (homogeneousSubmodule ι R) := fun i r hr => by
  convert h r hr i using 1
  exact decomposition.decompose'_apply r i

theorem aux_lem_20780 : mvpolyIdealRingHomDef_33 := by
  intro B T ι _ _ φ 𝔞 aux_sym_2510
  have hI := (of_mvpoly_ideal_lem_30 aux_sym_2510).toIdeal_homogeneousCore_eq_self
  have aux_sym_5952 : (𝔞.map (MvPolynomial.map φ)).IsHomogeneous (homogeneousSubmodule ι T) := by
    rw [← hI]
    change (Ideal.span _).map _ |>.IsHomogeneous _
    rw [Ideal.map_span]
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨_, ⟨⟨a, d, hd⟩, -, rfl⟩, rfl⟩
    exact ⟨d, (mem_homogeneousSubmodule d _).2 (((mem_homogeneousSubmodule d a).1 hd).map φ)⟩
  exact fun H hH m => homogeneousComponent_mem_of_mem aux_sym_5952 hH m

end aux_sym_5167.aux_sym_6953.AuxNs1443
