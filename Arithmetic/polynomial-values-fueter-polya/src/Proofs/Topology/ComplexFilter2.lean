module
public import Proofs.Calculus.ComplexDerivTendstoEq2
public import Proofs.Topology.ComplexFilterEq

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem aux_lem_7194 : complexDef_569 := by
  refine ⟨aux_surjective_lem_14, fun τ₁ τ₂ => ⟨aux_eq_lem_16227, ?_⟩⟩
  rintro ⟨g, rfl⟩
  exact (aux_eq_lem_5892 g τ₁).symm

end AuxNs3019
