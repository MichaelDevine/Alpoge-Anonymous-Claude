module
public import Proofs.Topology.ComplexFilter2
public import Proofs.Analytic.ComplexAnalyticDeriv7
public import Proofs.Topology.ComplexFilterEq2
public import Proofs.Topology.ComplexFilter
public import Proofs.Topology.ComplexFilter3

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem aux_lem_19774 : complexDef_569 ∧ complexDef_539 ∧ normLogDef_3 ∧ auxDef_3268 :=
  ⟨aux_lem_7194, aux_lem_11461, aux_lem_20320, aux_lem_17339⟩

theorem aux_lem_3644 :
    complexDef_569 ∧ complexDef_539 ∧ normLogDef_3 ∧ auxDef_3268 ∧ complexDef_59 ∧ cardDef_88 :=
  ⟨aux_lem_7194, aux_lem_11461, aux_lem_20320, aux_lem_17339, aux_lem_18593,
    aux_lem_5675⟩

end AuxNs3019
