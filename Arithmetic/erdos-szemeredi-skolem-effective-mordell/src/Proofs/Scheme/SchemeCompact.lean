module
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Topology.KrullDimension
public import Mathlib.RingTheory.DedekindDomain.Basic

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs5202
open AlgebraicGeometry

def schemeCompactDef_2 : Prop := ∀ (X : Scheme.{0}) (R : Type) [CommRing R] [IsNoetherianRing R] [Ring.DimensionLEOne R]
  (h : X ⟶ Spec (.of R)), LocallyOfFiniteType h → CompactSpace X → topologicalKrullDim X < ⊤

end aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs5202
