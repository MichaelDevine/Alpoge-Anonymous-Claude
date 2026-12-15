module
public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesStruct38

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry Topology

private lemma schemes_curves_prop_lem_196 (k : Type) [Field k] (V : SchemesCurvesNs610 k) :
    JacobsonSpace V.X :=
  LocallyOfFiniteType.jacobsonSpace V.toBase

theorem schemes_curves_eq_lem_3082 : ClosedStruct2 := by
  intro k _ V x U hx
  have := schemes_curves_prop_lem_196 k V
  have hlc : IsLocallyClosed (closure ({x} : Set V.X) ∩ (U : Set V.X)) := by
    rw [Set.inter_comm]
    exact ⟨U, closure {x}, U.isOpen, isClosed_closure, rfl⟩
  obtain ⟨x', ⟨polynomial_rings_eq_lem_148, hU⟩, hx'⟩ := nonempty_inter_closedPoints
    (Z := closure ({x} : Set V.X) ∩ (U : Set V.X))
    ⟨x, subset_closure (Set.mem_singleton x), hx⟩ hlc
  exact ⟨x', hU, specializes_iff_mem_closure.mpr polynomial_rings_eq_lem_148, hx'⟩

end Arithmetic2.V.SchemeSetting
