module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry Topology

private lemma aux_lem_4048 (k : Type) [Field k] (V : AuxNs4306 k) :
    JacobsonSpace V.X :=
  LocallyOfFiniteType.jacobsonSpace V.toBase

theorem aux_lem_25244 : auxDef_5427 := by
  intro k _ V x U hx
  have := aux_lem_4048 k V
  have hlc : IsLocallyClosed (closure ({x} : Set V.X) ∩ (U : Set V.X)) := by
    rw [Set.inter_comm]
    exact ⟨U, closure {x}, U.isOpen, isClosed_closure, rfl⟩
  obtain ⟨x', ⟨aux_sym_446, hU⟩, hx'⟩ := nonempty_inter_closedPoints
    (Z := closure ({x} : Set V.X) ∩ (U : Set V.X))
    ⟨x, subset_closure (Set.mem_singleton x), hx⟩ hlc
  exact ⟨x', hU, specializes_iff_mem_closure.mpr aux_sym_446, hx'⟩

end aux_sym_5167.V.aux_sym_956
