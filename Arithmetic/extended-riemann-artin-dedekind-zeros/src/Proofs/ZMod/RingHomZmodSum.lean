module
public import Proofs.ZMod.ZmodFinset3

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : Type} [Fintype T] {m : ℕ}

def sumDef_37 (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m) (x : D → ZMod m) : T → ZMod m :=
  fun τ => ∑ j, x j * ρ τ (b j)

end aux_sym_9833.Field
