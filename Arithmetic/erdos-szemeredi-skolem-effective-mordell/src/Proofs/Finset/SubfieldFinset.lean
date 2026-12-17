module
public import Proofs.General.AuxDefs20

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs4311
open Dual

def subfieldFinsetDef : Prop := ∀ (s : aux_sym_3292) (L : Subfield aux_sym_7787) (π : aux_sym_7787) (C : Finset aux_sym_7787), AuxNs2493 s s.v L π →
  ∃ (L' : Subfield aux_sym_7787) (π' : aux_sym_7787), L ≤ L' ∧ (C : Set aux_sym_7787) ⊆ L' ∧ AuxNs2493 s s.v L' π'

def subfieldDef_15 : Prop := AuxNs1400 → AuxNs2730 → ∀ (F : Type) [Field F] [Algebra aux_sym_7787 F] (K : Subfield F) (g : ℕ)
  (φ : F) (x f : Fin g → F), φ ∈ K → (∀ i, x i ∈ K) → (∀ i, f i ∈ K) → AuxNs146 aux_sym_7787 f →
    ∃ ψ ∈ K, aux_sym_198 aux_sym_7787 φ x = aux_sym_198 aux_sym_7787 ψ f

end aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs4311
