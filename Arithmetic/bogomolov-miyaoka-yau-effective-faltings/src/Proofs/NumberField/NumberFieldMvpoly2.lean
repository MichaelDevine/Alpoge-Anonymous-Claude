module
public import Proofs.NumberField.NumberFieldMvpolyFinrank27

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs3439.AuxNs3104
open AuxNs2565 NumberField Height MvPolynomial Module aux_sym_5167.V.AuxNs417

def auxDef_3685 : Prop := ∀ (S : System) (d : ℕ) (ε : ℝ) (e : ℕ) (C : ℝ), 0 < ε → 1 ≤ e → 0 ≤ C →
  (∀ lead, S.auxDef_12805 lead → numberFieldFinrankDef_52 S lead d ε e C) → aux_sym_5167.V.AuxNs3104.AuxNs203 S d ε e C

end aux_sym_5167.AuxNs105.AuxNs3439.AuxNs3104
