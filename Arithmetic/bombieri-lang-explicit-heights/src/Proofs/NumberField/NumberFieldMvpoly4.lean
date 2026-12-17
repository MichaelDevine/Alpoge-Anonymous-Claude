module
public import Proofs.NumberField.NumberFieldMvpoly2
public import Proofs.MvPolynomial.MvpolyPolyMatrix48
public import Proofs.NumberField.NumberFieldMvpolyMatrix49

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs3439.AuxNs3104
open AuxNs2565 NumberField Height MvPolynomial Module aux_sym_5167.V.AuxNs417 aux_sym_5167.V.aux_sym_7037

def auxDef_4760 : Prop := auxDef_3685 → ∀ (G : ℕ → ℕ) (d : ℕ), aux_sym_8606 G → cardDef_129 G →
  numberFieldMvpolyMatrixDef_39 d (fun n => G (n + d)) (fun n => G (n + d))

end aux_sym_5167.AuxNs105.AuxNs3439.AuxNs3104
