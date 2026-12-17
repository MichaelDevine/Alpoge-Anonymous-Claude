module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs8

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389.AuxNs5524
open MvPolynomial

def mvpolyMatrixDetDef_38 {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ} {h_step_17734 : Type}
    {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs2798 ρ) (z : Fin (r + 1) → F)
    (o : Fin (r + 1)) {ι : Type} {T : Finset ι} (v : T → ι → F) (aux_sym_10735 : Fin (r + 1) → ι) {n : ℕ}
    (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) : F :=
  (Matrix.of fun i s => ∑ l, aeval z (ω.c (I i) o l) * v (ν s) (aux_sym_10735 l)).det

end AuxNs3019.AuxNs4389.AuxNs5524
