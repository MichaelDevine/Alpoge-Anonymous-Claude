import Proofs.IntermediateField.IntermediateFieldMvpolyPoly5
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleExists
import Proofs.Derivation.DerivationMvpolyMatrixMem5

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace aux_sym_7646.W

theorem AuxNs1750 : AuxStruct3 → aux_sym_4033.aux_sym_7037.computableDef_20 → AuxNs263 → idealDef_31 → AuxNs200 := by
  intro o _ _ ld N n d a b K _ _ O I hO hM _ q G hG hr hz
  have := (AuxNs5389.aux_decl_50 hM).1
  obtain ⟨L, _, ψ, ξ, hξ⟩ := aux_sym_5737.aux_sym_7162 I
  exact AuxNs5389.aux_decl_21 o.sat o.gen o.aux_sym_9916 hM ψ ξ hξ G hG hr hz fun k _ φ ι κ x hx h0 =>
    ld N _ O k φ (G ∘ ι) κ x (fun j => hx.2 _ (Ideal.subset_span ⟨ι j, rfl⟩)) h0

end aux_sym_7646.W
