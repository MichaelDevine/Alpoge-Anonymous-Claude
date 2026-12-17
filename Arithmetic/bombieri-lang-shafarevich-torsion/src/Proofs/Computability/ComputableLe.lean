import Proofs.Computability.Computable36
import Proofs.General.AuxLemmas615
import Proofs.MvPolynomial.MvpolyMatrixDetEq
import Proofs.MvPolynomial.MvpolyMatrixComplexEq5

namespace AuxNs4304

open aux_sym_5167.aux_sym_6953.AuxNs6654

theorem computable_le_lem_12 : (mvpolyMatrixComplexDef_53 auxDef_7617 ∧ mvpolyMatrixComplexDef_38 auxDef_2937 ∧
      auxDef_3245 auxDef_7943 auxDef_13800) ∧
    (Computable auxDef_7617 ∧ (Computable fun x : ℕ × ℕ × ℕ => auxDef_2937 x.1 x.2.1 x.2.2) ∧
      Computable auxDef_7943 ∧ Computable₂ auxDef_13800) ∧
    ∀ r, 5 ≤ r → (∀ g, auxDef_7617 g ≤ ack r (g + 5)) ∧ (∀ g N k, auxDef_2937 g N k ≤ ack r (g + N + k + 5)) ∧
      (∀ g, auxDef_7943 g ≤ ack r (g + 5)) ∧ ∀ g M, auxDef_13800 g M ≤ ack r (g + M + 5) :=
  ⟨⟨aux_lem_4493, aux_lem_23948, aux_lem_13147⟩, computable_lem_776,
    fun _ => aux_le_lem_1092⟩

end AuxNs4304
