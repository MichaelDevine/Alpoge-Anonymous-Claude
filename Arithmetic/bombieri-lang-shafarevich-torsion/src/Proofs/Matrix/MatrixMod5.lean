import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly59
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq23

set_option autoImplicit false
namespace AuxNs2186.AuxNs2720
theorem aux_sym_3988 (aux_sym_7649 : aux_sym_9017.auxDef_12162) : AuxNs2186.mvpolyEvalDef_33 := by
  intro k _ _ _ N σ δ F h3 hσ l h s
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h3
  obtain ⟨L, _, _, ξ, e, g, ind⟩ := gen (by omega) h s
  obtain ⟨a, a1, a2, a3⟩ := aux_sym_6499 (k := k) hσ ξ
  obtain ⟨q, u, D, f, aux_sym_4243, aux_sym_1305, r⟩ := aux_sym_94 h s aux_sym_7649 l ((e F).2 fun _ x => x) g ind _ rfl
  exact ⟨L, inferInstance, inferInstance, ξ, a, _, _, e, a1, a2, congrArg _ a3.symm, q, _, u, D, 1, f, aux_sym_4243.tb,
    Matrix.ext fun i j => (aux_sym_4243.dual i j).trans Matrix.one_apply.symm, Nat.one_pos, by omega, aux_sym_1305, r⟩
end AuxNs2186.AuxNs2720
