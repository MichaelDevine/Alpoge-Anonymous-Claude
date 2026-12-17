import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.Finset.FinsetSumProdEq4
set_option autoImplicit false
namespace AuxNs2186.AuxNs6033.C
theorem mono {v : Prop} {n B B' : ℕ} (h : AuxNs2186.C.AuxNs173 v n B) (l : B ≤ B') : AuxNs2186.C.AuxNs173 v n B' := by
  repeat intro _
  refine Exists.imp (fun m a => ⟨a.1.trans l, a.2⟩) (?_ : ∃ m ≤ B, _)
  apply h <;> assumption
theorem all (aux_sym_9711 : AuxNs2186.C.finsetProdDef_31) (aux_sym_6292 : AuxNs2186.C.auxDef_7226) : AuxNs2186.C.auxDef_12427 := fun n => mono (aux_sym_294 (fun n b m z h => aux_sym_6292 _ _ (aux_sym_9711 n b m z h)) n) (aux_lem_7908 n)
end AuxNs2186.AuxNs6033.C
