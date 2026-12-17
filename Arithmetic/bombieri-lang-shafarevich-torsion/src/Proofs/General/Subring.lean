import Proofs.General.AuxDefs10
import Proofs.MvPolynomial.MvpolyMatrixSubring

namespace aux_sym_7646.D

theorem aux_lem_4823 : AuxStruct216 → mvpolyEvalDef_36 := fun _ _ _ P h =>
  aux_sym_7320.aux_sym_105 (Subring.closure {(2 : ℚ)⁻¹}) (Subring.subset_closure (Set.mem_singleton _)) P fun _ _ a b => h _ ⟨a, b⟩

end aux_sym_7646.D
