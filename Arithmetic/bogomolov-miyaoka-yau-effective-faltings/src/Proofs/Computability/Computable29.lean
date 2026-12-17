import Proofs.Computability.Computable14

namespace aux_sym_5167.D

theorem of_computable_lem_52 {B aux_sym_10515 : ℕ → ℕ} {aux_sym_10316 : ℕ → ℕ → ℕ → ℕ} (hE : computableDef_97) (aux_sym_519 : Computable B)
    (h_step_42461 : Computable aux_sym_10515) (cc : Computable fun q : ℕ × ℕ × ℕ => aux_sym_10316 q.1 q.2.1 q.2.2) (hB : cardDef_25 B)
    (hO : cardDef_132 aux_sym_10515) (hF : wittNumberFieldMvpolyDef_13 aux_sym_10316) (hA : wittPrimeDef_9) (hP : wittMvpolySubmoduleDef_11) : computableDef_102 :=
  ⟨aux_sym_3344 B aux_sym_10515 aux_sym_10316, hE B aux_sym_10515 aux_sym_10316 aux_sym_519 h_step_42461 cc, aux_lem_23953 hB hO hF hA hP⟩

end aux_sym_5167.D
