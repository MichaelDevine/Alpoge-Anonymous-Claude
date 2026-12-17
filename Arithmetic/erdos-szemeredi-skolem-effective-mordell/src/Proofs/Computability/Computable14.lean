import Proofs.NumberField.NumberFieldMvpolyPolyLe19

namespace aux_sym_5167.D

def computableDef_97 : Prop :=
  ∀ (B aux_sym_10515 : ℕ → ℕ) (aux_sym_10316 : ℕ → ℕ → ℕ → ℕ), Computable B → Computable aux_sym_10515 →
    Computable (fun q : ℕ × ℕ × ℕ => aux_sym_10316 q.1 q.2.1 q.2.2) →
    Computable (fun q : ℕ × ℕ × ℕ => aux_sym_3344 B aux_sym_10515 aux_sym_10316 q.1 q.2.1 q.2.2)

end aux_sym_5167.D
