import Proofs.General.AuxLemmas19

namespace aux_sym_5167.E.AuxNs377

def computableDef_146 : Prop := Primrec₂ fun a b : ℕ => a ^ b

def computableDef_125 : Prop :=
  ∀ (α : Type) [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
    Computable (fun x => f x + g x) ∧ Computable (fun x => f x * g x) ∧ Computable (fun x => f x ^ g x) ∧
      Computable (fun x => max (f x) (g x)) ∧ Computable (fun x => f x - g x)

def computableDef_190 : Prop :=
  ∀ (α : Type) [Primcodable α] (f : ℕ → ℕ) (m n : α → ℕ), Computable f → Computable m → Computable n →
    Computable fun x => f^[m x] (n x)

def computableDef_41 : Prop := Computable₂ aux_sym_8097

def auxDef_12841 : Prop :=
  ∀ m m' n n' : ℕ, n ≤ aux_sym_8097 m n ∧ (m ≤ m' → n ≤ n' → aux_sym_8097 m n ≤ aux_sym_8097 m' n') ∧
    aux_sym_8097 m (aux_sym_8097 m' n) = aux_sym_8097 (m + m') n ∧
    ∀ a b : ℕ, a ≤ aux_sym_8097 m n → b ≤ aux_sym_8097 m n →
      a + b ≤ aux_sym_8097 (m + 3) n ∧ a * b ≤ aux_sym_8097 (m + 3) n ∧ a ^ b ≤ aux_sym_8097 (m + 3) n

end aux_sym_5167.E.AuxNs377
