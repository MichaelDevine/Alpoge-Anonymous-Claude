import Proofs.General.AuxLemmas19

namespace aux_sym_5167.E.AuxNs377

def computableDef_146 : Prop := Primrec₂ fun a b : ℕ => a ^ b

def computableDef_125 : Prop :=
  ∀ (α : Type) [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
    Computable (fun x => f x + g x) ∧ Computable (fun x => f x * g x) ∧
        Computable (fun x => f x ^ g x) ∧
      Computable (fun x => max (f x) (g x)) ∧ Computable (fun x => f x - g x)

end aux_sym_5167.E.AuxNs377
