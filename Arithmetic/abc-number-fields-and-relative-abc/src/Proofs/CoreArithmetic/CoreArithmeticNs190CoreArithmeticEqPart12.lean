import Proofs.CoreArithmetic.CoreArithmeticNs190Tower

namespace Arithmetic2.E.CoreArithmeticNs190

def IsCoreArithmeticEqPred2144 : Prop := Primrec₂ fun a b : ℕ => a ^ b

def ComputableStruct6 : Prop :=
  ∀ (α : Type) [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
    Computable (fun x => f x + g x) ∧ Computable (fun x => f x * g x) ∧
        Computable (fun x => f x ^ g x) ∧
      Computable (fun x => max (f x) (g x)) ∧ Computable (fun x => f x - g x)

end Arithmetic2.E.CoreArithmeticNs190
