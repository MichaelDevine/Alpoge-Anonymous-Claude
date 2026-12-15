import Proofs.CoreArithmetic.CoreArithmeticNs190Tower

namespace Arithmetic2.E.CoreArithmeticNs190

def IsCoreArithmeticEqPred2144 : Prop := Primrec₂ fun a b : ℕ => a ^ b

def ComputableStruct6 : Prop :=
  ∀ (α : Type) [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
    Computable (fun x => f x + g x) ∧ Computable (fun x => f x * g x) ∧ Computable (fun x => f x ^ g x) ∧
      Computable (fun x => max (f x) (g x)) ∧ Computable (fun x => f x - g x)

def ComputableStruct10 : Prop :=
  ∀ (α : Type) [Primcodable α] (f : ℕ → ℕ) (m n : α → ℕ), Computable f → Computable m → Computable n →
    Computable fun x => f^[m x] (n x)

def IsComputableEqPred32 : Prop := Computable₂ tower

def IsCoreArithmeticLePred460 : Prop :=
  ∀ m m' n n' : ℕ, n ≤ tower m n ∧ (m ≤ m' → n ≤ n' → tower m n ≤ tower m' n') ∧
    tower m (tower m' n) = tower (m + m') n ∧
    ∀ a b : ℕ, a ≤ tower m n → b ≤ tower m n →
      a + b ≤ tower (m + 3) n ∧ a * b ≤ tower (m + 3) n ∧ a ^ b ≤ tower (m + 3) n

end Arithmetic2.E.CoreArithmeticNs190
