module
public import Proofs.CoreArithmetic.MatrixLinearNs768CoreArithmeticStruct370

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

def coreArithmeticDef_936 (b : ℕ) : ℕ := ack (4 * b + 21) (b + 5)

def IsCoreArithmeticEqPred1716 (A : ℕ → ℕ) : Prop :=
  CoreArithmeticNs3170 A ∧ CoreArithmeticNs3494 A CoreArithmeticStruct370 ∧ CoreArithmeticNs3494 A Local2 ∧ CoreArithmeticNs3494 A fun G => IsMatrixLinearEqPred282 G fun _ => True

def IsCoreArithmeticEqPred2882 (k : ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ A : ℕ → ℕ, IsCoreArithmeticEqPred1716 A → CoreArithmeticNs3494 (jump^[k] A) P

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
