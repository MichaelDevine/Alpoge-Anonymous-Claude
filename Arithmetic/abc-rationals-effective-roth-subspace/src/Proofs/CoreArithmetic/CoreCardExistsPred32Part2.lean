import Proofs.CoreArithmetic.Arithmetic2CardLePred122

section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Core
open Arithmetic2

def IsCardExistsPred32 : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → ∃ J₀ Q : ℕ, PolynomialRingsNs32 ι κ φ n s k J₀ Q

end Arithmetic2.WittSubspaceWeightNs10.Core
