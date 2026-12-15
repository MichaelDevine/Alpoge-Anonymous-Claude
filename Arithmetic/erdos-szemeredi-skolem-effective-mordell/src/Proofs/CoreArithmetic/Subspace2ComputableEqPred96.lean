module
public import Proofs.MatrixLinear.Subspace2MatrixLinear718
public import Proofs.CoreArithmetic.Subspace2Poly136
public import Proofs.WittSubspace.Subspace2WittSubspace726
public import Proofs.CoreArithmetic.Subspace2DiscrFinrankLog
public import Proofs.WittSubspace.Subspace2InfPlaceFinPart6

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

def IsComputableEqPred96 : Prop :=
  ∀ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => absDef_328 (fun n R d t => A (n, R, d, t)) p.1 p.2.1 p.2.2

def IsComputableEqPred92 : Prop :=
  ∀ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => matrixLinearDef_884 (fun n R d t => A (n, R, d, t)) p.1 p.2.1 p.2.2

def IsComputableEqPred122 : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => coreArithmeticDef_1740 (fun n d t => A (n, d, t)) p.1 p.2.1 p.2.2

def IsComputableEqPred114 : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => kappa40 (fun n d t => A (n, d, t)) p.1 p.2.1 p.2.2

def IsComputableEqPred98 : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    (Computable fun p : ℕ × ℕ => wittSubspaceDef_566 (fun n d t => A (n, d, t)) p.1 p.2) ∧
      Computable fun n : ℕ => wittSubspaceDef_700 (fun n d t => A (n, d, t)) n

def IsComputableEqPred38 : Prop :=
  ∀ (A : ℕ × ℕ × ℕ → ℕ) (artinGaloisDef_1328 : ℕ → ℕ), Computable A → Computable artinGaloisDef_1328 →
    Computable fun p : ℕ × ℕ × ℕ => coreArithmeticDef_2168 (fun n d t => A (n, d, t)) artinGaloisDef_1328 p.1 p.2.1 p.2.2

def IsCoreArithmeticEqPred3002 : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, IsWittSubspaceLePred118 A → DiscrFinrankLogStruct42 A

end Arithmetic2.Roth.Subspace2
