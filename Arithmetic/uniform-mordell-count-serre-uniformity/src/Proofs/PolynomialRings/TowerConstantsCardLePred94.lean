import Proofs.PolynomialRings.EAuxiliaryConstant
import Proofs.CoreArithmetic.AbcStatementTower
import Proofs.CoreArithmetic.TowerConstantsCoreArithmetic2322

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.TowerConstants
open E PlacedTensorLiouville PlacedTensorLiouville.Heights MvPolynomial WittSubspaceNs70
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)

def IsCardLePred94 (F : ℕ → ℕ → ℕ) : Prop := ∀ (T : WittSubspaceNs848) (a : ℕ), T.MatrixLinearNs126 → (∀ l, T.τ l ≤ 1) →
  Fintype.card T.ι ≤ a → T.n ≤ a → IsPrimeExistsPred126 T (F a T.k) (F a T.k)

def IsCoreArithmeticPropPred82 (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → C ι κ φ n s k (F a k) (F a k)

def IsCoreArithmeticEqPred126 : Prop := ∀ F, IsCardLePred94 F → IsCoreArithmeticPropPred82 IsPrimeCoprimeSumExistsPred (coreArithmeticDef_868 F)

def IsCoreArithmeticEqPred642 : Prop := ∀ F, IsCoreArithmeticPropPred82 IsPrimeCoprimeSumExistsPred F → IsCoreArithmeticPropPred82 PolynomialRingsNs32 (coreArithmeticDef_2768 F)

def IsCoreArithmeticEqPred1418 : Prop := ∀ B, IsCoreArithmeticPropPred82 PolynomialRingsNs32 B → ∀ d t : ℕ, AbcStatement.ArtinGaloisNs1958 d (1 / (t + 1)) (coreArithmeticDef_922 B d t)

def CoreArithmeticNs3956 : Prop :=
  ∀ d t : ℕ, coreArithmeticDef_1928 d t < AbcStatement.tower 3 (10 ^ 5 * 2 ^ d * (t + 2) - 1)

def IsCoreArithmeticLtPred10 : Prop := ∀ n A x : ℕ, A < AbcStatement.tower 3 x → AbcStatement.ArtinGaloisNs1958 1 (1 / (n + 1)) A →
  AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 4 (x + 1) : ℕ)

end Arithmetic2.TowerConstants
