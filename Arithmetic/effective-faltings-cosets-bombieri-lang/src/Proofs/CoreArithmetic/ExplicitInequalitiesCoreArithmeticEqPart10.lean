module
public import Proofs.AbelianHeights.AbcStatementNaturalRadical
public import Proofs.WittSubspace.WittSubspaceNs82TargetCoeffSum4

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement

def IsCoreArithmeticEqPred1018 (K : ℕ → ℕ) : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)

def IsCoreArithmeticLePred368 (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ q t : ℕ, 3 ≤ q → Arithmetic2.WittSubspaceNs82.MvpolyPolyFinrankStruct38 1 q (1 / ((t : ℝ) + 1)) (T q t)

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
