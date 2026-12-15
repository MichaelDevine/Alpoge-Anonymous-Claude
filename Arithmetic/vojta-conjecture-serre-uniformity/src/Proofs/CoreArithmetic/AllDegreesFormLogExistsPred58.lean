import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs

namespace Arithmetic2.AllDegreesForm
open AbcStatement

def IsLogExistsPred58 : Prop := ∀ (P : AbcStatement.Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsSumProdExistsPred2 m k (f i)) →
  ∀ ε > 0, ∃ (U : P.PolynomialRingsNs1768 f) (B : ℕ), ∀ d : ℕ,
    P.LogHeightDiscrFinrankStruct20 m k U d ε fun L => B * ((1 + Real.log d) ^ B + L / d)

def IsCoreArithmeticExistsPred522 : Prop := ∀ (P : AbcStatement.Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsSumProdExistsPred2 m k (f i)) →
  ∀ ε > 0, ∃ (U : P.PolynomialRingsNs1768 f) (C : ℝ), ∀ d : ℕ, P.LogHeightDiscrFinrankStruct20 m k U d ε fun L => C * (1 + L)

end Arithmetic2.AllDegreesForm
