import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs

namespace Arithmetic2.WittSubspaceNs64
open AbcStatement

def IsCoreArithmeticExistsPred356 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsSumProdExistsPred2 m k (f i)) →
  ∀ ε > 0, ∃ (U : P.PolynomialRingsNs1768 f) (B : ℝ), ∀ d, ∃ C : ℝ, P.LogHeightDiscrFinrankStruct20 m k U d ε fun L => B * (L / d) + C

end Arithmetic2.WittSubspaceNs64
