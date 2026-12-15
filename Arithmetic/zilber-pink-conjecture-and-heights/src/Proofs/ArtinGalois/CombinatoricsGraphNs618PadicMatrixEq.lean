module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumEq804

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem padic_val_matrix_eq_of_prime_lem (ℓ : Nat.Primes) (S : h.W.M.Sub κ) (a : 𝓞 L) (ha : a ≠ 0) :
    h.A.matrixMatrixPrimeDef ℓ (matrixDef_8 h.ω (a • (1 : Matrix κ κ (𝓞 L)))) (h.e κ S) =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (ConvexMeasureNs826.matrixLinearDef_900 S) :=
  h.scalar ℓ S a ha

end Ext

end AnalyticZeroFree.Field
