import Proofs.CoreArithmetic.CoreArithmeticNs2854WittSubspaceNs18
import Proofs.WittSubspace.AllDegreesFormValuesMatrix172Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights NumberField
open Arithmetic2.E (ConvexMeasureNs412 CombinatoricsGraphNs ContainsSpecialLinear coreArithmeticDef_1512 coreArithmeticDef_1440)

variable {A : ConvexMeasureReductionNs} {n : ℕ}
structure Over (S₀ : ConvexMeasureNs412 A.d₀ n) (S : CoreArithmeticNs106 A n) : Prop where
  mem : ∀ P ∈ S.W, P.1 ∈ S₀.W
  card : S₀.W.card - 3 * discrFinrankLogDef_4 A.F ≤ S.card
  eq : S.c₀ = 2000 ∧ S.pmin = S₀.pmin ∧ S.artinGaloisDef_1300 = S₀.artinGaloisDef_1300 ∧ S.lam = S₀.lam ∧ S.κ = S₀.κ' ∧ S.CombinatoricsGraphNs470 = S₀.CombinatoricsGraphNs470 ∧
      S.AbelianHeightsNs490 = S₀.AbelianHeightsNs490 ∧ S.η = S₀.η
  zeta : S.ζ = S₀.ζ'

def IsPrimeExistsPred232 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S₀ : ConvexMeasureNs412 A.d₀ n)
    (ξ : ∀ P : Nat.Primes, MatrixZmodStruct10 (p := P) (A.A₀.res P) n),
  CoreArithmeticNs134 A 2000 → 0 ≤ S₀.κ' → (∀ P ∈ S₀.W, WittSubspaceNs702 (S₀.ζ' P) (ξ P) S₀.κ' S₀.lam) → ∃ S : CoreArithmeticNs106 A n,
      Over S₀ S

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
