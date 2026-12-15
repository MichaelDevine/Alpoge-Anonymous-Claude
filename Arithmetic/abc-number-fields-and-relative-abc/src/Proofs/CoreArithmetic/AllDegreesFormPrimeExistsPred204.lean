import Proofs.WittSubspace.AllDegreesFormValuesMatrix172Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50Part4

noncomputable section
namespace Arithmetic2.AllDegreesForm
open scoped NNReal BigOperators
open PlacedTensorLiouville PlacedTensorLiouville.Heights NumberField Arithmetic2.E Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

def IsPrimeExistsPred204 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), 0 < n → 0 < η → η < 1 / 4 →
    (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) → (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → MatrixLinearNs370.polynomial_rings_prop_lem_12 η l ≤ MatrixLinearNs370.lo η l') → 7 ≤ p →
    ∃ 𝒥 : MatrixLinearNs370.ConvexMeasureNs280 W n η Λ, (𝒥.IsCardZmodLePred ∧ IsZmodExistsPred12 𝒥) ∧ ∀ l : Λ, ∃ S : MatrixLinearNs370.ConvexMeasureIncNs W n l η,
      E.CoreArithmeticNs4020.IsCoreArithmeticExistsPred474 S ∧ ∀ (j : Fin n) E, MatrixLinearNs1134 E →
        𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.convexMeasureDef_4 (S.T.G (j + 1) E)

def IsLogCardExistsPred2 : Prop :=
  ∀ {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n → 10 ^ 6 * ((coreArithmeticDef_1512 2000 n : ℝ) + 1) ^ 3 ≤ t →
    t ^ (E.CoreArithmeticNs3914.coreArithmeticDef_50 n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
    (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 →
    ∃ S : ConvexMeasureNs412 d n, CombinatoricsGraphNs S (E.CoreArithmeticNs3914.coreArithmeticDef_50 n) J t ∧ ContainsSpecialLinear n (E.CoreArithmeticNs3914.coreArithmeticDef_50 n) (E.CoreArithmeticNs3914.coreArithmeticDef_50 n * 530) S.c₀ J t ∧
      S.sizes = 𝔖 ∧ S.c₀ = 2000 ∧
      ∃ ξ : ∀ P : Nat.Primes, MatrixZmodStruct10 (p := P) (A.res P) n, ∀ P ∈ S.W, WittSubspaceNs702 (S.ζ' P) (ξ P) S.κ' S.lam

def IsCoreArithmeticEqPred1766 : Prop := IsPrimeExistsPred204 → IsLogCardExistsPred2

end Arithmetic2.AllDegreesForm
