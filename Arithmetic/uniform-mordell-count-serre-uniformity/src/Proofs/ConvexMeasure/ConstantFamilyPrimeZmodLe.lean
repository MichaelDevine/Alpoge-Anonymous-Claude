import Proofs.ConvexMeasure.ConstantFamilyAbs
import Proofs.PolynomialRings.EAuxiliaryConstant
import Proofs.ConvexMeasure.GPrimePrimeZmodStruct

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.ConstantFamily
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)

def IsPrimeZmodLePred12 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) (s : CoreArithmeticNs3364) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (ζ : SchemesCurvesNs758 W n) (σ : ℝ)
    (E : G.MatrixLinearNs1586 dep → MatrixLinearNs370.towerBound → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
    MatrixLinearNs1650.PolynomialRingsNs34 ζ (σ ^ 2) → MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ G.zmodDef_352 s ζ E σ ∧ ∀ x x' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V), x.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k) → x'.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k) →
      MatrixLinearNs1650.ConvexMeasureNs1770.absDef_456 x + MatrixLinearNs1650.ConvexMeasureNs1770.absDef_456 x' ≤ k →
      |ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y x) (G.zmodDef_250 s ζ E σ y x') - G.zmodDef_352 s ζ E σ * IsConvexMeasureLePred102 p dep (s.N * σ) y x x'| ≤
        1 / k * G.zmodDef_352 s ζ E σ

def IsConvexMeasureExistsPred92 : Prop := G.PrimeZmodStruct → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (C ε : ℝ) (hε : 0 < ε), 0 ≤ C → IsFinrankAbsLePred2 dep C 1 → ε ≤ 1 → 100 * ((absDef dep : ℝ) + 1) * ε ≤ 1 →
  C * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : MatrixLinearNs1650.ConvexMeasureNs1770.ConvexMeasureNs1122, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧
    P.ConvexMeasureSitesNs2 (MatrixLinearNs1650.ConvexMeasureNs1770.artinGaloisDef_1574 dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (MatrixLinearNs1650.ConvexMeasureNs1770.primeDef_218 (MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep) P.N)) →
  IsPrimeZmodLePred12 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

def IsConvexMeasureLePred14 : Prop :=
  (∀ b : ℕ, 1 ≤ b → 0 ≤ coreArithmeticDef_2894 b ∧ coreArithmeticDef_2894 b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b) ∧
  ∀ b k : ℕ, 1 ≤ k → 0 < coreArithmeticDef_2348 b k ∧ coreArithmeticDef_2348 b k ≤ 1 ∧ 100 * ((b : ℝ) + 1) * coreArithmeticDef_2348 b k ≤ 1 ∧
    coreArithmeticDef_2894 b * k * coreArithmeticDef_2348 b k ≤ 1 / k

def IsConvexMeasureLePred96 : Prop := ∀ b n k : ℕ, 1 ≤ b → 1 ≤ n → 1 ≤ k →
  1 ≤ logSqrtDef_6 b n (coreArithmeticDef_2348 b k) ∧
  1 ≤ (comparisonConstant b n k : ℝ) * (coreArithmeticDef_2348 b k / logSqrtDef_6 b n (coreArithmeticDef_2348 b k)) ∧
  logSqrtDef_6 b n (coreArithmeticDef_2348 b k) ≤ comparisonConstant b n k ∧
  1 ≤ (comparisonConstant b n k : ℝ) * (coreArithmeticDef_748 b n (coreArithmeticDef_2348 b k) / 2) ∧
  max (coreArithmeticDef_2326 b n (coreArithmeticDef_2348 b k)) (absDef_126 b n (coreArithmeticDef_2348 b k)) ≤ comparisonConstant b n k
def IsConvexMeasureEqPred196 : Prop := IsConvexMeasureLePred14 → IsConvexMeasureLePred96

def IsConvexMeasureLePred56 : Prop := ∀ b b' n n' k k' : ℕ, b ≤ b' → n ≤ n' → k ≤ k' → comparisonConstant b n k ≤ comparisonConstant b' n' k'
def IsComputableEqPred70 : Prop := Computable comparisonConstantDiagonal

end Arithmetic2.E.ConstantFamily
