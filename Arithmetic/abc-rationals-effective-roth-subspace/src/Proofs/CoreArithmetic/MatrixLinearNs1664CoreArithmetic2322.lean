import Proofs.MatrixLinear.MatrixLinearNs1664PrimeMatrixLinearStruct354Part2
import Proofs.PolynomialRings.EConstantH
import Proofs.CoreArithmetic.AbcStatementTowerPart2
import Proofs.CoreArithmetic.GCoreArithmeticEqPart9
import Proofs.ConvexMeasure.GFiniteConvexMeasureMemPart2
import Proofs.ConvexMeasure.GPrimeZmodStruct
import Proofs.CoreArithmetic.GModWittSubspaceNs122Part2
import Proofs.CoreArithmetic.GFramesCoreArithmetic638
import Proofs.CoreArithmetic.CoreArithmeticNs2294CoreArithmeticLePart2
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs232CombinatoricsGraphEqPart4
import Proofs.CoreArithmetic.CombinatoricsGraphNs232CoreArithmeticLePart5
import Proofs.CoreArithmetic.CombinatoricsGraphNs232CoreArithmeticLePart6
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs232CombinatoricsGraphLePart4
import Proofs.CoreArithmetic.CoreArithmeticNs156CoreArithmetic2210Part2
import Proofs.ConvexMeasure.ConvexMeasureBoxNsMonoEq2Part2
import Proofs.PolynomialRings.PolynomialRingsNs1992PolynomialRings1092Part2

namespace Arithmetic2.MatrixLinearNs1664
open E
def coreArithmeticDef_2322 (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2))
def coreArithmeticDef_2768 (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2

def coreArithmeticDef_376 (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ coreArithmeticDef_376 j
def coreArithmeticDef_80 (j : ℕ) : ℕ := 600 * j
def tensor_liouville_prop_lem_2 (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def coreArithmeticDef_630 (j : ℕ) : ℕ := 10 * tensor_liouville_prop_lem_2 j * (2 * coreArithmeticDef_376 j + 5)
def coreArithmeticDef_1962 (j : ℕ) : ℕ := 2 * coreArithmeticDef_630 j + 77 * tensor_liouville_prop_lem_2 j
def size (j : ℕ) : ℕ := submodulePrimeDef (coreArithmeticDef_80 j) (coreArithmeticDef_1962 j) (PolynomialRingsNs1992.polynomialRingsDef_1092 2 (depth j) (coreArithmeticDef_1962 j))
def abelianHeightsDef_622 (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ := B (3 * coreArithmeticDef_80 j + 5) 2 (depth j + 1) (size j) + 2
end Arithmetic2.MatrixLinearNs1664

noncomputable section
namespace Arithmetic2.MatrixLinearNs1664
open E PlacedTensorLiouville

def IsCoreArithmeticPropPred82 (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k → C ι κ φ n s k (F a s n k) (F a s n k)

def IsCoreArithmeticEqPred642 : Prop := ∀ F, IsCoreArithmeticPropPred82 IsPrimeCoprimeSumExistsPred F → IsCoreArithmeticPropPred82 PolynomialRingsNs32 (coreArithmeticDef_2768 F)

def IsLogLePred28 : Prop := ∀ h t : ℕ, 1000 ≤ t →
  WittSubspaceNs392.ConvexMeasureNs326 3 (2 ^ h) (10 * t * (2 * h + 5)) (5 * t) (2 * (10 * t * (2 * h + 5)) + 77 * t) (20 * t / Real.log 2)
def IsCoreArithmeticLePred478 : Prop := ∀ j : ℕ, 2 ≤ j → HeightGap j (coreArithmeticDef_80 j) (depth j) (coreArithmeticDef_630 j) (coreArithmeticDef_1962 j) ∧ 1000 ≤ tensor_liouville_prop_lem_2 j ∧
  3 * coreArithmeticDef_80 j + 5 ≤ size j ∧ depth j + 1 ≤ size j
def IsCoreArithmeticLePred388 : Prop := IsLogLePred28 → IsCoreArithmeticLePred478 → IsMatrixLinearLePred138 → IsMatrixLinearLePred88 →
  ∀ B, IsCoreArithmeticPropPred82 PolynomialRingsNs32 B → ∀ j, 2 ≤ j → IsLogCoprimeLePred2 j (abelianHeightsDef_622 B j)
def IsCoreArithmeticLePred398 : Prop := ∀ j : ℕ, 2 ≤ j → size j ≤ 2 ^ (48 * j * (depth j + 1))
def IsCoreArithmeticLePred302 : Prop := ∀ n B x : ℕ, B ≤ AbcStatement.tower 2 x → IsLogCoprimeLePred2 (n + 2) B →
  AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 3 (x + 1) : ℕ)
def IsLogCoprimeLePred4 (A C : ℝ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  C < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) → Real.log c - Real.log (AbcStatement.naturalRadical (a * b * c)) ≤
    A * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - C)
def IsCoreArithmeticExistsPred498 : Prop := ∀ A C : ℕ, 0 < A → (∀ j, 2 ≤ j → ∃ B ≤ AbcStatement.tower 2 (A * j + C), IsLogCoprimeLePred2 j B) →
  IsLogCoprimeLePred4 A (A + C + 1 : ℕ)

end Arithmetic2.MatrixLinearNs1664
