import Proofs.PolynomialRings.TowerConstantsCardLePred94
import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmetic2600
import Proofs.PolynomialRings.PolynomialRingsNs1992PolynomialRings1092

namespace Arithmetic2.CoreArithmeticNs128
open E WittSubspaceNs70 PolynomialRingsNs1992
def coreArithmeticDef_1198 (n m : ℕ) : ℕ := (100 * m ^ 3) ^ (200 * CoreArithmeticNs4020.coreArithmeticDef_2832 n)
def coreArithmeticDef_2104 (a k : ℕ) : ℕ := coreArithmeticDef_1198 a (2 * k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * k ^ 4))
def coreArithmeticDef_2322 (a k : ℕ) : ℕ := (2 * k + 2) ^ (20 * (a + 1) ^ 4)
def coreArithmeticDef_868 (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (F (5 * a ^ 2) (coreArithmeticDef_2322 a k) + 1) * coreArithmeticDef_2322 a k
def coreArithmeticDef_2280 : ℕ → ℕ → ℕ := TowerConstants.coreArithmeticDef_2768 (coreArithmeticDef_868 coreArithmeticDef_2104)
def size (d t : ℕ) : ℕ := blockSize (polynomialRingsDef_1122 CoreArithmeticNs156.coreArithmeticDef_32 CoreArithmeticNs156.coreArithmeticDef_260 mvpolyPolyDef_960 d t)
def coreArithmeticDef_922 (B : ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  coreArithmeticDef_1432 F.wittSubspaceDef_370 d t (B (TowerConstants.combinatoricsGraphDef d t) (size d t)) ((B (TowerConstants.combinatoricsGraphDef d t) (size d t) + 1) * size d t)
end Arithmetic2.CoreArithmeticNs128

noncomputable section
namespace Arithmetic2.CoreArithmeticNs128
open E WittSubspaceNs70 PlacedTensorLiouville TowerConstants PolynomialRingsNs1992 E.CoreArithmeticNs4020

def IsLogCardExistsPred6 : Prop := ∀ {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A), d.IsLogLePred30 2000 → ∀ (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n →
  10 ^ 6 * ((coreArithmeticDef_1512 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ coreArithmeticDef_2832 n ≤ J → Real.log J ≤ t → (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) →
  100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 → ∃ S : ConvexMeasureNs412 d n, CombinatoricsGraphNs S (coreArithmeticDef_2600 n) J t ∧
    ContainsSpecialLinear n (coreArithmeticDef_2600 n) (coreArithmeticDef_2600 n * coreArithmeticDef_388 n) S.c₀ J t ∧ S.sizes = 𝔖
def IsCoreArithmeticEqPred1928 : Prop := IsLogLePred72 → IsLogCardExistsPred6
def IsCoreArithmeticEqPred2650 : Prop := IsLogCardExistsPred6 → IsCardLePred94 coreArithmeticDef_2104
def IsCoreArithmeticEqPred126 : Prop := IsMvpolyPolyPrimeLePred4 abelianHeightsDef_770 → ∀ F, IsCardLePred94 F → IsCoreArithmeticPropPred82 IsPrimeCoprimeSumExistsPred (CoreArithmeticNs128.coreArithmeticDef_868 F)
def IsCoreArithmeticEqPred1418 : Prop := IsMvpolyPolyCardExistsPred34 CoreArithmeticNs156.coreArithmeticDef_32 CoreArithmeticNs156.coreArithmeticDef_260 mvpolyPolyDef_960 → ∀ B, IsCoreArithmeticPropPred82 PolynomialRingsNs32 B →
  ∀ d t : ℕ, AbcStatement.ArtinGaloisNs1958 d (1 / (t + 1)) (CoreArithmeticNs128.coreArithmeticDef_922 B d t)
def CoreArithmeticNs3956 : Prop := ∀ d t : ℕ, CoreArithmeticNs128.coreArithmeticDef_922 CoreArithmeticNs128.coreArithmeticDef_2280 d t < AbcStatement.tower 2 (5 * 10 ^ 5 * 2 ^ d * (t + 2) - 1)
def IsCoreArithmeticLtPred10 : Prop := ∀ n A x : ℕ, A < AbcStatement.tower 2 x → AbcStatement.ArtinGaloisNs1958 1 (1 / (n + 1)) A →
  AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 3 (x + 1) : ℕ)

theorem core_arithmetic_prop_lem_2918 (hS : IsMvpolyPolyPrimeLePred4 abelianHeightsDef_770) (hC : IsMvpolyPolyCardExistsPred34 CoreArithmeticNs156.coreArithmeticDef_32 CoreArithmeticNs156.coreArithmeticDef_260 mvpolyPolyDef_960) (hL : IsLogLePred72)
    (h₀ : IsCoreArithmeticEqPred1928) (h₁ : CoreArithmeticNs128.IsCoreArithmeticEqPred2650) (h₂ : CoreArithmeticNs128.IsCoreArithmeticEqPred126) (h₃ : IsCoreArithmeticEqPred642) (h₄ : CoreArithmeticNs128.IsCoreArithmeticEqPred1418) (h₅ : CoreArithmeticNs128.CoreArithmeticNs3956)
    (h₆ : CoreArithmeticNs128.IsCoreArithmeticLtPred10) (n : ℕ) :
    AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 3 (5 * 10 ^ 5 * 2 ^ 1 * (n + 2) - 1 + 1) : ℕ) :=
  h₆ n _ _ (h₅ 1 n) (h₄ hC _ (h₃ _ (h₂ hS _ (h₁ (h₀ hL)))) 1 n)

end Arithmetic2.CoreArithmeticNs128
