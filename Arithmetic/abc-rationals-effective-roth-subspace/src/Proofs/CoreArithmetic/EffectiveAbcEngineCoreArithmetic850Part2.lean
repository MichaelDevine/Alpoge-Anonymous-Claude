import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmetic2584Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50Part3
import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticNs1672

namespace Arithmetic2.EffectiveAbcEngine
def coreArithmeticDef_850 (n m : ℕ) : ℕ := ((100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2)) ^ (E.CoreArithmeticNs3914.coreArithmeticDef_50 n * 530)
end Arithmetic2.EffectiveAbcEngine

noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open E PlacedTensorLiouville CoreArithmeticNs3914

def IsLogCardExistsPred : Prop := ∀ {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A), d.IsLogLePred30 2000 → ∀ (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n →
  10 ^ 6 * ((ExplicitBounds.coreArithmeticDef_2508 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (coreArithmeticDef_50 n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
  (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 → ∃ S : ExplicitBounds.CoreArithmeticNs1672 d n, ExplicitBounds.CardStruct30 S (coreArithmeticDef_50 n) J t ∧
    ExplicitBounds.LogStruct44 n (coreArithmeticDef_50 n) (coreArithmeticDef_50 n * 530) S.schemesCurvesDef_788 J t ∧ S.sizes = 𝔖
def IsLogExistsPred44 : Prop := ∀ (n : ℕ) (Q J : ℝ), 0 < n → 1 ≤ Q → (Q * 3 ^ (100 * n ^ 2)) ^ (coreArithmeticDef_50 n * 530) ≤ J →
  ∃ t : ℝ, Q ≤ t ∧ t ^ (coreArithmeticDef_50 n * 530) ≤ J ∧ 5 * (2 * Real.log J + 4) ^ n ≤ √t
def CoreArithmeticNs3956 : Prop := ∀ j : ℕ, 2 ≤ j → MatrixLinearNs1664.abelianHeightsDef_622 (coreArithmeticDef_2280 coreArithmeticDef_850) j ≤ AbcStatement.tower 2 (12 * j + 65)

def IsCoreArithmeticEqPred1238 : Prop := IsLogLePred56 → IsLogCardExistsPred
def IsCoreArithmeticEqPred1396 : Prop := IsLogExistsPred44 → IsLogCardExistsPred → IsCoreArithmeticLePred466 coreArithmeticDef_850
def PolynomialRingsNs336 : Prop := MatrixLinearNs1664.IsCoreArithmeticLePred398 → IsCoreArithmeticLePred156 → CoreArithmeticNs3956

theorem core_arithmetic_prop_lem_1116 (span : PolynomialRingsNs1992.IsMvpolyPolyPrimeLePred4 PolynomialRingsNs1992.abelianHeightsDef_770) (artin_galois_iff_lem_538 : ConvexMeasureNs1770 coreArithmeticDef_2604)
    (core_arithmetic_eq_lem_17520 : IsCoreArithmeticEqPred2650) (loc : IsCoreArithmeticEqPred126) (IsMvpolyPolySuppLePred16 : MatrixLinearNs1664.IsCoreArithmeticEqPred642) {L : ℕ → ℕ → ℕ} (rule : IsCoreArithmeticLePred466 L) :
    MatrixLinearNs1664.IsCoreArithmeticPropPred82 PolynomialRingsNs32 (coreArithmeticDef_2280 L) :=
  IsMvpolyPolySuppLePred16 _ (loc span _ (core_arithmetic_eq_lem_17520 artin_galois_iff_lem_538 L rule))

section
variable (sum_mem_of_ideal_lem_10 : ∀ j, 2 ≤ j → MatrixLinearNs1664.IsLogCoprimeLePred2 j (MatrixLinearNs1664.abelianHeightsDef_622 (coreArithmeticDef_2280 coreArithmeticDef_850) j)) (tower : CoreArithmeticNs3956)
include sum_mem_of_ideal_lem_10 tower

theorem core_arithmetic_prop_lem_376 (nat : MatrixLinearNs1664.IsCoreArithmeticLePred302) (n : ℕ) : AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 3 (12 * n + 90) : ℕ) :=
  nat n _ (12 * (n + 2) + 65) (tower _ (by omega)) (sum_mem_of_ideal_lem_10 _ (by omega))

theorem core_arithmetic_prop_lem_2002 (h : MatrixLinearNs1664.IsCoreArithmeticExistsPred498) : MatrixLinearNs1664.IsLogCoprimeLePred4 (12 : ℕ) (78 : ℕ) :=
  h 12 65 (by norm_num) fun j hj => ⟨_, tower j hj, sum_mem_of_ideal_lem_10 j hj⟩
end

end Arithmetic2.EffectiveAbcEngine
