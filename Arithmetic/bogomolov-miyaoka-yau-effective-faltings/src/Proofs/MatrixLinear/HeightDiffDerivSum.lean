import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearIff

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Height

open Module MatrixLinearNs86
open scoped NNReal Classical

set_option linter.unusedVariables false

section CMFieldProperties
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def diff_deriv_sum_eq_lem_2 {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (x : Place Ω F) : ℝ≥0 :=
  b (x.val (M.gen X (M.sp x) * X.D x.polynomial_rings_exists_lem_18))

structure MatrixLinearStruct318 (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (x : Place Ω F) (μ : ℝ≥0) : Prop where
  upper : ∀ n ≥ (1 : ℤ), ∀ j : ℕ, ∀ q ∈ X.R n 0, x.suppSumProdDef (j - n * X.K x) q →
    b (coeff_eq_lem_6 X n x.polynomial_rings_exists_lem_18 x j q) * μ ^ (n + j) ≤ IsAbsExistsPred188 X n b q
  unit : ∃ s ∈ X.R 3 0, IsAbsExistsPred188 X 3 b s ≤ 1 ∧ b (coeff_eq_lem_6 X 3 x.polynomial_rings_exists_lem_18 x 0 s) * μ ^ 3 = 1

def IsMatrixLinearExistsPred68 {t : Ω} (C : AbelianHeightsStateNs L F t) (x : Place Ω F) (h : ℝ) : Prop :=
  ∃ μ : ArtinGaloisDefsNs6 L t → ℝ≥0, (∀ b, MatrixLinearStruct318 C.X b.1 x (μ b)) ∧ ConvexMeasureNs18 (fun b => matrixLinearDef_900 (μ b)) ∧ h = integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (μ b)

def matrix_linear_le_lem_12 {t : Ω} (C : AbelianHeightsStateNs L F t) (n : ℤ) (E : SchemesCurvesNs8 Ω F) : ℝ := submoduleDef_78 (C.ν n) (C.X.R n (-E))

end CMFieldProperties

def MatrixLinearNs166 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => ∀ x : Place Ω F, ∀ n ≥ (1 : ℤ), ∀ j : ℕ,
  ∀ q ∈ X.R n 0, x.suppSumProdDef (j - n * X.K x) q → b (coeff_eq_lem_6 X n x.polynomial_rings_exists_lem_18 x j q) * diff_deriv_sum_eq_lem_2 M X b x ^ (n + j) ≤ IsAbsExistsPred188 X n b q

def MatrixLinearStruct304 : Prop := ∀ (L : Type) [Field L] (S : MatrixLinearNs2202 L), S.IsMatrixLinearIffPred42 → ∀ β : S.CoreArithmeticNs3758,
  ∃ y ∈ S.CoreArithmeticStepNs2 3 0, y β.1 ≠ 0 ∧ β.2.nat_deg_exists_lem (y β.1 * S.gen β ^ 3) = 0

def IsMatrixLinearExistsPred602 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ x : Place Ω F,
  ∃ s ∈ X.R 3 0, IsAbsExistsPred188 X 3 b s ≤ 1 ∧ b (coeff_eq_lem_6 X 3 x.polynomial_rings_exists_lem_18 x 0 s) * diff_deriv_sum_eq_lem_2 M X b x ^ 3 = 1

def IsSumFrequentlyPred : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (V : Type) [AddCommGroup V] [Module Ω V] (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (W : Submodule Ω V) (l : V →ₗ[Ω] Ω)
    (φ : ArtinGaloisDefsNs6 L t → ℝ≥0), MatrixLinearLocalNs ν W → (∃ v ∈ W, l v ≠ 0) → (∀ b, φ b ≠ 0) →
    ((∀ b, (∀ v ∈ W, b.1 (l v) * φ b ≤ ν b v) ∧ ∃ v ∈ W, l v ≠ 0 ∧ ν b v ≤ b.1 (l v) * φ b) →
      ConvexMeasureNs18 fun b => matrixLinearDef_900 (φ b)) ∧
    (ConvexMeasureNs18 (fun b => matrixLinearDef_900 (φ b)) →
      ((∀ b, ∀ v ∈ W, b.1 (l v) * φ b ≤ ν b v) →
        submoduleDef_78 ν W - submoduleDef_78 ν (W ⊓ LinearMap.ker l) ≤ integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (φ b)) ∧
      ((∀ b, ∃ v ∈ W, l v ≠ 0 ∧ ν b v ≤ b.1 (l v) * φ b) →
        (integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (φ b)) ≤ submoduleDef_78 ν W - submoduleDef_78 ν (W ⊓ LinearMap.ker l)))

def FinrankSubmoduleStruct6 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (V : Type) [AddCommGroup V] [Module Ω V] (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (W : Submodule Ω V) (a : ℝ), MatrixLinearLocalNs ν W →
    submoduleDef_78 ν (⊥ : Submodule Ω V) = 0 ∧ (∀ a', a ≤ a' → IsFinrankSubmoduleLePred8 ν W a → IsFinrankSubmoduleLePred8 ν W a') ∧
    (∀ W' ≤ W, finrank Ω W = finrank Ω W' + 1 → IsFinrankSubmoduleLePred8 ν W' a → -a ≤ submoduleDef_78 ν W - submoduleDef_78 ν W' → IsFinrankSubmoduleLePred8 ν W a) ∧
    ∀ v ∈ W, v ≠ 0 → IsFinrankSubmoduleLePred8 ν (Ω ∙ v) (-submoduleDef_186 ν v)

def IsMatrixLinearExistsPred100 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ x, ∃ h, IsMatrixLinearExistsPred68 C x h

def IsMatrixLinearNePred10 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ x h, IsMatrixLinearExistsPred68 C x h → ∀ n ≥ (2 : ℤ), ∀ j : ℕ,
  C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) ≠ C.X.R n (-Finsupp.single x (j : ℤ)) →
    matrix_linear_le_lem_12 C n (Finsupp.single x (j : ℤ)) - matrix_linear_le_lem_12 C n (Finsupp.single x ((j : ℤ) + 1)) ≤ (n + j) * h

def AbelianHeightsNs122 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ x h, IsMatrixLinearExistsPred68 C x h → ∀ E ≥ (0 : SchemesCurvesNs8 Ω F),
  ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀, n * h - c ≤ matrix_linear_le_lem_12 C n E - matrix_linear_le_lem_12 C n (E + Finsupp.single x 1)

def IsMatrixLinearLePred42 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ x h, IsMatrixLinearExistsPred68 C x h → h ≤ 0 →
  C.matrixLinearDef_800 ≤ 4 * genus Ω F * (genus Ω F - 1) * h

def CoreArithmeticNs32 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ η : ℝ, (∀ x h, IsMatrixLinearExistsPred68 C x h → η ≤ h) →
  ∀ E ≥ (0 : SchemesCurvesNs8 Ω F), ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀, n * E.deg_ne_lem * η - c ≤ matrix_linear_le_lem_12 C n 0 - matrix_linear_le_lem_12 C n E ∧
    (0 ≤ η → ∀ a ≥ c, IsFinrankSubmoduleLePred8 (C.ν n) (C.X.R n (-E)) a → IsFinrankSubmoduleLePred8 (C.ν n) (C.X.R n 0) a)

def IsMatrixLinearExistsPred126 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ c ≥ (2 : ℤ), ∀ s ∈ C.X.R c 0, s ≠ 0 →
  ∃ E ≥ (0 : SchemesCurvesNs8 Ω F), E.deg_ne_lem = c * (2 * genus Ω F - 2) ∧ ∀ n ≥ (2 : ℤ),
    matrix_linear_le_lem_12 C n 0 + (2 * n - 1) * (genus Ω F - 1) * submoduleDef_186 (C.ν c) s ≤ matrix_linear_le_lem_12 C (c + n) E ∧
    ∀ a, IsFinrankSubmoduleLePred8 (C.ν n) (C.X.R n 0) a → IsFinrankSubmoduleLePred8 (C.ν (c + n)) (C.X.R (c + n) (-E)) (a - submoduleDef_186 (C.ν c) s)

def IsLogHeightDiscrFinrankExistsPred14 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ η : ℝ, (∀ x h, IsMatrixLinearExistsPred68 C x h → η ≤ h) →
  ∀ c ≥ (2 : ℤ), ∀ s ∈ C.X.R c 0, s ≠ 0 → (2 * genus Ω F - 2) * (submoduleDef_186 (C.ν c) s + c * η) ≤ c * C.matrixLinearDef_800

def CoreArithmeticNs1004 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ c ≥ (2 : ℤ), ∃ s ∈ C.X.R c 0, s ≠ 0 ∧
  C.la + c * (c - 1) / 2 * C.matrixLinearDef_800 ≤ (2 * c - 1) * (genus Ω F - 1) * (submoduleDef_186 (C.ν c) s + 1)

def IsMatrixLinearLePred2 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => 0 ≤ C.matrixLinearDef_800 ∧ ∀ x h, IsMatrixLinearExistsPred68 C x h → 0 ≤ h

def IsMatrixLinearExistsPred336 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C =>
  ∀ ε > (0 : ℝ), ∃ c, ∀ n ≥ (2 : ℤ), IsFinrankSubmoduleLePred8 (C.ν n) (C.X.R n 0) (ε * n + c)

def IsMatrixLinearEqPred1334 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs3288 → WittSubspaceWeightsNs4 → IsMatrixLinearIffPred34 → IsMatrixLinearExistsPred214 → IsMatrixLinearExistsPred52 → MatrixLinearNs166
def IsMatrixLinearEqPred34 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs3288 → MatrixLinearStruct304
def IsMatrixLinearEqPred942 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs3288 → WittSubspaceWeightsNs4 → IsMatrixLinearIffPred34 → IsMatrixLePred12 → MatrixLinearStruct304 → IsMatrixLinearExistsPred602
def IsPolynomialRingsEqPred492 : Prop := DegStruct10 → IsSumFrequentlyPred
def IsMatrixLinearEqPred1414 : Prop := DegStruct10 → FinrankSubmoduleStruct6
def IsMatrixLinearEqPred1406 : Prop := LinearRecurrenceNs64 → DegStruct10 → IsMatrixLinearExistsPred14 → IsLinIndepSubmoduleExistsPred6 → IsMatrixLinearIffPred34 → MatrixLinearNs166 → IsMatrixLinearExistsPred602 →
  IsSumFrequentlyPred → IsMatrixLinearExistsPred100
def IsMatrixLinearEqPred1876 : Prop := LinearRecurrenceNs64 → DegStruct10 → IsLinIndepSubmoduleExistsPred6 → IsMatrixLinearIffPred34 → IsSumFrequentlyPred → IsMatrixLinearNePred10
def MatrixLinearNs1966 : Prop := LinearRecurrenceNs64 → DegStruct10 → IsLinIndepSubmoduleExistsPred6 → IsMatrixLinearIffPred34 → IsSumFrequentlyPred → AbelianHeightsNs122
def IsMatrixLinearEqPred484 : Prop := LinearRecurrenceNs64 → IsLinIndepSubmoduleExistsPred6 → IsMatrixLinearEqPred1982 → FinrankSubmoduleStruct6 → IsMatrixLinearNePred10 → IsMatrixLinearLePred42
def IsArtinGaloisEqPred1182 : Prop := LinearRecurrenceNs64 → DegStruct10 → IsLinIndepSubmoduleExistsPred6 → FinrankSubmoduleStruct6 → IsMatrixLinearExistsPred100 → AbelianHeightsNs122 → CoreArithmeticNs32
def IsMatrixLinearEqPred616 : Prop := LinearRecurrenceNs64 → DegStruct10 → IsLinIndepSubmoduleExistsPred6 → FinrankSubmoduleStruct6 → IsMatrixLinearExistsPred126
def IsWittSubspaceEqPred1214 : Prop := IsMatrixLinearEqPred1982 → CoreArithmeticNs32 → IsMatrixLinearExistsPred126 → IsLogHeightDiscrFinrankExistsPred14
def IsMatrixLinearEqPred1182 : Prop := LinearRecurrenceNs64 → DegStruct10 → IsLinIndepSubmoduleExistsPred6 → IsMatrixLinearEqPred1982 → CoreArithmeticNs1004
def IsMatrixLinearEqPred1970 : Prop := IsMatrixLinearLePred42 → IsLogHeightDiscrFinrankExistsPred14 → CoreArithmeticNs1004 → IsMatrixLinearLePred2
def IsMatrixLinearEqPred1450 : Prop := DegStruct10 → IsLinIndepSubmoduleExistsPred6 → FinrankSubmoduleStruct6 → CoreArithmeticNs32 → IsMatrixLinearExistsPred126 → CoreArithmeticNs1004 → IsMatrixLinearLePred2 → IsMatrixLinearExistsPred336
def PolynomialRingsNs1430 : Prop := DegStruct10 → IsMatrixLinearEqPred1982 → IsLogHeightDiscrFinrankExistsPred14 → IsMatrixLinearLePred2 → IsMatrixLinearExistsPred336 → Positivity

end Arithmetic2.CoreArithmeticNs3662.Height
