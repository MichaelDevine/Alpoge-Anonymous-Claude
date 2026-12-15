import Proofs.ArtinGalois.ArtinGaloisNs3152ArtinGaloisStruct524

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

set_option linter.unusedVariables false

def IsSchemesCurvesEqPred78 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (B : Finset S.CoreArithmeticNs3758), IsMatrixIffPred b V.v f → (∀ β ∈ B, V.MatrixLinearNs2330 f β) →
  ∃ g ∈ V.A Ω f, ∀ β ∈ B, ∀ β' ∈ B, V.ev β g = V.ev β' g → V.CoreArithmeticNs3992 Ω f β β'

def PolynomialRingsBoundsNs4 : Prop := IsPolynomialRingsEqPred600 → IsSchemesCurvesEqPred78

def MvpolyPolyCoeffStruct46 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (φ : F → L), IsMatrixIffPred b V.v f →
  (∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, φ (a + a') = φ a + φ a' ∧ φ (a * a') = φ a * φ a') →
  (∀ (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 → φ (algebraMap Ω F c) = l) →
    ∃ β, V.MatrixLinearNs2330 f β ∧ ∀ a ∈ V.A Ω f, V.ev β a = φ a

def IsArtinGaloisEqPred670 : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct524 → IsPolyExistsPred10 → IsArtinGaloisEqPred1668 → IsPolynomialRingsEqPred600 → CoreArithmeticNs1128 → PolySumStruct → MvpolyPolyCoeffStruct46

def CoreArithmeticNs2600 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, IsMatrixIffPred b V.v f →
  (∀ x : Place Ω F, x.suppSumProdDef 0 f → b (x.val f) ≤ 1 → ∃ β, V.ConvexMeasureGenNs b f β x) ∧
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → w f ≤ 1 → (∃ i, V.v i = w) ∨
    ∃ β, V.MatrixLinearNs2330 f β ∧ ∀ a ∈ V.A Ω f, w (a - IsAbelianHeightsLePred24 Ω (V.ev β a)) < 1

def IsArtinGaloisEqPred2088 : Prop := LinearRecurrenceNs64 → IsArtinGaloisIffPred86 → IsPolynomialRingsEqPred600 → MvpolyPolyCoeffStruct46 → CoreArithmeticNs2600

def IsArtinGaloisIffPred : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (l : L), IsMatrixIffPred b V.v f → IsMatrixIffPred b V.v (f - IsAbelianHeightsLePred24 Ω l)⁻¹ ∧
  (∀ β, (V.MatrixLinearNs2330 (f - IsAbelianHeightsLePred24 Ω l)⁻¹ β ↔ ¬(V.MatrixLinearNs2330 f β ∧ V.ev β f = l)) ∧
    (¬V.MatrixLinearNs2330 f β ↔ V.MatrixLinearNs2330 (f - IsAbelianHeightsLePred24 Ω l)⁻¹ β ∧ V.ev β (f - IsAbelianHeightsLePred24 Ω l)⁻¹ = 0)) ∧
  ∀ β β', V.CoreArithmeticNs3992 Ω f β β' → V.ev β f ≠ l → V.CoreArithmeticNs3992 Ω (f - IsAbelianHeightsLePred24 Ω l)⁻¹ β β'

def IsArtinGaloisEqPred40 : Prop := LinearRecurrenceNs64 → IsArtinGaloisIffPred86 → IsArtinGaloisEqPred1668 → IsPolynomialRingsEqPred600 → IsArtinGaloisIffPred

def MatrixLinearGradingNs : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, IsMatrixIffPred b V.v f → ∀ g ∈ V.A Ω f, ∃ n : ℕ, ∀ ν : L,
  IsMatrixIffPred b V.v (f ^ n + IsAbelianHeightsLePred24 Ω ν * g) ∧ (∀ x : Place Ω F, x.suppSumProdDef 0 (f ^ n + IsAbelianHeightsLePred24 Ω ν * g) ↔ x.suppSumProdDef 0 f) ∧
    ∀ β, V.MatrixLinearNs2330 (f ^ n + IsAbelianHeightsLePred24 Ω ν * g) β ↔ V.MatrixLinearNs2330 f β

def IsArtinGaloisEqPred1300 : Prop := LinearRecurrenceNs64 → IsArtinGaloisIffPred86 → IsArtinGaloisEqPred1668 → IsPolynomialRingsEqPred600 → MatrixLinearGradingNs

def ArtinGaloisNs1540 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β, IsMatrixIffPred b V.v f → V.MatrixLinearNs2330 f β → ∀ a ∈ V.A Ω f, (∀ i, V.v i a = 1) →
  ∑ᶠ (x) (_ : V.ConvexMeasureGenNs b f β x), x.nat_deg_exists_lem a = ∑ᶠ (β') (_ : V.CoreArithmeticNs3992 Ω f β β'), β'.2.nat_deg_exists_lem (V.red β'.1 a)

def IsMatrixLinearEqPred1534 : Prop := LinearRecurrenceNs64 → IsArtinGaloisEqPred1668 → IsPolynomialRingsEqPred600 → CoreArithmeticNs1128 → IsSchemesCurvesEqPred78 → CoreArithmeticNs2600 → MatrixLinearGradingNs → ArtinGaloisNs1540

def PolynomialRingsLinearNs : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β a, IsMatrixIffPred b V.v f → V.MatrixLinearNs2330 f β → a ≠ 0 →
  ∑ᶠ (x) (_ : V.ConvexMeasureGenNs b f β x), x.nat_deg_exists_lem a = ∑ᶠ (β') (_ : V.CoreArithmeticNs3992 Ω f β β'), V.idealIdealDef Ω β' a

def IsArtinGaloisEqPred1574 : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct524 → IsPolyExistsPred10 → ConvexMeasureNs14 → IsArtinGaloisEqPred1668 → IsPolynomialRingsEqPred600 → ArtinGaloisNs1540 → PolynomialRingsLinearNs

def IsFinrankSubmoduleExistsPred2 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (W : Submodule Ω F) (U : Submodule L (∀ i, S.K i)), AbelianHeightsNs22 b (coreArithmeticDef_744 V.v) W →
  Module.Finite L U → (∀ a ∈ W, (∀ i, V.v i a ≤ 1) → (fun i => V.red i a) ∈ U) → finrank Ω W ≤ finrank L U ∧
    (finrank L U ≤ finrank Ω W → ∀ y ∈ U, ∃ a ∈ W, ∀ i, V.v i a ≤ 1 ∧ V.red i a = y i)

def IsArtinGaloisEqPred6 : Prop := IsArtinGaloisEqPred1668 → IsFinrankSubmoduleExistsPred2

def SubmoduleStruct40 : Prop :=
  ∀ (L : Type) [Field L] (S : MatrixLinearNs2202 L) (y : ∀ i, S.K i) (B : Finset S.CoreArithmeticNs3758) (π : S.CoreArithmeticNs3758 → S.CoreArithmeticNs3758),
  (∀ i (l : L), y i ≠ algebraMap L _ l) → (∀ β ∈ B, β.2.suppSumProdDef 0 (y β.1) ∧ (π β).2.suppSumProdDef 0 (y (π β).1) ∧ π β ∉ B) →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ U : Submodule L (∀ i, S.K i), Module.Finite L U ∧
      (∀ q, q ∈ U ↔ (∀ β : S.CoreArithmeticNs3758, β.2.suppSumProdDef (n * min 0 (β.2.nat_deg_exists_lem (y β.1))) (q β.1)) ∧
        ∀ β ∈ B, β.2.val (q β.1) = (π β).2.val (q (π β).1)) ∧
      (finrank L U + B.card + ∑ i, genus L (S.K i) : ℤ) = n * ∑ i, (core_arithmetic_eq_lem_300 L (y i)).artinGaloisDef_748 + S.n

def IsArtinGaloisEqPred2108 : Prop := LinearRecurrenceNs64 → SubmoduleStruct40

def IsSchemesCurvesLePred42 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (B : Finset S.CoreArithmeticNs3758) (π : S.CoreArithmeticNs3758 → S.CoreArithmeticNs3758), IsMatrixIffPred b V.v f →
  (∀ β ∈ B, V.CoreArithmeticNs3992 Ω f β (π β) ∧ π β ∉ B) → ∑ i, genus L (S.K i) + B.card + 1 ≤ genus Ω F + S.n ∧
    (genus Ω F + S.n ≤ ∑ i, genus L (S.K i) + B.card + 1 → ∀ q : ∀ i, S.K i,
      (∀ β, V.MatrixLinearNs2330 f β → β.2.suppSumProdDef 0 (q β.1)) → (∀ β ∈ B, β.2.val (q β.1) = (π β).2.val (q (π β).1)) →
        ∃ a ∈ V.A Ω f, ∀ i, V.red i a = q i)

def IsArtinGaloisEqPred956 : Prop := LinearRecurrenceNs64 → IsArtinGaloisIffPred86 → IsSubmoduleEqPred22 → IsArtinGaloisEqPred1668 → IsPolynomialRingsEqPred600 → IsSumEqPred12 → IsFinrankSubmoduleExistsPred2 → SubmoduleStruct40 → IsSchemesCurvesLePred42

def IsCardSumIffPred : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, V.ArtinGaloisNs3152 b f →
  2 * (genus Ω F + S.n) = 2 * ∑ i, genus L (S.K i) + S.convexMeasureDef_14.card + 2 ∧
  (∀ q : ∀ i, S.K i, (∀ β, V.MatrixLinearNs2330 f β → β.2.suppSumProdDef 0 (q β.1)) →
    (∀ β ∈ S.convexMeasureDef_14, β.2.val (q β.1) = (S.matrix_linear_eq_lem_3368 β).2.val (q (S.matrix_linear_eq_lem_3368 β).1)) → ∃ a ∈ V.A Ω f, ∀ i, V.red i a = q i) ∧
  ∀ β β', V.MatrixLinearNs2330 f β → (V.CoreArithmeticNs3992 Ω f β β' ↔ β' = β ∨ β' = S.matrix_linear_eq_lem_3368 β)

def IsArtinGaloisEqPred80 : Prop := LinearRecurrenceNs64 → IsArtinGaloisEqPred1668 → IsPolynomialRingsEqPred600 → IsSchemesCurvesLePred42 → IsCardSumIffPred

def IsArtinGaloisExistsPred194 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (β : S.CoreArithmeticNs3758) (y : S.K β.1), V.ArtinGaloisNs3152 b f → V.MatrixLinearNs2330 f β → β.2.suppSumProdDef 0 y →
  ∃ s ∈ V.A Ω f, ∃ a ∈ V.A Ω f, V.ev β s = 1 ∧ (∀ i, i ≠ β.1 → i ≠ (S.matrix_linear_eq_lem_3368 β).1 → V.v i s < 1) ∧
    V.red β.1 a = y * V.red β.1 s ∧ (β ∈ S.convexMeasureDef_14 → V.red (S.matrix_linear_eq_lem_3368 β).1 a = β.2.val y • V.red (S.matrix_linear_eq_lem_3368 β).1 s)

def IsArtinGaloisEqPred634 : Prop := LinearRecurrenceNs64 → IsArtinGaloisEqPred1668 → IsPolynomialRingsEqPred600 → IsCardSumIffPred → IsArtinGaloisExistsPred194

def IsArtinGaloisExistsPred284 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β, V.ArtinGaloisNs3152 b f → V.MatrixLinearNs2330 f β → ∀ a ∈ V.Loc β (V.ConvexMeasureGenNs b f β),
  ∃ s ∈ V.A Ω f, V.ev β s = 1 ∧ s * a ∈ V.A Ω f

def IsArtinGaloisEqPred152 : Prop := LinearRecurrenceNs64 → IsArtinGaloisEqPred1668 → IsPolynomialRingsEqPred600 → IsArtinGaloisExistsPred194 → IsArtinGaloisExistsPred284

def IsConvexMeasureEqPred240 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β, V.ArtinGaloisNs3152 b f → V.MatrixLinearNs2330 f β → V.Germ b β (V.ConvexMeasureGenNs b f β)

def IsCoreArithmeticEqPred1424 : Prop := LinearRecurrenceNs64 → IsArtinGaloisEqPred1668 → IsPolynomialRingsEqPred600 → PolynomialRingsLinearNs → IsCardSumIffPred → IsArtinGaloisExistsPred194 → IsArtinGaloisExistsPred284 → IsConvexMeasureEqPred240

def SumStruct76 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (C : Place k F → Prop) (u : F)
  (n : ℕ) (r : Fin (n + 1) → F), u ≠ 0 → (∀ x, C x → x.suppSumProdDef 0 u ∧ ∀ j, x.suppSumProdDef 0 (r j)) →
  ∑ᶠ (x) (_ : C x), x.nat_deg_exists_lem u = n → ∃ c : Fin (n + 1) → k, c ≠ 0 ∧ ∀ x, C x → x.suppSumProdDef 0 ((∑ j, c j • r j) / u)

def IsArtinGaloisEqPred814 : Prop := LinearRecurrenceNs64 → SumStruct76

def IsArtinGaloisExistsPred134 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ β ∈ S.convexMeasureDef_14, ∀ C, V.Germ b β C → V.Germ b (S.matrix_linear_eq_lem_3368 β) C →
  ∀ a ∈ V.Loc β C, ∀ a' ∈ V.Loc β C, β.2.nat_deg_exists_lem (V.red β.1 a) = 1 → V.v (S.matrix_linear_eq_lem_3368 β).1 a < 1 →
  (S.matrix_linear_eq_lem_3368 β).2.nat_deg_exists_lem (V.red (S.matrix_linear_eq_lem_3368 β).1 a') = 1 → V.v β.1 a' < 1 → ∀ r ∈ V.Loc β C,
    ∃ e : Ω, b e ≤ 1 ∧ ∃ r₁ ∈ V.Loc β C, ∃ r₂ ∈ V.Loc β C, r = algebraMap Ω F e + a * r₁ + a' * r₂

def IsArtinGaloisEqPred2194 : Prop := LinearRecurrenceNs64 → IsArtinGaloisEqPred1668 → SumStruct76 → IsArtinGaloisExistsPred134

def IsArtinGaloisExistsPred30 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ β ∈ S.convexMeasureDef_14, ∀ C t, V.Germ b β C → V.Germ b (S.matrix_linear_eq_lem_3368 β) C →
  V.MatrixLinearReductionNs β (S.matrix_linear_eq_lem_3368 β) C t → ∃ s : ℝ≥0, 0 < s ∧ ∀ a ∈ V.Loc β C, β.2.nat_deg_exists_lem (V.red β.1 a) = 1 → s ≤ V.v (S.matrix_linear_eq_lem_3368 β).1 a

def IsArtinGaloisEqPred532 : Prop := LinearRecurrenceNs64 → IsArtinGaloisEqPred1668 → IsArtinGaloisExistsPred30

def IsArtinGaloisExistsPred362 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ β ∈ S.convexMeasureDef_14, ∀ C t, V.Germ b β C → V.Germ b (S.matrix_linear_eq_lem_3368 β) C →
  V.MatrixLinearReductionNs β (S.matrix_linear_eq_lem_3368 β) C t → ∃ x ∈ V.Loc β C, ∃ y ∈ V.Loc β C, β.2.nat_deg_exists_lem (V.red β.1 x) = 1 ∧
    (S.matrix_linear_eq_lem_3368 β).2.nat_deg_exists_lem (V.red (S.matrix_linear_eq_lem_3368 β).1 y) = 1 ∧ ∃ c, c ≠ 0 ∧ b c < 1 ∧ x * y = algebraMap Ω F c

def IsArtinGaloisEqPred932 : Prop := LinearRecurrenceNs64 → IsArtinGaloisEqPred1668 → IsArtinGaloisExistsPred134 → IsArtinGaloisExistsPred30 → IsArtinGaloisExistsPred362

def IsArtinGaloisExistsPred256 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, V.ArtinGaloisNs3152 b f → ∃ l : L, V.ArtinGaloisNs3152 b (f - IsAbelianHeightsLePred24 Ω l)⁻¹

def IsArtinGaloisEqPred664 : Prop := IsArtinGaloisIffPred → IsArtinGaloisExistsPred256

def IsArtinGaloisExistsPred378 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (w : Valuation F ℝ≥0), V.ArtinGaloisNs3152 b f → (∀ c, w (algebraMap Ω F c) = b c) →
  w f ≤ 1 → ∃ β, V.MatrixLinearNs2330 f β ∧ (w f < 1 → V.ev β f = 0) ∧ ∀ a ∈ V.Loc β (V.ConvexMeasureGenNs b f β), w a ≤ 1

def IsArtinGaloisEqPred702 : Prop := IsArtinGaloisIffPred86 → IsPolynomialRingsEqPred600 → CoreArithmeticNs2600 → IsArtinGaloisExistsPred284 → IsArtinGaloisExistsPred378

def CombinatoricsGraphNs30 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, V.ArtinGaloisNs3152 b f → ∃ sp : Place Ω F → S.CoreArithmeticNs3758,
  (∀ β, V.Germ b β fun x => sp x = β ∨ sp x = S.matrix_linear_eq_lem_3368 β) ∧
  (∀ β ∈ S.convexMeasureDef_14, ∀ x, sp x = β ∨ sp x = S.matrix_linear_eq_lem_3368 β ↔ V.ConvexMeasureGenNs b f β x) ∧
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) →
    ∃ β, ∀ a ∈ V.Loc β fun x => sp x = β ∨ sp x = S.matrix_linear_eq_lem_3368 β, w a ≤ 1

def IsMonoNeZeroPred : Prop := LinearRecurrenceNs64 → IsPolynomialRingsEqPred600 → CoreArithmeticNs2600 → IsArtinGaloisIffPred → IsCardSumIffPred → IsConvexMeasureEqPred240 → IsArtinGaloisExistsPred256 → IsArtinGaloisExistsPred378 → CombinatoricsGraphNs30

def ConvexMeasureNs170 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (X : Frame Ω F), V.ArtinGaloisNs3152 b f →
  (∀ β ∈ S.convexMeasureDef_14, ∃ t, V.MatrixLinearReductionNs β (S.matrix_linear_eq_lem_3368 β) (V.ConvexMeasureGenNs b f β) t) → ∃ sp par, IsModel X b ⟨V, sp, par⟩

def IsArtinGaloisEqPred1268 : Prop := LinearRecurrenceNs64 → IsArtinGaloisIffPred86 → PolynomialRingsNs448 → IsArtinGaloisEqPred1668 → IsSubmoduleNeZeroPred6 → IsCardSumIffPred → IsArtinGaloisExistsPred362 → CombinatoricsGraphNs30 → ConvexMeasureNs170

def ArtinGaloisStruct634 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0), CoreArithmeticCountNs L b →
  ∀ B : Finset Ω, ∃ p, CoreArithmeticStruct260 b B p

def IsArtinGaloisEqPred1334 : Prop := ArtinGaloisStruct634

def IsSumLePred78 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (w : Valuation F ℝ≥0), CoreArithmeticStruct260 b B p → ∀ π₀ ∈ B.offDiag,
  ArtinGaloisNs1820 b w (matrix_linear_eq_lem_10600 x π₀.1 π₀.2) → (∀ π ∈ B.offDiag, w (coreArithmeticDef_40 x p π) ≤ 1) ∧ ArtinGaloisNs1820 b w (∑ π ∈ B.offDiag, coreArithmeticDef_40 x p π)

def IsArtinGaloisEqPred608 : Prop := ArtinGaloisStruct524 → IsArtinGaloisIffPred86 → IsPolyExistsPred10 → IsSumLePred78

def IsSumExistsPred146 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (w : Valuation F ℝ≥0), CoreArithmeticStruct260 b B p →
  (∀ c, x ≠ algebraMap Ω F c) → ArtinGaloisNs1820 b w (∑ π ∈ B.offDiag, coreArithmeticDef_40 x p π) →
    ∃ π ∈ B.offDiag, ArtinGaloisNs1820 b w (matrix_linear_eq_lem_10600 x π.1 π.2)

def IsArtinGaloisEqPred2132 : Prop := IsArtinGaloisIffPred86 → IsSumExistsPred146

def IsSumNePred : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ [MatrixLinearNs232 Ω F] (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (y : Place Ω F), CoreArithmeticStruct260 b B p →
  (∀ c, x ≠ algebraMap Ω F c) → (y.suppSumProdDef 0 (∑ π ∈ B.offDiag, coreArithmeticDef_40 x p π) → ∀ π ∈ B.offDiag, y.suppSumProdDef 0 (coreArithmeticDef_40 x p π)) ∧
    ((y.suppSumProdDef 0 x → y.val x ∈ B) → y.suppSumProdDef 0 (∑ π ∈ B.offDiag, coreArithmeticDef_40 x p π) ∧ b (y.val (∑ π ∈ B.offDiag, coreArithmeticDef_40 x p π)) ≤ 1)

def IsArtinGaloisEqPred574 : Prop := LinearRecurrenceNs64 → IsSumNePred

def IsArtinGaloisMemPred72 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (β : S.CoreArithmeticNs3758), CoreArithmeticStruct260 b B p → ∀ π₀ ∈ B.offDiag,
  V.z β.1 = matrix_linear_eq_lem_10600 x π₀.1 π₀.2 → ¬β.2.suppSumProdDef 0 (S.X β.1).x → ∀ π ∈ B.offDiag, V.MatrixLinearNs2330 (coreArithmeticDef_40 x p π) β

def IsArtinGaloisEqPred958 : Prop := LinearRecurrenceNs64 → IsArtinGaloisEqPred1668 → IsArtinGaloisMemPred72

def IsArtinGaloisIffPred92 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ [MatrixLinearNs232 Ω F] (X : Frame Ω F) (B : Finset Ω), B.offDiag.Nonempty →
  (∀ y : Place Ω F, y.suppSumProdDef 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B) →
    ∃ (S : MatrixLinearNs2202 L) (V : CoreArithmeticNs3360 F S) (f : F), CoreArithmeticNs1792 b V ∧ V.WittSubspaceNs32 b X B f ∧
      ∀ w, (∃ i, V.v i = w) ↔ ∃ π ∈ B.offDiag, ArtinGaloisNs1820 b w (matrix_linear_eq_lem_10600 X.x π.1 π.2)

def IsArtinGaloisEqPred2234 : Prop := LinearRecurrenceNs64 → IsArtinGaloisIffPred86 → IsPolyExistsPred10 → IsInjExistsPred24 → CoreArithmeticNs2216 → IsArtinGaloisEqPred1668 → ArtinGaloisStruct634 →
  IsSumLePred78 → IsSumExistsPred146 → IsSumNePred → IsArtinGaloisMemPred72 → IsArtinGaloisIffPred92

def HeightTransfer : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f, V.WittSubspaceNs32 b X B f → ∀ π ∈ B.offDiag, ∀ β,
  (∀ β', V.CoreArithmeticNs3992 Ω f β β' → (V.PolynomialRingsNs2168 β (matrix_linear_eq_lem_10600 X.x π.1 π.2)⁻¹ → V.PolynomialRingsNs2168 β' (matrix_linear_eq_lem_10600 X.x π.1 π.2)⁻¹) ∧
    ∀ e, b (e - π.1) ≤ b (π.2 - π.1) → V.PolynomialRingsNs2168 β (matrix_linear_eq_lem_10600 X.x e (e + π.2 - π.1)) → V.PolynomialRingsNs2168 β' (matrix_linear_eq_lem_10600 X.x e (e + π.2 - π.1))) ∧
  ∀ y e, V.ConvexMeasureGenNs b f β y → y.suppSumProdDef 0 X.x → y.val X.x = e → e ∈ B → b (e - π.1) ≤ b (π.2 - π.1) →
    V.PolynomialRingsNs2168 β (matrix_linear_eq_lem_10600 X.x e (e + π.2 - π.1))

def IsCoreArithmeticEqPred906 : Prop := LinearRecurrenceNs64 → IsArtinGaloisEqPred1668 → IsPolynomialRingsEqPred600 → HeightTransfer

def IsArtinGaloisExistsPred24 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β, V.WittSubspaceNs32 b X B f → V.MatrixLinearNs2330 f β → ∃ a : Ω,
  (∀ β', V.CoreArithmeticNs3992 Ω f β β' → V.idealIdealDef Ω β' (X.x - algebraMap Ω F a) ≠ 0) ∧
    ∀ y, V.ConvexMeasureGenNs b f β y → y.suppSumProdDef 0 X.x → y.val X.x ∈ B → y.val X.x = a

def IsArtinGaloisEqPred212 : Prop := LinearRecurrenceNs64 → IsArtinGaloisIffPred86 → IsArtinGaloisEqPred1668 → IsPolynomialRingsEqPred600 → HeightTransfer → IsArtinGaloisExistsPred24

def ArtinGaloisStruct266 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (X : Frame k F) (P : Place k F),
  (∀ c : k, X.x ≠ algebraMap k F c) ∧ (P.suppSumProdDef 0 X.x → 0 ≤ X.K P) ∧ ∀ u c : k, u ≠ 0 →
    P.nat_deg_exists_lem (u • X.x + algebraMap k F c) ≠ 0 → X.K P = P.nat_deg_exists_lem (u • X.x + algebraMap k F c) - 1

def IsArtinGaloisEqPred44 : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct266

def IsAbsNeZeroPred80 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β (a : Ω), V.WittSubspaceNs32 b X B f → V.MatrixLinearNs2330 f β →
  (∀ β', V.CoreArithmeticNs3992 Ω f β β' → V.idealIdealDef Ω β' (X.x - algebraMap Ω F a) ≠ 0) →
  (∀ y, V.ConvexMeasureGenNs b f β y → y.suppSumProdDef 0 X.x → y.val X.x ∈ B → y.val X.x = a) →
    (∀ β', V.CoreArithmeticNs3992 Ω f β β' → S.coreArithmeticDef_352 β' = V.idealIdealDef Ω β' (X.x - algebraMap Ω F a) - 1) ∧
    V.up b X f β - V.ideal_prime_eq_zero_lem Ω f β =
      V.absDef Ω f β - {y | V.ConvexMeasureGenNs b f β y ∧ y.nat_deg_exists_lem (X.x - algebraMap Ω F a) ≠ 0}.ncard

def IsArtinGaloisEqPred2256 : Prop := LinearRecurrenceNs64 → IsArtinGaloisEqPred1668 → IsPolynomialRingsEqPred600 → PolynomialRingsLinearNs → ArtinGaloisStruct266 → IsAbsNeZeroPred80

def PrimeSpectrumValStruct20 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β, V.WittSubspaceNs32 b X B f → V.MatrixLinearNs2330 f β →
  V.up b X f β - V.ideal_prime_eq_zero_lem Ω f β ≤ 2 * ((V.absDef Ω f β : ℤ) - 1) ∧
    (2 * ((V.absDef Ω f β : ℤ) - 1) ≤ V.up b X f β - V.ideal_prime_eq_zero_lem Ω f β → V.ArtinGaloisNs2378 b X f β)

def IsAbelianHeightsEqPred346 : Prop := LinearRecurrenceNs64 → IsArtinGaloisEqPred1668 → IsPolynomialRingsEqPred600 → PolynomialRingsLinearNs → IsArtinGaloisExistsPred24 → ArtinGaloisStruct266 → IsAbsNeZeroPred80 → PrimeSpectrumValStruct20

def IsSumExistsPred6 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β₀, V.WittSubspaceNs32 b X B f → V.MatrixLinearNs2330 f β₀ →
  ∃ R : Finset S.CoreArithmeticNs3758, β₀ ∈ R ∧ V.CoreArithmeticNs1634 Ω f R ∧ ∑ β ∈ R, V.up b X f β = 2 * (genus Ω F : ℤ) - 2 ∧
    ∑ β ∈ R, V.ideal_prime_eq_zero_lem Ω f β ≤ ∑ i, (2 * (genus L (S.K i) : ℤ) - 2)

def IsArtinGaloisEqPred1772 : Prop := LinearRecurrenceNs64 → IsPolynomialRingsEqPred600 → CoreArithmeticNs2600 → ArtinGaloisStruct266 → IsSumExistsPred6

def IsSumLePred94 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (R : Finset S.CoreArithmeticNs3758), IsMatrixIffPred b V.v f → V.CoreArithmeticNs1634 Ω f R →
  ∑ i, (genus L (S.K i) : ℤ) + ∑ β ∈ R, ((V.absDef Ω f β : ℤ) - 1) + 1 ≤ genus Ω F + S.n

def IsArtinGaloisEqPred1762 : Prop := IsPolynomialRingsEqPred600 → IsSchemesCurvesLePred42 → IsSumLePred94

def IsSumExistsPred78 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f, V.WittSubspaceNs32 b X B f → (∀ β, V.MatrixLinearNs2330 f β → V.ArtinGaloisNs2378 b X f β) ∧
  ∃ R : Finset S.CoreArithmeticNs3758, V.CoreArithmeticNs1634 Ω f R ∧
    (genus Ω F + S.n : ℤ) ≤ ∑ i, (genus L (S.K i) : ℤ) + ∑ β ∈ R, ((V.absDef Ω f β : ℤ) - 1) + 1

def IsArtinGaloisEqPred1660 : Prop := IsPolynomialRingsEqPred600 → PrimeSpectrumValStruct20 → IsSumExistsPred6 → IsSumLePred94 → IsSumExistsPred78

def IsArtinGaloisExistsPred308 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f, V.WittSubspaceNs32 b X B f →
  ∃ (S' : MatrixLinearNs2202 L) (V' : CoreArithmeticNs3360 F S'), CoreArithmeticNs1792 b V' ∧ V'.ArtinGaloisNs3152 b f ∧ Set.range V'.v = Set.range V.v ∧
    ∀ β ∈ S'.convexMeasureDef_14, ∃ a : Ω, V'.MatrixLinearReductionNs β (S'.matrix_linear_eq_lem_3368 β) (V'.ConvexMeasureGenNs b f β) (X.x - algebraMap Ω F a)

def IsArtinGaloisEqPred828 : Prop := IsPolynomialRingsEqPred600 → IsSumExistsPred78 → IsArtinGaloisExistsPred308

def IsArtinGaloisIffPred70 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ [MatrixLinearNs232 Ω F] (X : Frame Ω F) (B : Finset Ω), B.offDiag.Nonempty →
  (∀ y : Place Ω F, y.suppSumProdDef 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B) → ∃ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S), IsModel X b M ∧
    (∀ w, (∃ i, M.v i = w) ↔ ∃ π ∈ B.offDiag, ArtinGaloisNs1820 b w (matrix_linear_eq_lem_10600 X.x π.1 π.2)) ∧
    ∀ β ∈ S.convexMeasureDef_14, ∃ a : Ω, M.v β.1 (X.x - algebraMap Ω F a) ≠ M.v (S.matrix_linear_eq_lem_3368 β).1 (X.x - algebraMap Ω F a)

def IsArtinGaloisEqPred1384 : Prop := ConvexMeasureNs170 → IsArtinGaloisIffPred92 → IsArtinGaloisExistsPred308 → IsArtinGaloisIffPred70

def IsArtinGaloisEqPred : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ [MatrixLinearNs232 Ω F] (X : Frame Ω F) (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S), IsModel X b M → S.ComplexAnalyticNs122

def IsArtinGaloisEqPred222 : Prop := LinearRecurrenceNs64 → IsArtinGaloisEqPred1668 → IsArtinGaloisEqPred

def IsArtinGaloisExistsPred390 : Prop := IsCoreArithmeticEqPred1124 fun L Ω F _ _ _ _ _ t =>
  ∀ C : AbelianHeightsStateNs L F t, ∃ B : Finset Ω, B.offDiag.Nonempty ∧
  (∀ y : Place Ω F, y.suppSumProdDef 0 C.X.x → C.X.K y ≠ 0 → y.val C.X.x ∈ B) ∧ ∀ γ : Ω ≃ₐ[C.N.1] Ω, ∀ a ∈ B, γ a ∈ B

def IsArtinGaloisEqPred604 : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct266 → IsArtinGaloisExistsPred390

def ArtinGaloisNs2458 : Prop := IsCoreArithmeticEqPred1124 fun L Ω F _ _ _ _ _ t =>
  ∀ (C : AbelianHeightsStateNs L F t) (b : ArtinGaloisDefsNs6 L t) (B : Finset Ω) (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S),
  (∀ γ : Ω ≃ₐ[C.N.1] Ω, ∀ a ∈ B, γ a ∈ B) →
  (∀ w, (∃ i, M.v i = w) ↔ ∃ π ∈ B.offDiag, ArtinGaloisNs1820 b.1 w (matrix_linear_eq_lem_10600 C.X.x π.1 π.2)) → C.WittSubspacePointsNs4 b M

def IsMatrixLinearEqPred1326 : Prop := ArtinGaloisNs2458

def IsArtinGaloisIffPred66 : Prop := IsCoreArithmeticEqPred1124 fun L Ω F _ _ _ _ _ t =>
  ∀ (x : F) (B : Finset Ω),
  WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => ∀ π ∈ B.offDiag, ∀ w, ArtinGaloisNs1820 b.1 w (matrix_linear_eq_lem_10600 x π.1 π.2) ↔ ArtinGaloisNs1820 b.1 w x

def IsArtinGaloisEqPred290 : Prop := DegStruct10 → IsArtinGaloisIffPred86 → ArtinGaloisStruct384 → IsArtinGaloisIffPred66

def IsArtinGaloisNePred14 : Prop := IsCoreArithmeticEqPred1124 fun L Ω F _ _ _ _ _ t =>
  ∀ x a : F, (∀ c, x ≠ algebraMap Ω F c) →
  WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => ∀ w, ArtinGaloisNs1820 b.1 w x → w a ≤ 1

def IsArtinGaloisEqPred1602 : Prop := LinearRecurrenceNs64 → DegStruct10 → ArtinGaloisStruct524 → IsPolyExistsPred10 → ArtinGaloisStruct384 → IsArtinGaloisNePred14

def ArtinGaloisStruct362 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t → ∀ N N' : CoreArithmeticNs172 L t,
  WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => ∀ γ : Ω ≃ₐ[N.1] Ω, b.ConvexMeasureNs1152 γ b → ∀ a ∈ N'.1, γ a = a

def IsArtinGaloisEqPred1406 : Prop := DegStruct10 → ArtinGaloisStruct384 → ArtinGaloisStruct362

def IsArtinGaloisLePred20 : Prop := IsCoreArithmeticEqPred1124 fun L Ω F _ _ _ _ _ t =>
  ∀ C : AbelianHeightsStateNs L F t, WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.ConvexMeasureNs1152 γ b →
  ∀ f, (∀ w, ArtinGaloisNs1820 b.1 w C.X.x → w f ≤ 1) → ∀ w, ArtinGaloisNs1820 b.1 w C.X.x → w (C.ρ γ f - f) < 1

def IsArtinGaloisEqPred1838 : Prop := LinearRecurrenceNs64 → DegStruct10 → ArtinGaloisStruct524 → IsPolyExistsPred10 → IsInjExistsPred24 → IsCoeffLePred18 → ArtinGaloisStruct384 →
  ArtinGaloisStruct266 → IsArtinGaloisNePred14 → ArtinGaloisStruct362 → IsArtinGaloisLePred20

def IsArtinGaloisExistsPred48 : Prop := IsCoreArithmeticEqPred1124 fun L Ω F _ _ _ _ _ t =>
  ∀ C : AbelianHeightsStateNs L F t, WittSubspaceNs266 C.CoreArithmeticNs3170 ∧
  WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => ∃ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S), IsModel C.X b.1 M ∧ ∀ i, ArtinGaloisNs1820 b.1 (M.v i) C.X.x

def IsArtinGaloisEqPred1766 : Prop := DegStruct10 → ArtinGaloisStruct384 → IsArtinGaloisIffPred70 → IsArtinGaloisEqPred → IsArtinGaloisExistsPred390 → IsArtinGaloisIffPred66 → IsArtinGaloisLePred20 →
  IsArtinGaloisExistsPred48

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
