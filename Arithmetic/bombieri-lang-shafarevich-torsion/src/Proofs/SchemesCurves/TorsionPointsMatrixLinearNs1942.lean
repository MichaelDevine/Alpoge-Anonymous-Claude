import Proofs.SchemesCurves.TorsionPointsWittSubspaceAt
import Proofs.SchemesCurves.TorsionPointsIntegralExists
import Proofs.MatrixLinear.TorsionPointsMatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace TorsionPoints
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj Module Matrix
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10)

def MatrixLinearNs1942 {K : Ground} (χ : CoreArithmeticNs92 K → CoreArithmeticNs2548) : Prop :=
  ∀ s (N : ℕ+) (ζ : Algebraic2), ζ ^ (N : ℕ) = 1 → s ζ = ζ ^ ((χ s).1 N).val
abbrev IsSchemesCurvesEqPred226 {K : Ground} {A B : AbelianVariety K} {g g' : ℕ} (Φ : MatrixLinearNs718 A g) (Φ' : MatrixLinearNs718 B g') : Prop :=
  Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)

def IsFinrankPrimeValExistsPred : Prop := ConvexMeasureNs106 fun {K} _ A _ => ∀ e g (Φ : MatrixLinearNs718 A g) X Y, Real e Φ → (X + 1) ^ (4 * g ^ 2 + 1) ≤ Y →
  (∀ (B : AbelianVariety K) (Φ' : MatrixLinearNs718 B B.primeSpectrumDef_2), B.primeSpectrumDef_2 = A.primeSpectrumDef_2 → Real e Φ' → MatrixLinearNs62 Φ.L Φ'.L ⊤ X) → WittSubspaceAtPrimeNs Y A
def IsSchemesCurvesEqPred98 : Prop := ConvexMeasureNs106 fun A B => ∀ g g' (Φ : MatrixLinearNs718 A g) (Φ' : MatrixLinearNs718 B g') X, IsSchemesCurvesEqPred226 Φ Φ' →
  (IsSchemesCurvesEqPred226 Φ' Φ → IsSchemesCurvesEqPred226 Φ Φ → IsMatrixLinearExistsPred170 Φ.L Φ'.L X → MvpolyPolyFinrankStruct X A B) ∧ (CoreArithmeticNs3080 X A B → CoreArithmeticNs22 X A B)
def CoreArithmeticNs1060 : Prop := MatrixStruct48 → MatrixStruct118 → IsFinrankCardExistsPred6 → IsFinrankMatrixCardExistsPred
def IsSchemesCurvesExistsPred30 : Prop := ∀ (K : Ground) [NumberField K], ∃ χ, MatrixLinearNs1942 χ ∧
  ∀ (A : AbelianVariety K) e g (Φ : MatrixLinearNs718 A g), Real e Φ → MatrixLinearNs2040 χ Φ.L
def IsSchemesCurvesExistsPred72 : Prop := ConvexMeasureNs106 fun {K} _ A _ => ∀ e g (Φ : MatrixLinearNs718 A g) χ E (u : _ →+ Additive (A.CoreArithmeticNs62 (e.comp (algebraMap K _)))),
  Real e Φ → MatrixLinearNs1942 χ → MatrixLinearNs92 χ Φ.L E → SchemesCurvesStruct122 u → ∃ P, LinearRecurrenceNs4 u.ker P Φ.L.j ∧ OverGround u P E
def PolynomialRingsStruct452 : Prop := ConvexMeasureNs106 fun {K} _ A _ => ∀ e g (Φ : MatrixLinearNs718 A g) Δ, Real e Φ → IsMatrixLinearExistsPred618 Φ.L Δ → ∃ k : AlgClosureLoc10, FiniteDimensional ℚ k ∧
  finrank ℚ k ≤ finrank ℚ K * Δ.index ∧ ∀ s : CoreArithmeticNs92 K, (∀ x, e x ∈ k → s x = x) → s ∈ Δ
def SchemesCurvesStruct260 : Prop := ∀ (F α : Type) [Field F] [Fintype α] [DecidableEq α] (i : F →+* Algebraic2) (G : IsDiffDerivNormLePred F) (t : IsPolynomialRingsExistsPred124 α (PolynomialRingsNs1702 i G))
  U, IsMatrixInjIffPred t → Dual t t U → IsSchemesCurvesExistsPred154 G ℤ → ∀ a ∈ U, ∃ k : ℤ, a = k • 1
def IsSchemesCurvesLePred20 : Prop := ConvexMeasureNs106 fun A _ => ∀ g (Φ : MatrixLinearNs718 A g) M X, g = 1 → 0 < M → M ≤ X → ConvexMeasureCellNs8 Φ.L M → CoreArithmeticNs30 Φ.L X → IsMatrixInjCardExistsPred X A
def IsSchemesCurvesLePred24 : Prop := ∀ R X m, CoreArithmeticNs1418.ContainsSpecialLinear R → (∀ n ≤ R, (X + 1) ^ (n ^ 2 + 1) ≤ tensorPower 1 R X) ∧ X * X ^ 4 ≤ tensorPower 1 R X ∧
  CoreArithmeticNs1418.E 1 R * X * X ≤ tensorPower 2 R X ∧ CoreArithmeticNs1418.E 1 R * X ≤ tensorPower 2 R X ∧
    tensorPower 60 R ((CoreArithmeticNs1418.E 1 R * X * (X * m)) ^ 2) ≤ (CoreArithmeticNs1418.E 1 R * X * X * m + 2) ^ CoreArithmeticNs1418.E 61 R

end TorsionPoints
