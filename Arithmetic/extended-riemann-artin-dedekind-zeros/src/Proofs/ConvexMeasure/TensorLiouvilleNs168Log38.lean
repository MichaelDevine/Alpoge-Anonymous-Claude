module
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.CoreArithmetic.CoreArithmeticNs2200ConvexMeasureNs1330

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.TensorLiouvilleNs168
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

def logDef_38 (η : ℝ) : ℤ := ⌈Real.log 1.8 / η⌉

def ConvexMeasureNs1968 (η : ℝ) {Λ : Type} (f : Λ → ℤ → ℕ) : Prop :=
  ∀ ℓ (k : ℤ), f ℓ k ≠ 0 → 0 ≤ k ∧ Real.exp ((k + 1) * η) ≤ 1.8

def IsExpNeZeroPred6 (c : ℝ) (n : ℕ) (η : ℝ) {Λ : Type} (f : Λ → ℤ → ℕ) : Prop :=
  (∀ ℓ (k : ℤ), 1.4 * (1 - 1 / 400) ≤ Real.exp (k * η) → Real.exp ((k + 1) * η) ≤ 1.4 * (1 + 1 / 400) →
      c * n ≤ f ℓ k) ∧
    ∀ ℓ (k : ℤ), f ℓ k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47

def convexMeasureDef_848 (m : ℕ) {Λ : Type} (f : Λ → ℤ → ℕ) (α : Λ × Fin (m + 1)) : ℤ → ℕ := fun k => f α.1 k + α.2 - m

def convexMeasureDef_310 (m : ℕ) {Λ : Type} (f : Λ → ℤ → ℕ) (α : Λ × Fin (m + 1)) : AbelianHeightsNs136 := AbelianHeightsNs136.IsCoreArithmeticLtPred22 (convexMeasureDef_848 m f α)

def convexMeasureDef_884 (h η : ℝ) (m : ℕ) {Λ : Type} (f : Λ → ℤ → ℕ) (α : Λ × Fin (m + 1)) : ℕ → ℝ → ℝ≥0 :=
  (convexMeasureDef_310 m f α).convex_measure_eq_lem_2594 h η

def convexMeasureDef_632 (m : ℕ) {Λ : Type} (e : ℕ → ℕ) (α : Λ × Fin (m + 1)) : ℕ := 2 ^ e α.2

instance (m : ℕ) {Λ : Type} (e : ℕ → ℕ) (α : Λ × Fin (m + 1)) : NeZero (convexMeasureDef_632 m e α) :=
  ⟨pow_ne_zero _ two_ne_zero⟩

def logCardSumDef_2 (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (E : ℝ) : ℝ :=
  h * ∑ α : Λ × Fin (m + 1), AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) * e α.2 * Real.log 2 +
    h * Fintype.card (Λ × Fin (m + 1)) * E

abbrev ConvexMeasureStruct144 (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (E ρ o ε : ℝ) : Type :=
  AbelianHeightsNs16 w sc h η (convexMeasureDef_310 m f) (convexMeasureDef_632 m e) (logCardSumDef_2 h η m f e E)
    (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)))) o ε

abbrev ConvexMeasureStruct36 (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (A : ℝ≥0) (D R o ε : ℝ) : Type :=
  AbelianHeightsNs16 w sc h η (convexMeasureDef_692 A (convexMeasureDef_310 m f)) (convexMeasureDef_632 m e) D R o ε

def IsConvexMeasurePropPred38 (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (E ρ o ε lo U δ : ℝ) : Prop :=
  ∃ S : ConvexMeasureStruct144 w sc h η m f e E ρ o ε, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_884 h η m f) S.y lo U δ

end ArtinDedekindLSeries.TensorLiouvilleNs168
