module
public import Proofs.ConvexMeasure.TensorLiouvilleNs168ConvexMeasureStruct60

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.TensorLiouvilleNs168
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

def wittSubspaceDef_860 (η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (s : ℕ) : ℝ :=
  ∑ ℓ : Λ, (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun j => f ℓ j + s - m).wt η m 0 (logDef_38 η)

def IsConvexMeasurePropPred32 (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (θ : ℝ≥0) (Hn J h_step_hyp_42744 h_step_hyp_34268 lo U h_step_hyp_60304 h_step_hyp_34208 h_step_hyp_53202 h_step_hyp_5682 combinatoricsGraphDef_198 IsMvpolyPolyTotDegEqZeroPred2 MatrixLinearNs1982 h_step_hyp_25202 h_step_hyp_50756 h_step_hyp_26622 h_step_hyp_18598 : ℝ) : Prop :=
  ∀ (s : ℕ) (e : ℕ → ℕ) (A : ℝ≥0) (D R o ε Uc : ℝ), s < m → 1 ≤ e s →
    Hn * J * 2 ^ e s ≤ (2 : ℝ) ^ e (s + 1) → (∀ α ≤ m, h_step_hyp_42744 ≤ e α ∧ (e α : ℝ) + 1 ≤ h_step_hyp_34268) →
    1 / 2 + 2 * (θ : ℝ) ≤ A → A ≤ 1 → 0 ≤ D → D + h * wittSubspaceDef_860 η m f (s + 1) * Real.log 2 + combinatoricsGraphDef_198 ≤ h_step_hyp_60304 →
    R + IsMvpolyPolyTotDegEqZeroPred2 ≤ h_step_hyp_34208 → 0 ≤ o → o + MatrixLinearNs1982 ≤ h_step_hyp_53202 → 0 ≤ ε → ε ≤ h_step_hyp_5682 → Uc ≤ U →
    h_step_hyp_34268 * Real.log 2 + h_step_hyp_18598 ≤ Uc →
    ∀ st : ConvexMeasureStruct36 w sc h η m f e A D R o ε,
      ∃ st' : ConvexMeasureStruct36 w sc h η m f (IsConvexMeasureLtPred6 e s) (A - 2 * θ)
          (D + A * h * (wittSubspaceDef_860 η m f (s + 1) - wittSubspaceDef_860 η m f s) * Real.log 2 + combinatoricsGraphDef_198) (R + IsMvpolyPolyTotDegEqZeroPred2) (o + MatrixLinearNs1982) (ε + h_step_hyp_25202),
        ∀ δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_692 A (convexMeasureDef_310 m f))) st.y lo Uc δ →
          ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_692 (A - 2 * θ) (convexMeasureDef_310 m f))) st'.y lo (Uc - h_step_hyp_50756) (δ + h_step_hyp_26622)

def IsConvexMeasurePropPred16 (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (h_step_hyp_42744 h_step_hyp_34268 lo U h_step_hyp_60304 h_step_hyp_34208 h_step_hyp_53202 combinatoricsGraphDef_198 IsMvpolyPolyTotDegEqZeroPred2 MatrixLinearNs1982 h_step_hyp_25202 h_step_hyp_50756 h_step_hyp_26622 h_step_hyp_18598 : ℝ) : Prop :=
  ∀ (e₀ : ℕ) (e : ℕ → ℕ) (A : ℝ≥0) (D R o ε Uc : ℝ), (∀ α ≤ m, h_step_hyp_42744 ≤ e α ∧ (e α : ℝ) + 1 ≤ h_step_hyp_34268) →
    h_step_hyp_42744 ≤ e₀ ∧ (e₀ : ℝ) + 1 ≤ h_step_hyp_34268 → A ≤ 1 → 0 ≤ D → D + combinatoricsGraphDef_198 ≤ h_step_hyp_60304 → R + IsMvpolyPolyTotDegEqZeroPred2 ≤ h_step_hyp_34208 → 0 ≤ o → o + MatrixLinearNs1982 ≤ h_step_hyp_53202 →
    Uc ≤ U → h_step_hyp_34268 * Real.log 2 + h_step_hyp_18598 ≤ Uc →
    ∀ st : ConvexMeasureStruct36 w sc h η m f e A D R o ε,
      ∃ st' : ConvexMeasureStruct36 w sc h η m f (Function.update e 0 e₀) A (D + combinatoricsGraphDef_198) (R + IsMvpolyPolyTotDegEqZeroPred2) (o + MatrixLinearNs1982) (ε + h_step_hyp_25202),
        ∀ δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_692 A (convexMeasureDef_310 m f))) st.y lo Uc δ →
          ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_692 A (convexMeasureDef_310 m f))) st'.y lo (Uc - h_step_hyp_50756) (δ + h_step_hyp_26622)

end ArtinDedekindLSeries.TensorLiouvilleNs168
