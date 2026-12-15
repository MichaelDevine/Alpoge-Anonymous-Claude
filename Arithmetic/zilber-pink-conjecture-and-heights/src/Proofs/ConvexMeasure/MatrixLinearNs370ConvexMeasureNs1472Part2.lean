module
public import Proofs.ConvexMeasure.MatrixLinearNs370IncConvexMeasureNs1988Part3
public import Proofs.ConvexMeasure.ConvexMeasureNs16SitesConvexMeasureSites
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472Part6

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
variable [Arithmetic2.ConvexMeasureNs16.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (n C₀ : ℕ)
def _root_.Arithmetic2.ConvexMeasureNs16.ConvexMeasureNs1472 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureNs16.val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (V : towerBound → ℤ), ArtinGaloisNs1154 s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.matrix_linear_le_lem_4 n C₀ (ex n j)) →
  ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧ ConvexMeasureNs256 𝒮 (s.coreArithmeticDef_1504 a) (s.coreArithmeticDef_1504 a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
variable (n C₀)
def _root_.Arithmetic2.ConvexMeasureNs16.CoreArithmeticNs6 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureNs16.val_eq_lem_8, ∀ 𝒮 : ConvexMeasureNs1988 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ ConvexMeasureNs2124 (s.coreArithmeticDef_1504 a) fun p => ∃ yo, PolynomialRingsNs1658 (𝒮 p).T j (s.coreArithmeticDef_1504 a * s.lam) yo ∧
    ConvexMeasureNs2114 (𝒮 p).T s j (s.coreArithmeticDef_1504 a * s.lam) (s.matrix_linear_le_lem_4 n C₀ (ex n j)) yo ∧
    dist (A.primeDef_126 p.1 y) ((𝒮 p).convexMeasureDef_4 (yo (artinGaloisDef_50 (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1)) l))) ≤ s.coreArithmeticDef_1504 a * s.lam
def _root_.Arithmetic2.ConvexMeasureNs16.CoreArithmeticNs128 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureNs16.val_eq_lem_8, ∀ 𝒮 : ConvexMeasureNs1988 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ ConvexMeasureNs2124 (s.coreArithmeticDef_1504 a) fun p => ∃ yh, CoreArithmeticNs2922 (𝒮 p).T j (s.coreArithmeticDef_1504 a * s.lam) yh ∧
    ∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 (artinGaloisDef_50 (s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.primeDef_126 p.1 y) ((𝒮 p).convexMeasureDef_4 (yh E)) ≤ s.coreArithmeticDef_1504 a * s.lam
def _root_.Arithmetic2.ConvexMeasureNs16.WittSubspaceNs66 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureNs16.val_eq_lem_8, ∀ 𝒮 : ConvexMeasureNs1988 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    ConvexMeasureNs256 𝒮 (s.coreArithmeticDef_1504 a) (s.coreArithmeticDef_1504 a * s.lam) y (fun p => (𝒮 p).T.q j) (core_arithmetic_iff_lem_206 (artinGaloisDef_50 (s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
variable (n C₀)
def _root_.Arithmetic2.ConvexMeasureNs16.ConvexMeasureNs136 (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureNs16.val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (z : ℝ), 10 * s.CoreArithmeticNs2686 n C₀ ≤ z →
  z ≤ C₁ * s.J → IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.G j) z (s.coreArithmeticDef_1504 a) (s.MatrixLinearNs108 * j * z + s.lam ^ c)
end PlacedTensorLiouville.MatrixLinearNs370
