import Proofs.ConvexMeasure.MatrixLinearNs370IncConvexMeasureNs1988Part2
import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSitesPart3
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1988Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (n C₀ : ℕ)
def _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1472 (j a c : ℕ) : Prop :=
  ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (V : towerBound → ℤ), ArtinGaloisNs1154 s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.matrix_linear_le_lem_4 n C₀ (ex n j)) →
  ∃ y, IsRat d y ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + 1) (s.lam ^ c) ∧
      Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a) ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
variable (n C₀)
variable {n C₀}
def _root_.Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 {s : Sc} (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s)
    (x : ∀ p : PolynomialRingsNs922 C₀ s.J, (towerBound → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, ConvexMeasureNs40 s.J z L → ∃ y, IsRat d y ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + 1) D ∧ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 ε ε y x L
def _root_.Arithmetic2.ConvexMeasureBoxNs.MatrixLinearNs108 (s : Sc) : ℝ :=
  (1 + 3 / √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) * lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)
variable (n C₀)
def _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs136 (C₁ : ℝ) (j a c : ℕ) : Prop :=
  ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (z : ℝ), 10 * s.CoreArithmeticNs2686 n C₀ ≤ z →
  z ≤ C₁ * s.J → Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.G j) z ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a)
      ((Arithmetic2.ConvexMeasureBoxNs.MatrixLinearNs108 s) * j * z + s.lam ^ c)
end PlacedTensorLiouville.MatrixLinearNs370
