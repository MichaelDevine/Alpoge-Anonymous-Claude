import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureLePart6
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472
import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSitesPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472Part4
import Proofs.ConvexMeasure.ConvexMeasureNs64LogSumEventuallyPart3
import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureLePart5
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ}
structure _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs30 (d : ConvexMeasureNs62 A) {s : Sc} (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : towerBound → ℤ
  Y : towerBound → ℤ
  val_fld_108 : Loc X
  val_fld_3066 : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  val_fld_1484 : IsRat d y₁ ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + 1) D₁
  val_fld_2850 : IsRat d y₂ ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + 1) D₂
  core_arithmetic_eq_lem_3856 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.PolynomialRingsNs2238 j α) X
  lift₂ : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → convexMeasureDef_312
  E₁ : ∀ p : PolynomialRingsNs922 C₀ s.J, towerBound → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : PolynomialRingsNs922 C₀ s.J, towerBound → ZMod ((p.1 : ℕ) ^ n)
  deriv_norm_eventually_lem : ∀ p, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E₁ p) (E₂ p))
  hat : ∀ p v, ConvexMeasureNs1482 s (mvpolyPolyDef_42 (E₁ p) (E₂ p) (coreArithmeticDef_22 k v)) (convex_measure_eq_lem_1760 (g v) X) ∧ ConvexMeasureNs1482 s (E₂ p) (convex_measure_eq_lem_1760 (g v) Y)
abbrev _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs30.x {s : Sc} {𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs30 d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : PolynomialRingsNs922 C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := convexMeasureDef_462 (𝒮 p).T j α (mvpolyPolyDef_42 (U.E₁ p) (U.E₂ p) (coreArithmeticDef_22 k v)) (U.E₂ p)
variable (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include hA h₀
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
