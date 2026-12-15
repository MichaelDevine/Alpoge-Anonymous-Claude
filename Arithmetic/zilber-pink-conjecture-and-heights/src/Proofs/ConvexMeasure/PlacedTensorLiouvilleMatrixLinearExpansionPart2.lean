module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart11

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] (Λ : ConvexMeasureNs412 K) {M : ConvexMeasureNs826.{0} K}

def MatrixLinearNs1896.at (𝔟 : MatrixLinearNs1896 M) (Λ : ConvexMeasureNs412 K) (f : ℕ) : OnePoint K → M.Sub Unit :=
  fun s => 𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 (Λ.matrix_linear_exists_of_poly_lem f s))
def MatrixLinearExpansionNs (x : OnePoint K → M.Sub Unit) (f : ℕ) (𝔟 : MatrixLinearNs1896 M) (ε : ℝ) : Prop :=
  𝔟.ConvexMeasureNs128 ∧ ∀ s, ConvexMeasureNs2062.convexMeasureDef_34 (x s) (𝔟.at Λ f s) ≤ ε
def IsConvexMeasureExistsPred124 (x : OnePoint K → M.Sub Unit) : Prop := ∀ ε > 0, ∃ f 𝔟, MatrixLinearExpansionNs Λ x f 𝔟 ε
def ConvexMeasureNs1758 (Λ : ConvexMeasureNs412 K) (M : ConvexMeasureNs826.{0} K) : Type := {x : OnePoint K → M.Sub Unit // IsConvexMeasureExistsPred124 Λ x}

namespace ConvexMeasureNs1758
variable {Λ}
instance : PartialOrder (ConvexMeasureNs1758 Λ M) := Subtype.partialOrder _
@[ext] theorem ext {x y : ConvexMeasureNs1758 Λ M} (h : ∀ s, x.1 s = y.1 s) : x = y :=
  Subtype.ext (funext h)
theorem convex_measure_eq_lem_5444 {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) (f : ℕ) : IsConvexMeasureExistsPred124 Λ (𝔟.at Λ f) :=
  fun _ hε => ⟨f, 𝔟, h, fun s => (ConvexMeasureNs2062.convex_measure_eq_zero_lem_548 _).trans_le hε.le⟩
def gen (Λ : ConvexMeasureNs412 K) (f : ℕ) (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) : ConvexMeasureNs1758 Λ M := ⟨_, convex_measure_eq_lem_5444 h f⟩
def artinGaloisDef_56 (x : ConvexMeasureNs1758 Λ M) : ℝ := ConvexMeasureNs826.matrixLinearDef_900 (x.1 OnePoint.infty)
def matrix_linear_le_lem_12 (x : ConvexMeasureNs1758 Λ M) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), ⨅ (f : ℕ) (𝔟 : MatrixLinearNs1896 M) (_ : MatrixLinearExpansionNs Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.matrix_linear_le_lem_12 / Λ.Q f)
def _root_.PlacedTensorLiouville.ConvexMeasureNs2026.MatrixLinearNs1896.convexMeasureDef_384 (𝔟 : MatrixLinearNs1896 M) (Λ : ConvexMeasureNs412 K) (f : ℕ) (s : OnePoint K) (z : M.F) : ℝ :=
  𝔟.convex_measure_le_lem_46 (matrixDef_26 (Λ.matrix_linear_exists_of_poly_lem f s)) (Λ.Q f • z) / Λ.Q f
end ConvexMeasureNs1758
end ConvexMeasureNs2026
end PlacedTensorLiouville
