module
public import Proofs.ConvexMeasure.HeightsCoreArithmetic2590Part2
public import Proofs.ConvexMeasure.HeightsLogEventually40Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)
def norm_iff_lem : CoreArithmeticNs226 → S.ConvexMeasureNs1254
  | .fin u => (S.convex_measure_prop_lem_576 u).choose
  | .inf u => (S.convex_measure_eq_lem_1474 u).choose
def IsConvexMeasureExistsPred2 (u : ℕ → ℕ) : S.PolynomialRingsNs1702 → (S.norm_iff_lem (.fin u)).B := (S.convex_measure_prop_lem_576 u).choose_spec.choose
theorem convex_measure_eq_lem_6150 {u} (h : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) : TendstoStruct6 u (S.norm_iff_lem (.fin u)) (S.IsConvexMeasureExistsPred2 u) :=
  ((S.convex_measure_prop_lem_576 u).choose_spec.choose_spec h).2
theorem abs_eq_lem_1398 {u} (h : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R) : TendstoLogAbsStruct u (S.norm_iff_lem (.inf u)) :=
  ((S.convex_measure_eq_lem_1474 u).choose_spec h).2
theorem witt_subspace_eq_of_mvpoly_poly_lem_350 : ∀ {𝔭 : CoreArithmeticNs226}, 𝔭.ConvexMeasureSitesNs2 R → (S.norm_iff_lem 𝔭).CoreArithmeticNs134
  | .fin u, h => ((S.convex_measure_prop_lem_576 u).choose_spec.choose_spec h).1
  | .inf u, h => ((S.convex_measure_eq_lem_1474 u).choose_spec h).1
def u₀ (R : ConvexMeasureNs2052) (i : ℕ) : ℕ := ⌈Real.exp (R.J i)⌉₊
def logDef_82 (a c : ℕ → ℕ) (y z : S.X) : ℝ := (S.norm_iff_lem (.inf (u₀ R))).convexMeasureDef_398 y
  ((S.norm_iff_lem (.inf (u₀ R))).ν ((R.matrix_linear_le_lem_4 fun i => Real.log (c i / a i)).toNNReal • z))
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
