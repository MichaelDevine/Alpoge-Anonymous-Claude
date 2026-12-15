module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeEqPred92
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.CoreArithmeticNs2030
open PlacedTensorLiouville Filter Topology

def CoreArithmeticNs924 (A : MatrixLinearNs110) (y : A.M.F) : Prop := ∀ c, y.step c ∈ A.IsAbsExistsPred4

theorem core_arithmetic_eq_lem_10240 {A : MatrixLinearNs110} {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) : CoreArithmeticNs924 A (A.F x) :=
  fun c => ⟨x, c, hx, rfl⟩

theorem CoreArithmeticNs924.convex_measure_eq_lem_126 {A : MatrixLinearNs110} {y : A.M.F} (h : CoreArithmeticNs924 A y) (c : ℝ) :
    CoreArithmeticNs924 A (y.convex_measure_eq_lem_126 c) :=
  fun a => h (a - c)

theorem CoreArithmeticNs924.convex_measure_prop_lem {A : MatrixLinearNs110} {y : A.M.F} (h : CoreArithmeticNs924 A y) (δ θ : ℝ) (hδ : 0 < δ) :
    CoreArithmeticNs924 A (y.convex_measure_prop_lem δ θ hδ) :=
  fun a => h _

theorem CoreArithmeticNs924.convex_measure_le_lem_8 {A : MatrixLinearNs110} {y : A.M.F} (h : CoreArithmeticNs924 A y) (R : ℝ≥0) : CoreArithmeticNs924 A (y.convex_measure_le_lem_8 R) := by
  intro a
  show (if a ≤ -(R : ℝ) then ⊤ else if a ≤ (R : ℝ) then y.step a else ⊥) ∈ A.IsAbsExistsPred4
  split_ifs
  · exact A.convex_measure_mem_lem_316
  · exact h a
  · exact A.convex_measure_mem_lem_250

theorem convex_measure_exists_lem_16 {A : MatrixLinearNs110} (hm : mass_2 (A.M.Sub Unit) = 1) {y : A.M.F} (h : CoreArithmeticNs924 A y) {ε : ℝ}
    (hε : 0 < ε) : ∃ y' : A.M.F, (Set.range y'.step).Finite ∧ CoreArithmeticNs924 A y' ∧ dist y y' < ε := by
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (FilteredRingGrading.tendsto_abs_integral_eq_lem_2 (y.convex_measure_prop_lem (ε / 2) 0 hδ))).2 (ε / 2) hδ).exists
  refine ⟨(y.convex_measure_prop_lem (ε / 2) 0 hδ).convex_measure_le_lem_8 n, FilteredRingGrading.convex_measure_finite_lem_16 y 0 hδ n, (h.convex_measure_prop_lem _ _ _).convex_measure_le_lem_8 _, ?_⟩
  have h1 : dist y (y.convex_measure_prop_lem (ε / 2) 0 hδ) ≤ ε / 2 := by
    simpa [hm] using FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) hδ y
  calc dist y ((y.convex_measure_prop_lem (ε / 2) 0 hδ).convex_measure_le_lem_8 n)
      ≤ dist y (y.convex_measure_prop_lem (ε / 2) 0 hδ) + dist (y.convex_measure_prop_lem (ε / 2) 0 hδ) ((y.convex_measure_prop_lem (ε / 2) 0 hδ).convex_measure_le_lem_8 n) :=
        dist_triangle _ _ _
    _ < ε := by linarith

end AnalyticZeroFree.CoreArithmeticNs2030
