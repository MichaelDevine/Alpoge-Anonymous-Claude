module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLeZmod
public import Proofs.CoreArithmetic.CoreArithmeticNs3634ConeCoreArithmeticLePart2
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] (η : CurveReduction p W.M) (s : OnePoint (AlgClosureLoc6 p))

theorem convex_measure_eq_lem_3628 {g : convexMeasureDef_312} (hg : ∀ s', g • η.convex_measure_eq_lem_120 s' = η.convex_measure_eq_lem_120 s') (z : W.M.F) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s (g • z) η = ConvexMeasureNs1422.convex_measure_le_lem_46 s z η := by
  have hη : η.hom (W.act.hom g) (W.prop_fld_1460 g Unit) = η :=
    ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun s' => by rw [ConvexMeasureNs1422.matrix_eq_lem_2718]; exact hg s'
  conv_lhs => rw [← hη]
  exact ConvexMeasureNs1422.convex_measure_eq_lem_1708 η s z (W.act.hom g) (W.prop_fld_1460 g Unit)

theorem cont_integrable_eq_lem_2 : Continuous fun z : W.M.F => ConvexMeasureNs1422.convex_measure_le_lem_46 s z η := by
  refine LipschitzWith.continuous (K := (norm_integral_eq_of_measurable_lem η).toNNReal) (LipschitzWith.of_dist_le_mul fun z z' => ?_)
  have h1 := ConvexMeasureNs1422.matrix_linear_le_lem_2242 η s z z'
  have h2 := ConvexMeasureNs1422.matrix_linear_le_lem_2242 η s z' z
  rw [dist_comm z' z] at h2
  rw [Real.dist_eq, abs_le, Real.coe_toNNReal _ (show (0 : ℝ) ≤ norm_integral_eq_of_measurable_lem η from dist_nonneg)]
  constructor <;> linarith

theorem convex_measure_le_lem_1650 {Δ : Type} {T : towerBound → Δ} {I : Finset CombinatoricsGraphNs16} (hT : DependsOn T (I : Set CombinatoricsGraphNs16)) {u : W.M.F}
    (hu : ConvexMeasureConeNs26 I u) (hinv : ∀ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g T = T → ConvexMeasureNs1422.convex_measure_le_lem_46 s (g • u) η = ConvexMeasureNs1422.convex_measure_le_lem_46 s u η) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s u η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s (absDef_484 T u) η := by
  refine CoreArithmeticNs3634.core_arithmetic_mem_of_disjoint_lem (I₀ := ∅) (Finset.disjoint_empty_right _) hT hu
    (A := {w | ConvexMeasureNs1422.convex_measure_le_lem_46 s u η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s w η}) ⟨isClosed_le continuous_const (cont_integrable_eq_lem_2 η s), ?_, ⟨u, show ConvexMeasureNs1422.convex_measure_le_lem_46 s u η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s u η from le_rfl⟩⟩ ?_
  · intro x hx y hy t ht
    have hx' : ConvexMeasureNs1422.convex_measure_le_lem_46 s u η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s x η := hx
    have hy' : ConvexMeasureNs1422.convex_measure_le_lem_46 s u η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s y η := hy
    refine le_trans ?_ (ConvexMeasureNs1422.matrix_linear_eq_lem_7412 η s x y t ht)
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hx'), mul_nonneg ht.1 (sub_nonneg.2 hy')]
  · intro g J hg _ _
    exact le_of_eq (hinv g hg).symm

end AnalyticZeroFree.Cone
