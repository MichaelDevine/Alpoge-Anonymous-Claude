module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphLtPart2
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticEqPart6
import Proofs.CoreArithmetic.ConvexMeasureRealNs2CoreArithmeticEq
import Proofs.ConvexMeasure.ConvexMeasureRealNs2RealIntegrableEq102Part2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open MeasureTheory
variable {r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)} {σ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ]

theorem integrable_exp_integral_eq_lem_4 (h : CombinatoricsGraphNs402 r) {ρ : CoreArithmeticNs1212 r} (m : CombinatoricsGraphStruct40 ρ) {I : Finset matrixDef_658}
    (A : MatrixStruct58 r I) (s : WittSubspaceNs1120 matrixDef_658 σ κ) (hs : s.CoreArithmeticModelNs (CombinatoricsGraphNs406 I)) {a : ℝ} (ha : 0 < a) :
    IntegrableOn
      (fun β => Real.exp (a * β) * ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 s.v fun i => (m.F (s.x i)).step (β - s.β i)))
      Set.univ ∧
    combinatoricsGraphDef_104 r s a = ∫ β, a * Real.exp (a * β) *
      ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 s.v fun i => (m.F (s.x i)).step (β - s.β i)) := by
  obtain ⟨ρ'⟩ := CoreArithmeticNs760.core_arithmetic_eq_lem_7472 A.r
  have hx : ∀ i, CombinatoricsGraphNs406 I (s.x i) := hs.1
  obtain ⟨hi, core_arithmetic_eq_lem_15176⟩ := ConvexMeasureRealNs2.tensor_liouville_eq_lem_180 ρ' (s.v.map (↑)) s.β h hx ha
  simp only [ConvexMeasureRealNs2.core_arithmetic_eq_of_matrix_lem_268 m ρ' s.v hx]
  refine ⟨integrableOn_univ.2 ?_, ?_⟩
  · simpa [← mul_assoc, ha.ne'] using hi.const_mul a⁻¹
  · rw [combinatoricsGraphDef_104, ← A.agree (fun _ : σ => (⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩ : Tag (ConvexMeasureNs406 matrixDef_658)))
      (fun i => ⟨IsCombinatoricsGraphLePred62 (s.x i) a, a * s.β i⟩) _ (fun _ => combinatorics_graph_lt_lem_304 I) fun i => (hx i).IsCombinatoricsGraphLePred62 a]
    exact core_arithmetic_eq_lem_15176

theorem tendsto_log_card_eq_lem (h : CombinatoricsGraphNs402 r) {ρ : CoreArithmeticNs1212 r} (m : CombinatoricsGraphStruct40 ρ) {I : Finset matrixDef_658}
    (A : MatrixStruct58 r I) (s : WittSubspaceNs1120 matrixDef_658 σ κ) (hs : s.CoreArithmeticModelNs (CombinatoricsGraphNs406 I)) :
    Tendsto (fun L : ℕ => (Fintype.card σ : ℝ) *
        (L * (Real.log (combinatoricsGraphDef_104 r s (1 / L)) - Real.log (Fintype.card σ))))
      atTop (𝓝 (convexMeasureDef_412 m.F s)) := by
  set f := fun β => ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 s.v fun i => (m.F (s.x i)).step (β - s.β i)) with hf
  have anti : Antitone f := fun b b' hb => ConvexMeasureNs826.core_arithmetic_le_lem_1328 <| iSup_mono fun i =>
    CoreArithmeticNs170.Sub.abs_le_lem_1920 _ ((m.F _).anti (by linarith))
  have top : ConvexMeasureNs826.matrixLinearDef_900 (⊤ : m.W.N.Sub σ) = Fintype.card σ := by rw [ConvexMeasureNs826.card_eq_lem_38, h.mass_2 m, mul_one]
  have shift (x : m.W.N.F) (t : ℝ) :
      IntegrableOn (fun β => m.W.N.mass_2 - ConvexMeasureNs826.matrixLinearDef_900 (x.step (β - t))) (Set.Iio 0) := by
    have := ((ConvexMeasureRealNs2.integrable_eq_lem_102 x (-t)).integrable_indicator
      measurableSet_Iio).comp_sub_right t
    refine (integrable_indicator_iff measurableSet_Iio).1
      (this.congr (Eventually.of_forall fun β => ?_))
    simp only [Set.indicator, Set.mem_Iio, sub_lt_iff_lt_add, neg_add_cancel]
    split_ifs <;> rfl
  choose e he using hs.2
  have low : IntegrableOn (fun β => (Fintype.card σ : ℝ) - f β) (Set.Iio 0) := by
    refine Integrable.mono'
      (integrable_finsetSum univ fun j _ => shift (m.F (s.x (e j))) (s.β (e j)))
      (measurable_const.sub anti.measurable).aestronglyMeasurable (Eventually.of_forall fun β => ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.2 (top ▸ ConvexMeasureNs826.core_arithmetic_le_lem_1328 le_top)), ← top]
    exact ConvexMeasureRealNs2.sum_le_of_matrix_lem_44 s.v _ e he
  convert ConvexMeasureRealNs2.tendsto_log_lt_of_integrable_measurable_lem anti.measurable (fun β => ConvexMeasureNs826.matrix_le_lem_220 _)
    (fun β => top ▸ ConvexMeasureNs826.core_arithmetic_le_lem_1328 le_top) (fun a ha => (integrable_exp_integral_eq_lem_4 h m A s hs ha).imp_left
      integrableOn_univ.1) low using 2
  simp only [convexMeasureDef_412, Finite.of_fintype, dite_true, hf]
  congr!

end PlacedTensorLiouville.LiouvilleMeasureExtraction
