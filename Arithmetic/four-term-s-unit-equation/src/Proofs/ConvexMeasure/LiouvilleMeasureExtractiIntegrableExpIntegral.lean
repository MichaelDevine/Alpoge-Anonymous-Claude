module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphLt
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticEqPart3
import Proofs.CoreArithmetic.ConvexMeasureRealNs2CoreArithmetic848
import Proofs.ConvexMeasure.ConvexMeasureRealNs2RealIntegrableEq102

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open MeasureTheory
variable {r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)} {σ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ]

theorem integrable_exp_integral_eq_lem_4 (h : CombinatoricsGraphNs402 r) {ρ : CoreArithmeticNs1212 r} (m : CombinatoricsGraphStruct40 ρ) {I : Finset matrixDef_658} (A : MatrixStruct58 r I)
    (s : WittSubspaceNs1120 matrixDef_658 σ κ) (hs : s.CoreArithmeticModelNs (CombinatoricsGraphNs406 I)) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun β => Real.exp (a * β) * ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 s.v fun i => (m.F (s.x i)).step (β - s.β i)))
      Set.univ ∧
    combinatoricsGraphDef_104 r s a = ∫ β, a * Real.exp (a * β) * ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 s.v fun i => (m.F (s.x i)).step (β - s.β i)) := by
  obtain ⟨ρ'⟩ := A.r.core_arithmetic_eq_lem_7472
  obtain ⟨hi, e⟩ := ConvexMeasureRealNs2.tensor_liouville_eq_lem_180 ρ' (s.v.map (↑)) s.β h hs.1 ha
  simp only [ConvexMeasureRealNs2.core_arithmetic_eq_of_matrix_lem_268 m ρ' s.v hs.1]
  refine ⟨integrableOn_univ.2 ((hi.const_mul a⁻¹).congr (.of_forall fun β => ?_)), Eq.trans ?_ e⟩
  · simp only [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  · exact congrArg NNReal.toReal (A.agree _ (fun i => ⟨IsCombinatoricsGraphLePred62 (s.x i) a, a * s.β i⟩) _ (fun _ => combinatorics_graph_lt_lem_304 I)
      fun i => (hs.1 i).IsCombinatoricsGraphLePred62 a).symm

theorem tendsto_log_card_eq_lem (h : CombinatoricsGraphNs402 r) {ρ : CoreArithmeticNs1212 r} (m : CombinatoricsGraphStruct40 ρ) {I : Finset matrixDef_658} (A : MatrixStruct58 r I)
    (s : WittSubspaceNs1120 matrixDef_658 σ κ) (hs : s.CoreArithmeticModelNs (CombinatoricsGraphNs406 I)) :
    Tendsto (fun L : ℕ => (Fintype.card σ : ℝ) * (L * (Real.log (combinatoricsGraphDef_104 r s (1 / L)) - Real.log (Fintype.card σ))))
      atTop (𝓝 (convexMeasureDef_412 m.F s)) := by
  set f := fun β => ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 s.v fun i => (m.F (s.x i)).step (β - s.β i)) with hf
  have deg : convexMeasureDef_412 m.F s = ∫ β, (f β - if β < 0 then (Fintype.card σ : ℝ) else 0) := by
    rw [convexMeasureDef_412, dite_eq_left (Finite.of_fintype σ), Subsingleton.elim (Fintype.ofFinite σ) ‹_›]
  have top : ConvexMeasureNs826.matrixLinearDef_900 (⊤ : m.W.N.Sub σ) = Fintype.card σ := by rw [ConvexMeasureNs826.card_eq_lem_38, h.mass_2 m, mul_one]
  have anti : Antitone f := fun β β' hβ =>
    ConvexMeasureNs826.core_arithmetic_le_lem_1328 (iSup_mono fun i => ConvexMeasureRealNs2.abs_le_lem_1920 _ ((m.F (s.x i)).anti (sub_le_sub_right hβ _)))
  have le : ∀ β, f β ≤ Fintype.card σ := fun β => top ▸ ConvexMeasureNs826.core_arithmetic_le_lem_1328 le_top
  choose e he using hs.2
  rw [deg]
  refine ConvexMeasureRealNs2.tendsto_log_lt_of_integrable_measurable_lem anti.measurable (fun _ => ConvexMeasureNs826.matrix_le_lem_220 _) le
    (fun a ha => (integrable_exp_integral_eq_lem_4 h m A s hs ha).imp_left integrableOn_univ.1) ?_
  have tail : ∀ j, IntegrableOn (fun β => m.W.N.mass_2 - ConvexMeasureNs826.matrixLinearDef_900 ((m.F (s.x (e j))).step (β - s.β (e j))))
      (Set.Iio 0) := fun j => by
    have := (ConvexMeasureRealNs2.integrable_eq_lem_102 (m.F (s.x (e j))) (-s.β (e j))).integrable_indicator measurableSet_Iio
    refine (integrable_indicator_iff measurableSet_Iio).1 ((this.comp_sub_right (s.β (e j))).congr
      (.of_forall fun β => ?_))
    simp only [Set.indicator, Set.mem_Iio, sub_lt_iff_lt_add, neg_add_cancel]
    rfl
  refine (integrable_finsetSum univ fun j _ => tail j).mono' (measurable_const.sub anti.measurable).aestronglyMeasurable
    (.of_forall fun β => ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.2 (le β)), ← top]
  exact ConvexMeasureRealNs2.sum_le_of_matrix_lem_44 s.v _ e he

end PlacedTensorLiouville.LiouvilleMeasureExtraction
