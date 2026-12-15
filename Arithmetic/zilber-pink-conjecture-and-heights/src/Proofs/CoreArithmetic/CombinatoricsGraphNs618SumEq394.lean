module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe90
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

theorem sum_eq_lem_394 (A : MatrixLinearNs110) {σ : Type} [Fintype σ] {Γ : σ → Type} {MvpolyPolyStruct30 : ∀ α, towerBound → Γ α} (h : CombinatoricsGraphNs454 MvpolyPolyStruct30)
    {x x' : σ → A.M.F} (hx : ∀ α, ConvexMeasureConeNs2 (MvpolyPolyStruct30 α) (x α) ∧ (x α).integrable_integral_eq_of_tendsto_lem = 0)
    (hx' : ∀ α, ConvexMeasureConeNs2 (MvpolyPolyStruct30 α) (x' α) ∧ (x' α).integrable_integral_eq_of_tendsto_lem = 0) :
    dist (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ x') = ∑ α, tensorLiouvilleDef_126 (x α) (x' α) ∧
      core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ x' = core_arithmetic_prop_lem_1546 Finset.univ fun α => x α ⊞₂ x' α := by
  have hcone : ∀ α, ConvexMeasureConeNs22 {y : A.M.F | ConvexMeasureConeNs2 (MvpolyPolyStruct30 α) y ∧ y.integrable_integral_eq_of_tendsto_lem = 0} := by
    intro α
    refine ⟨⟨fun g _ => convex_measure_eq_zero_lem_972 g, FilteredRingGrading.convex_measure_eq_zero_lem_854⟩, ?_, ?_⟩
    · rintro c y ⟨hy, hm⟩
      refine ⟨fun g hg => ?_, ?_⟩
      · rw [smul_comm, hy g hg]
      · rw [FilteredRingGrading.integral_le_lem_12, hm, mul_zero]
    · rintro y ⟨hy, hm⟩ z ⟨hz, hz'⟩
      refine ⟨fun g hg => ?_, ?_⟩
      · rw [convex_measure_eq_lem_3814, hy g hg, hz g hg]
      · rw [FilteredRingGrading.convex_measure_eq_lem_1062, hm, hz', add_zero]
  have hN : ∀ α, ∀ y ∈ {y : A.M.F | ConvexMeasureConeNs2 (MvpolyPolyStruct30 α) y ∧ y.integrable_integral_eq_of_tendsto_lem = 0}, ConvexMeasureConeNs14 y ∧ ConvexMeasureConeNs2 (MvpolyPolyStruct30 α) y :=
    fun α y hy => ⟨convex_measure_eq_lem_3976 hy.2, hy.1⟩
  have h0 : ConvexMeasureConeNs2 (fun _ : towerBound => ()) (0 : A.M.F) := fun g _ => convex_measure_eq_zero_lem_972 g
  obtain ⟨-, hd, hip, prod_prop_lem⟩ := sum_eq_lem_2354 (W := A.toConvexMeasureNs210) h (ConvexMeasureNs72.convex_measure_eq_lem_6748 (Loc.coreArithmeticDef_34 h.1)) hcone hN hx hx' h0 h0
  simp only [convex_measure_eq_lem_2852, dist_self, convex_measure_eq_zero_lem_128] at hd hip
  exact ⟨by simpa using hd, by simpa using hip, prod_prop_lem⟩

end AnalyticZeroFree
