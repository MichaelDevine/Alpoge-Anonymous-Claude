module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart26
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_eq_lem_394 (h : ConvexMeasureReductionNs L) {σ : Type} [Fintype σ] {Γ : σ → Type} {MvpolyPolyStruct30 : ∀ α, towerBound → Γ α} (hI : CombinatoricsGraphNs454 MvpolyPolyStruct30)
    {x x' : σ → h.W.M.F} (hx : ∀ α, ConvexMeasureConeNs2 (MvpolyPolyStruct30 α) (x α) ∧ ConvexMeasureConeNs14 (x α))
    (hx' : ∀ α, ConvexMeasureConeNs2 (MvpolyPolyStruct30 α) (x' α) ∧ ConvexMeasureConeNs14 (x' α)) :
    dist (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ x') = ∑ α, tensorLiouvilleDef_126 (x α) (x' α) ∧
      core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ x' = core_arithmetic_prop_lem_1546 Finset.univ fun α => x α ⊞₂ x' α := by
  haveI : h.W.IsDense := h.artin_galois_eq_lem_1964
  have hcone : ∀ α, ConvexMeasureConeNs22 {y : h.W.M.F | ConvexMeasureConeNs2 (MvpolyPolyStruct30 α) y ∧ ConvexMeasureConeNs14 y} := by
    intro α
    refine ⟨⟨fun g _ => convex_measure_eq_zero_lem_972 g, fun p _ => by simp⟩, ?_, ?_⟩
    · rintro c y ⟨hy, hm⟩
      refine ⟨fun g hg => ?_, h.convex_measure_prop_lem_88.2.2 c y hm⟩
      rw [smul_comm, hy g hg]
    · rintro y ⟨hy, hm⟩ z ⟨hz, hz'⟩
      refine ⟨fun g hg => ?_, h.convex_measure_prop_lem_88.2.1 y z hm hz'⟩
      rw [convex_measure_eq_lem_3814, hy g hg, hz g hg]
  have hN : ∀ α, ∀ y ∈ {y : h.W.M.F | ConvexMeasureConeNs2 (MvpolyPolyStruct30 α) y ∧ ConvexMeasureConeNs14 y}, ConvexMeasureConeNs14 y ∧ ConvexMeasureConeNs2 (MvpolyPolyStruct30 α) y :=
    fun α y hy => ⟨hy.2, hy.1⟩
  have h0 : ConvexMeasureConeNs2 (fun _ : towerBound => ()) (0 : h.W.M.F) := fun g _ => convex_measure_eq_zero_lem_972 g
  obtain ⟨-, hd, hip, prod_prop_lem⟩ := sum_eq_lem_2354 (W := h.W) hI (ConvexMeasureNs72.convex_measure_eq_lem_6748 (Loc.coreArithmeticDef_34 hI.1)) hcone hN hx hx' h0 h0
  simp only [convex_measure_eq_lem_2852, dist_self, convex_measure_eq_zero_lem_128] at hd hip
  exact ⟨by simpa using hd, by simpa using hip, prod_prop_lem⟩

end AnalyticZeroFree.Field.Quantitative
