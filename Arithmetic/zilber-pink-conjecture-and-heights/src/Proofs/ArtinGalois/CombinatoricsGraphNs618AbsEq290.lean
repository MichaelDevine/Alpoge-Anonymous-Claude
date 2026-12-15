module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart65
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart26
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq
import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart4
import Proofs.ConvexMeasure.MatrixLinearNs370ResConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)
variable {κ : Type} [Fintype κ] {Γ : κ → Type} {h_eq_hyp_9606 : ∀ k, towerBound → Γ k}

namespace ArtinGaloisNs2466

theorem abs_eq_lem_290 {Γ' : Type} (Z : towerBound → Γ') : ConvexMeasureConeNs22 {x : h.W.M.F | ConvexMeasureConeNs2 Z x ∧ ConvexMeasureConeNs14 x} := by
  refine ⟨⟨Chain2.zmod_eventually_lem_12 Z, ?_⟩, fun c x hx => ⟨ConvexMeasureNs506.convex_measure_eq_lem_7566 hx.1 c, hx.2.smul c⟩,
    fun x hx y hy => ⟨ConvexMeasureNs506.convex_measure_eq_lem_178 hx.1 hy.1, h.toExt.convex_measure_prop_lem_88.2.1 x y hx.2 hy.2⟩⟩
  exact (convex_measure_iff_lem_368 (0 : h.W.M.F)).2 (by simpa using (h.toExt.artin_galois_eq_lem_348 0 0 0 1).2.2.1)

theorem sum_eq_lem_774 (hX : CombinatoricsGraphNs454 h_eq_hyp_9606) {x x' : κ → h.W.M.F} (hx : ∀ k, ConvexMeasureConeNs2 (h_eq_hyp_9606 k) (x k) ∧ ConvexMeasureConeNs14 (x k))
    (hx' : ∀ k, ConvexMeasureConeNs2 (h_eq_hyp_9606 k) (x' k) ∧ ConvexMeasureConeNs14 (x' k)) :
    dist (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ x' = core_arithmetic_prop_lem_1546 Finset.univ fun k => x k ⊞₂ x' k := by
  haveI := h.toExt.artin_galois_eq_lem_1964
  obtain ⟨-, hd, -, hb⟩ := sum_eq_lem_2354 (W := h.W) (Z' := fun _ : towerBound => ()) hX
    (ConvexMeasureNs72.convex_measure_eq_lem_6748 (Loc.coreArithmeticDef_34 hX.1)) (fun k => abs_eq_lem_290 h (h_eq_hyp_9606 k))
    (fun k y hy => ⟨hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (Chain2.zmod_eventually_lem_12 _) (Chain2.zmod_eventually_lem_12 _)
  exact ⟨by simpa using hd, hb⟩

end ArtinGaloisNs2466

open ArtinGaloisNs2466

theorem artin_galois_eq_lem_5700 (hX : CombinatoricsGraphNs454 h_eq_hyp_9606) (a b : κ → h.W.M.F) (ha : ∀ k, ConvexMeasureConeNs2 (h_eq_hyp_9606 k) (a k) ∧ ConvexMeasureConeNs14 (a k))
    (hb : ∀ k, ConvexMeasureConeNs2 (h_eq_hyp_9606 k) (b k) ∧ ConvexMeasureConeNs14 (b k)) :
    core_arithmetic_prop_lem_1546 Finset.univ a ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ b = core_arithmetic_prop_lem_1546 Finset.univ fun k => a k ⊞₂ b k := by
  exact (sum_eq_lem_774 h hX ha hb).2

theorem sum_eq_lem_2044 (hX : CombinatoricsGraphNs454 h_eq_hyp_9606) (x x' : κ → h.W.M.F) (hx : ∀ k, ConvexMeasureConeNs2 (h_eq_hyp_9606 k) (x k) ∧ ConvexMeasureConeNs14 (x k))
    (hx' : ∀ k, ConvexMeasureConeNs2 (h_eq_hyp_9606 k) (x' k) ∧ ConvexMeasureConeNs14 (x' k)) :
    dist (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
  exact (sum_eq_lem_774 h hX hx hx').1

theorem artin_galois_eq_lem_10080 {Δ : κ → Type} {V : ∀ k, towerBound → Δ k} (hV : CombinatoricsGraphNs454 V) (hL : ∀ k, Loc (V k)) :
    core_arithmetic_prop_lem_1546 Finset.univ (fun k => IsMvpolyPolyIdealEqZeroPred12 h.W (V k)) = IsMvpolyPolyIdealEqZeroPred12 h.W (fun ω k => V k ω) := by
  rw [← zmod_exists_lem_20 h.W hV hL]
  simp [coreArithmeticDef_1216]

end AnalyticZeroFree.Field.Quantitative
