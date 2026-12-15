module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogGaloisLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart59
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeEqLog

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
namespace Chain2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_of_log_lem_10 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G l : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G)
    (h_log_le_hyp_12 : ∀ P ∈ ω.S, Real.log P ≤ S) : IsArtinGaloisLePred144 w ω S G l := by
  intro β e q q' _ _ B err he hq hq' h_step_hyp_62604 hB h_sum_hyp_8 h
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have h' := CombinatoricsGraphNs232.ConvexMeasureNs74.submoduleSubmoduleDef hreg (AnalyticZeroFree.Chain2.prime_eq_of_log_lem_2 hS1 h_log_le_hyp_12 he) (by simp; linarith [hreg.1.1]) hq hq'
    (fun _ => h_step_hyp_62604) hB h_sum_hyp_8 h
  refine convex_measure_prop_of_prime_lem_24 w h' ?_ le_rfl
  have : S ^ 30 ≤ S ^ 45 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith

end Chain2
end AnalyticZeroFree.Field.Quantitative
