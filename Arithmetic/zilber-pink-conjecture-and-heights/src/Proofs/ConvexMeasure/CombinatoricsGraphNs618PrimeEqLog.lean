module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MonoPart3
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
namespace Chain2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem prime_eq_of_log_lem_2 {ω : ConvexMeasureNs10} {S l : ℝ} (hS : 1 ≤ S) (h_log_le_hyp_12 : ∀ P ∈ ω.S, Real.log P ≤ S) {e : ℝ → ℝ≥0}
    (he : ConvexMeasureNs1166 l e) :
    ConvexMeasureShapesNs ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => e (μ / l)) := by
  obtain ⟨hm, h1, -, -⟩ := he
  refine ⟨fun P _ => ⟨fun _ => ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm1 => ?_⟩, fun _ m μ => ?_⟩, ?_⟩
  · unfold convexMeasureDef_644
    dsimp only
    split_ifs
    · exact hm.comp (measurable_id.div_const l)
    · exact measurable_const
  · unfold convexMeasureDef_644
    dsimp only
    split_ifs
    · exact h1 _
    · exact zero_le_one
  · unfold convexMeasureDef_644
    simp
  · unfold convexMeasureDef_644
    dsimp only
    rw [if_neg (by omega)]
  · unfold convexMeasureDef_644
    dsimp only
    split_ifs
    · exact le_trans (by exact_mod_cast h1 _) hS
    · simp only [Pi.zero_apply, NNReal.coe_zero]; linarith
  · exact ⟨by simpa using hS, fun P hP => by simpa using h_log_le_hyp_12 P hP⟩

theorem artin_galois_prop_of_log_lem_10 {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S G l : ℝ} (hreg : ConvexMeasureNs2052 ω S G)
    (h_log_le_hyp_12 : ∀ P ∈ ω.S, Real.log P ≤ S) : IsArtinGaloisLePred144 w ω S G l := by
  intro e q q' _ _ B err he hq hq' h_step_hyp_62604 hB h_sum_hyp_8 h
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have h' := CombinatoricsGraphNs232.ConvexMeasureNs74.submoduleSubmoduleDef hreg (prime_eq_of_log_lem_2 hS1 h_log_le_hyp_12 he) (by simp; linarith [hreg.1]) hq hq' (fun _ => h_step_hyp_62604) hB h_sum_hyp_8 h
  refine convex_measure_prop_of_prime_lem_24 w h' ?_ le_rfl
  have : S ^ 30 ≤ S ^ 45 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith

end Chain2
end AnalyticZeroFree
