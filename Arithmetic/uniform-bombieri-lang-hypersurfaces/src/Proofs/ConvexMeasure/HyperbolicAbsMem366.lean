import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs664Euclid6
import Proofs.ConvexMeasure.ConvexMeasureNs1572ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs1040DerivNormLe
import Proofs.ConvexMeasure.ConvexMeasureNs480DiffDerivPart2

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open Arithmetic2.Hyperbolic.ConvexMeasureNs664 Arithmetic2.Hyperbolic.ConvexMeasureNs1572
  Arithmetic2.Hyperbolic.ConvexMeasureNs1040 Arithmetic2.Hyperbolic.ConvexMeasureNs480

namespace Arithmetic2.Hyperbolic

theorem abs_mem_lem_366 : IsCoreArithmeticEqPred494 := by
  intro hL n Ω w h_step_hyp_61992 hw
  refine ⟨fun ht => ⟨hw, fun y v hD => ?_⟩, convex_measure_prop_lem_1150 h_step_hyp_61992⟩
  rcases eq_or_ne v 0 with rfl | core_arithmetic_eq_lem_15176
  · simp [Real.circleAverage_const]
  have hS : ∀ ζ ∈ sphere (0 : ℂ) 1, y + ζ • v ∈ Ω := fun ζ hζ =>
    hD ζ (sphere_subset_closedBall hζ)
  have hcont : Continuous fun ζ : ℂ => y + ζ • v := by fun_prop
  have h_step_hyp_21888 : UpperSemicontinuousOn (fun ζ : ℂ => w (y + ζ • v)) (sphere 0 1) :=
    hw.1.comp (g := fun ζ : ℂ => y + ζ • v) hcont.continuousOn hS
  have hb : ∃ b, ∀ ζ ∈ sphere (0 : ℂ) 1, b ≤ w (y + ζ • v) := by
    have key : ∀ ζ ∈ sphere (0 : ℂ) 1, ∃ b, ∀ᶠ ζ' in 𝓝 ζ, b ≤ w (y + ζ' • v) := by
      intro ζ hζ
      obtain ⟨b, hb⟩ := hw.2 _ (hS ζ hζ)
      exact ⟨b, hcont.continuousAt.eventually hb⟩
    choose! B hB using key
    obtain ⟨t, htS, hcov⟩ := (isCompact_sphere (0 : ℂ) 1).elim_nhds_subcover
      (fun ζ => {ζ' | B ζ ≤ w (y + ζ' • v)}) (fun ζ hζ => hB ζ hζ)
    refine ⟨-∑ ζ ∈ t, |B ζ|, fun ζ hζ => ?_⟩
    obtain ⟨h_step_hyp_11688, h_step_hyp_29398, h_norm_hyp_150⟩ := mem_iUnion₂.1 (hcov hζ)
    have hsum : |B h_step_hyp_11688| ≤ ∑ ζ ∈ t, |B ζ| :=
      Finset.single_le_sum (f := fun ζ => |B ζ|) (fun _ _ => abs_nonneg _) h_step_hyp_29398
    have hle : B h_step_hyp_11688 ≤ w (y + ζ • v) := h_norm_hyp_150
    linarith [neg_abs_le (B h_step_hyp_11688)]
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  obtain ⟨h, hh, hgh, h_sum_hyp_46⟩ := cont_le_lem_20 h_step_hyp_21888 hb (δ := δ / 4) (by positivity)
  obtain ⟨P, hP⟩ := poly_abs_lt_of_cont_lem (h := fun ζ => h ζ + δ / 4) (hh.add continuous_const)
    (δ := δ / 4) (by positivity)
  have hle : w y ≤ (P.eval 0).re := convex_measure_le_of_poly_lem hL h_step_hyp_61992 hw ht core_arithmetic_eq_lem_15176 hD P fun ζ hζ => by
    have h1 := hP ζ hζ
    have h2 := hgh ζ hζ
    rw [abs_lt] at h1
    linarith [h1.1]
  have hPc : Continuous fun ζ => (P.eval ζ).re := Complex.continuous_re.comp P.continuous
  have hmono : Real.circleAverage (fun ζ => (P.eval ζ).re) 0 1 ≤
      Real.circleAverage (fun ζ => h ζ + δ / 2) 0 1 := by
    apply Real.circleAverage_mono hPc.continuousOn.circleIntegrable'
      (hh.add continuous_const).continuousOn.circleIntegrable'
    intro ζ hζ
    have h1 := hP ζ (by simpa using hζ)
    rw [abs_lt] at h1
    show (P.eval ζ).re ≤ h ζ + δ / 2
    linarith [h1.2]
  rw [convex_measure_eq_of_poly_lem] at hmono
  have matrix_linear_le_lem_250 : Real.circleAverage (fun ζ => h ζ + δ / 2) 0 1 = Real.circleAverage h 0 1 + δ / 2 := by
    rw [Real.circleAverage_fun_add hh.continuousOn.circleIntegrable'
      continuous_const.continuousOn.circleIntegrable', Real.circleAverage_const]
  linarith

end Arithmetic2.Hyperbolic
