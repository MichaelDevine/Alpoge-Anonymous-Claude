import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureIntegralComplex6
import Proofs.Measure.MeasurePolySubmoduleEq
import Proofs.Measure.MeasurableMeasureIntegralLe13
import Proofs.Measure.MeasurePolyComplex2

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open aux_sym_5167.AuxNs5459.MeasureIntegralNs8 aux_sym_5167.AuxNs5459.MeasurePolyNs3
  aux_sym_5167.AuxNs5459.MeasurableMeasureNs62 aux_sym_5167.AuxNs5459.MeasurePolyNs

namespace aux_sym_5167.AuxNs5459

theorem aux_lem_27934 : auxDef_2397 := by
  intro hL n Ω w h_step_54887 hw
  refine ⟨fun ht => ⟨hw, fun y v hD => ?_⟩, aux_lem_21740 h_step_54887⟩
  rcases eq_or_ne v 0 with rfl | aux_sym_6589
  · simp [Real.circleAverage_const]
  have hS : ∀ ζ ∈ sphere (0 : ℂ) 1, y + ζ • v ∈ Ω := fun ζ hζ =>
    hD ζ (sphere_subset_closedBall hζ)
  have hcont : Continuous fun ζ : ℂ => y + ζ • v := by fun_prop
  have h_step_19353 : UpperSemicontinuousOn (fun ζ : ℂ => w (y + ζ • v)) (sphere 0 1) :=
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
    obtain ⟨h_step_10285, h_step_25967, h_step_48321⟩ := mem_iUnion₂.1 (hcov hζ)
    have hsum : |B h_step_10285| ≤ ∑ ζ ∈ t, |B ζ| :=
      Finset.single_le_sum (f := fun ζ => |B ζ|) (fun _ _ => abs_nonneg _) h_step_25967
    have hle : B h_step_10285 ≤ w (y + ζ • v) := h_step_48321
    linarith [neg_abs_le (B h_step_10285)]
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  obtain ⟨h, hh, hgh, h_step_7283⟩ := complex_continuous_le_lem_2 h_step_19353 hb (δ := δ / 4) (by positivity)
  obtain ⟨P, hP⟩ := poly_complex_lt_of_continuous_lem (h := fun ζ => h ζ + δ / 4) (hh.add continuous_const)
    (δ := δ / 4) (by positivity)
  have hle : w y ≤ (P.eval 0).re := eval_le_of_poly_complex_lem_2 hL h_step_54887 hw ht aux_sym_6589 hD P fun ζ hζ => by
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
  rw [eval_eq_of_poly_complex_lem_6] at hmono
  have aux_sym_1264 : Real.circleAverage (fun ζ => h ζ + δ / 2) 0 1 = Real.circleAverage h 0 1 + δ / 2 := by
    rw [Real.circleAverage_fun_add hh.continuousOn.circleIntegrable'
      continuous_const.continuousOn.circleIntegrable', Real.circleAverage_const]
  linarith

end aux_sym_5167.AuxNs5459
