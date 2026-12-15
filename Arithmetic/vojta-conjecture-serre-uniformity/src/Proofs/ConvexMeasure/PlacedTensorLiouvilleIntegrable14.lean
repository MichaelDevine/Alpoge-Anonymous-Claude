module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory Set
namespace PlacedTensorLiouville
variable {g : ℝ → ℝ}

theorem integrable_prop_lem_14 (anti : Antitone g) (int : IntegrableOn g (Ioi 0)) (a : ℝ) :
    IntegrableOn g (Ioi a) := by
  have sum_ne_zero_of_abs_lem : IntegrableOn g (Icc a 0) := (anti.antitoneOn _).integrableOn_isCompact isCompact_Icc
  refine (sum_ne_zero_of_abs_lem.union int).mono_set fun x hx => ?_
  exact (le_or_gt x 0).imp (fun h => ⟨le_of_lt hx, h⟩) id

theorem integrable_eq_lem_164 (anti : Antitone g) (int : IntegrableOn g (Ioi 0)) (s : ℝ) :
    IntegrableOn (fun r => g (r + s)) (Ioi 0) := by
  have := ((measurePreserving_add_right volume s).integrableOn_comp_preimage
    (measurableEmbedding_addRight s)).2 (integrable_prop_lem_14 anti int s)
  rwa [preimage_add_const_Ioi, sub_self] at this

theorem tendsto_prop_of_integrable_lem (anti : Antitone g) (pos : ∀ r, 0 ≤ g r) (int : IntegrableOn g (Ioi 0)) :
    Tendsto g atTop (𝓝 0) := by
  have lim := tendsto_atTop_ciInf anti ⟨0, forall_mem_range.2 pos⟩
  have h_integrable_hyp_150 : IntegrableAtFilter g atTop := ⟨_, Ioi_mem_atTop 0, int⟩
  refine h_integrable_hyp_150.eq_zero_of_tendsto (fun s hs => ?_) lim ▸ lim
  obtain ⟨a, ha⟩ := mem_atTop_sets.1 hs
  exact measure_mono_top (s₁ := Ici a) ha Real.volume_Ici

end PlacedTensorLiouville
