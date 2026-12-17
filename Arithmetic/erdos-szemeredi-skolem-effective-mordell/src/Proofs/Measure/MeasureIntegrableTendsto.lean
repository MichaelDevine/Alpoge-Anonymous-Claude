module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory Set
namespace aux_sym_4249
variable {g : ℝ → ℝ}

theorem integrable_lem_72 (anti : Antitone g) (int : IntegrableOn g (Ioi 0)) (a : ℝ) :
    IntegrableOn g (Ioi a) := by
  have aux_sym_3679 : IntegrableOn g (Icc a 0) := (anti.antitoneOn _).integrableOn_isCompact isCompact_Icc
  refine (aux_sym_3679.union int).mono_set fun x hx => ?_
  exact (le_or_gt x 0).imp (fun h => ⟨le_of_lt hx, h⟩) id

theorem integrable_lem_66 (anti : Antitone g) (int : IntegrableOn g (Ioi 0)) (s : ℝ) :
    IntegrableOn (fun r => g (r + s)) (Ioi 0) := by
  have := ((measurePreserving_add_right volume s).integrableOn_comp_preimage
    (measurableEmbedding_addRight s)).2 (integrable_lem_72 anti int s)
  rwa [preimage_add_const_Ioi, sub_self] at this

theorem tendsto_nhds_of_integrable_lem_2 (anti : Antitone g) (pos : ∀ r, 0 ≤ g r) (int : IntegrableOn g (Ioi 0)) :
    Tendsto g atTop (𝓝 0) := by
  have lim := tendsto_atTop_ciInf anti ⟨0, forall_mem_range.2 pos⟩
  have h_step_47244 : IntegrableAtFilter g atTop := ⟨_, Ioi_mem_atTop 0, int⟩
  refine h_step_47244.eq_zero_of_tendsto (fun s hs => ?_) lim ▸ lim
  obtain ⟨a, ha⟩ := mem_atTop_sets.1 hs
  exact measure_mono_top (s₁ := Ici a) ha Real.volume_Ici

end aux_sym_4249
