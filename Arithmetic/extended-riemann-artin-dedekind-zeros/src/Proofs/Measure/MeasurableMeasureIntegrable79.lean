module

public import Proofs.Measure.MeasurableMeasureIntegral75

@[expose] public section

open MeasureTheory

open scoped NNReal

noncomputable section

namespace aux_sym_4249.aux_sym_1256

def aux_sym_7321 (p : ℕ) (c μ : ℝ) : ℝ := c * μ / (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋

namespace AuxNs6342

variable {p : ℕ} [hp : Fact p.Prime] {c μ : ℝ}


theorem aux_lt_lem_633 : (1 : ℝ) < p := by
  exact_mod_cast hp.out.one_lt

omit hp in
theorem measurable_lem_28 (c : ℝ) : Measurable (aux_sym_7321 p c) := by
  exact (measurable_const.mul measurable_id).div (measurable_from_top.comp
    (Int.measurable_floor.comp
      ((Real.measurable_log.comp (measurable_const.mul measurable_id)).div_const _)))

theorem log_eq_lem_17 (h : 0 < c * μ) :
    Real.log (aux_sym_7321 p c μ) = Real.log (c * μ) - ⌊Real.logb p (c * μ)⌋ * Real.log p := by
  rw [aux_sym_7321, Real.log_div h.ne' (zpow_pos (by linarith [aux_lt_lem_633 (p := p)]) _).ne',
    Real.log_zpow]

theorem aux_sym_9265 (h : 0 < c * μ) : aux_sym_7321 p c μ ∈ Set.Ico (1 : ℝ) p := by
  have hp1 : (1 : ℝ) < p := aux_lt_lem_633
  have hpos : (0 : ℝ) < (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ := zpow_pos (by linarith) _
  refine ⟨by rw [aux_sym_7321, le_div_iff₀ hpos, one_mul, ← Real.rpow_intCast,
    ← Real.le_logb_iff_rpow_le hp1 h]; exact Int.floor_le _, ?_⟩
  rw [aux_sym_7321, div_lt_iff₀ hpos, mul_comm (p : ℝ), ← Real.rpow_intCast,
    ← Real.rpow_add_one (by linarith), ← Real.logb_lt_iff_lt_rpow hp1 h]
  exact Int.lt_floor_add_one _

theorem aux_sym_10905 (hc : 0 < c) (h : μ ∈ Set.Ico (1 : ℝ) p) :
    aux_sym_7321 p c μ ∈ Set.Ico (1 : ℝ) p := by
  exact aux_sym_9265 (mul_pos hc (lt_of_lt_of_le one_pos h.1))

theorem of_nnreal_lem_260 {γ : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (hc : 0 < c) :
    aux_sym_5666 p (γ ∘ aux_sym_7321 p c) := by
  exact ⟨h.1.comp (measurable_lem_28 c),
    h.2.mono (by rintro _ ⟨μ, hμ, rfl⟩; exact ⟨_, aux_sym_10905 hc hμ, rfl⟩)⟩

theorem eq_zero_of_measure_lem {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : 0 < c) :
    m.map (aux_sym_7321 p c) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
  rw [Measure.map_apply (measurable_lem_28 c) measurableSet_Ico.compl]
  exact measure_mono_null (fun μ hμ h_step_33305 => hμ (aux_sym_10905 hc h_step_33305)) h

theorem aux_sym_75 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨⟨ϱ, h_step_2350⟩, ⟨h_step_25787, h_step_11919⟩⟩ := And.intro hγ.2 hγ'.2
  refine Integrable.of_bound
    ((hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real).aestronglyMeasurable) (ϱ * h_step_25787) ?_
  filter_upwards [show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) by rw [ae_iff]; exact h] with μ hμ
  rw [norm_mul]
  exact mul_le_mul (by simpa using h_step_2350 ⟨μ, hμ, rfl⟩) (by simpa using h_step_11919 ⟨μ, hμ, rfl⟩)
    (norm_nonneg _) ϱ.2

end AuxNs6342

end aux_sym_4249.aux_sym_1256
