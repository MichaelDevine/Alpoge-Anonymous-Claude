module

public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6

@[expose] public section

open MeasureTheory

open scoped NNReal

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370

def IsAbsExistsPred256 (p : ℕ) (c μ : ℝ) : ℝ := c * μ / (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋

namespace ConvexMeasureNs2046

variable {p : ℕ} [hp : Fact p.Prime] {c μ : ℝ}


theorem measurable_lt_lem_8 : (1 : ℝ) < p := by
  exact_mod_cast hp.out.one_lt

omit hp in
theorem measurable_eq_lem_40 (c : ℝ) : Measurable (IsAbsExistsPred256 p c) := by
  exact (measurable_const.mul measurable_id).div (measurable_from_top.comp
    (Int.measurable_floor.comp
      ((Real.measurable_log.comp (measurable_const.mul measurable_id)).div_const _)))

theorem log_eq_lem_18 (h : 0 < c * μ) :
    Real.log (IsAbsExistsPred256 p c μ) = Real.log (c * μ) - ⌊Real.logb p (c * μ)⌋ * Real.log p := by
  rw [IsAbsExistsPred256, Real.log_div h.ne' (zpow_pos (by linarith [measurable_lt_lem_8 (p := p)]) _).ne',
    Real.log_zpow]

theorem convex_measure_mem_lem_440 (h : 0 < c * μ) : IsAbsExistsPred256 p c μ ∈ Set.Ico (1 : ℝ) p := by
  have hp1 : (1 : ℝ) < p := measurable_lt_lem_8
  have hpos : (0 : ℝ) < (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ := zpow_pos (by linarith) _
  refine ⟨by rw [IsAbsExistsPred256, le_div_iff₀ hpos, one_mul, ← Real.rpow_intCast,
    ← Real.le_logb_iff_rpow_le hp1 h]; exact Int.floor_le _, ?_⟩
  rw [IsAbsExistsPred256, div_lt_iff₀ hpos, mul_comm (p : ℝ), ← Real.rpow_intCast,
    ← Real.rpow_add_one (by linarith), ← Real.logb_lt_iff_lt_rpow hp1 h]
  exact Int.lt_floor_add_one _

theorem convex_measure_lt_lem_410 (hc : 0 < c) (h : μ ∈ Set.Ico (1 : ℝ) p) :
    IsAbsExistsPred256 p c μ ∈ Set.Ico (1 : ℝ) p := by
  exact convex_measure_mem_lem_440 (mul_pos hc (lt_of_lt_of_le one_pos h.1))

theorem convex_measure_eq_zero_lem_632 {γ : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (hc : 0 < c) :
    ConvexMeasureNs1140 p (γ ∘ IsAbsExistsPred256 p c) := by
  exact ⟨h.1.comp (measurable_eq_lem_40 c),
    h.2.mono (by rintro _ ⟨μ, hμ, rfl⟩; exact ⟨_, convex_measure_lt_lem_410 hc hμ, rfl⟩)⟩

theorem convex_measure_eq_zero_lem_236 {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : 0 < c) :
    m.map (IsAbsExistsPred256 p c) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
  rw [Measure.map_apply (measurable_eq_lem_40 c) measurableSet_Ico.compl]
  exact measure_mono_null (fun μ hμ h_step_hyp_37714 => hμ (convex_measure_lt_lem_410 hc h_step_hyp_37714)) h

theorem integrable_abs_integral_eq_lem {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨⟨ϱ, h_lt_hyp_82⟩, ⟨h_step_hyp_29182, h_le_hyp_3258⟩⟩ := And.intro hγ.2 hγ'.2
  refine Integrable.of_bound
    ((hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real).aestronglyMeasurable) (ϱ * h_step_hyp_29182) ?_
  filter_upwards [show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) by rw [ae_iff]; exact h] with μ hμ
  rw [norm_mul]
  exact mul_le_mul (by simpa using h_lt_hyp_82 ⟨μ, hμ, rfl⟩) (by simpa using h_le_hyp_3258 ⟨μ, hμ, rfl⟩)
    (norm_nonneg _) ϱ.2

end ConvexMeasureNs2046

end PlacedTensorLiouville.MatrixLinearNs370
