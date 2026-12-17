module

public import Proofs.Measure.MeasurableMeasureIntegral5

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256

def aux_sym_7321 (p : ℕ) (c μ : ℝ) : ℝ := c * μ / (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋

namespace AuxNs6342
variable {p : ℕ} [hp : Fact p.Prime] {c μ : ℝ}

theorem aux_lt_lem_633 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

omit hp in
theorem measurable_lem_28 (c : ℝ) : Measurable (aux_sym_7321 p c) := by
  have h : Measurable fun n : ℤ => (p : ℝ) ^ n := measurable_from_top
  have h' : Measurable fun μ : ℝ => ⌊Real.logb p (c * μ)⌋ := by unfold Real.logb; fun_prop
  exact (measurable_const_mul c).div (h.comp h')

theorem log_eq_lem_17 (h : 0 < c * μ) :
    Real.log (aux_sym_7321 p c μ) = Real.log (c * μ) - ⌊Real.logb p (c * μ)⌋ * Real.log p := by
  have := aux_lt_lem_633 (p := p)
  rw [aux_sym_7321, Real.log_div h.ne' (by positivity), Real.log_zpow]

theorem aux_sym_9265 (h : 0 < c * μ) : aux_sym_7321 p c μ ∈ Set.Ico (1 : ℝ) p := by
  have h1 := aux_lt_lem_633 (p := p)
  have h0 : (0 : ℝ) < p := by positivity
  have lo : (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ ≤ c * μ := by
    rw [← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le h1 h]
    exact Int.floor_le _
  have hi : c * μ < (p : ℝ) ^ (⌊Real.logb p (c * μ)⌋ + 1) := by
    rw [← Real.rpow_intCast, ← Real.logb_lt_iff_lt_rpow h1 h, Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one _
  rw [zpow_add_one₀ h0.ne', mul_comm _ (p : ℝ)] at hi
  exact ⟨(one_le_div (by positivity)).2 lo, (div_lt_iff₀ (by positivity)).2 hi⟩

theorem aux_sym_10905 (hc : 0 < c) (h : μ ∈ Set.Ico (1 : ℝ) p) : aux_sym_7321 p c μ ∈ Set.Ico (1 : ℝ) p :=
  aux_sym_9265 (mul_pos hc (one_pos.trans_le h.1))

theorem of_nnreal_lem_260 {γ : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (hc : 0 < c) : aux_sym_5666 p (γ ∘ aux_sym_7321 p c) :=
  ⟨h.1.comp (measurable_lem_28 c), h.2.mono (by
    rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨_, aux_sym_10905 hc hμ, rfl⟩)⟩

theorem eq_zero_of_measure_lem {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : 0 < c) :
    m.map (aux_sym_7321 p c) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
  rw [Measure.map_apply (measurable_lem_28 c) measurableSet_Ico.compl]
  exact measure_mono_null (fun μ hμ h' => hμ (aux_sym_10905 hc h')) h

theorem aux_sym_75 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨aux_sym_8596, C, hC⟩ := hγ.mul hγ'
  refine Integrable.of_bound (C := C) (measurable_coe_nnreal_real.comp aux_sym_8596).aestronglyMeasurable ?_
  filter_upwards [h] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hC ⟨μ, hμ, rfl⟩

end AuxNs6342
end aux_sym_4249.aux_sym_1256
