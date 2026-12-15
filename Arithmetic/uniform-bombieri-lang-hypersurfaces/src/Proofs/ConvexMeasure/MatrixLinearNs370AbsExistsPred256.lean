module

public import Proofs.ConvexMeasure.MatrixLinearNs370AlgClosureLoc6

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370

def IsAbsExistsPred256 (p : ℕ) (c μ : ℝ) : ℝ := c * μ / (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋

namespace ConvexMeasureNs2046
variable {p : ℕ} [hp : Fact p.Prime] {c μ : ℝ}

theorem measurable_lt_lem_8 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

omit hp in
theorem measurable_eq_lem_40 (c : ℝ) : Measurable (IsAbsExistsPred256 p c) := by
  have h : Measurable fun n : ℤ => (p : ℝ) ^ n := measurable_from_top
  have h' : Measurable fun μ : ℝ => ⌊Real.logb p (c * μ)⌋ := by unfold Real.logb; fun_prop
  exact (measurable_const_mul c).div (h.comp h')

theorem log_eq_lem_18 (h : 0 < c * μ) :
    Real.log (IsAbsExistsPred256 p c μ) = Real.log (c * μ) - ⌊Real.logb p (c * μ)⌋ * Real.log p := by
  have := measurable_lt_lem_8 (p := p)
  rw [IsAbsExistsPred256, Real.log_div h.ne' (by positivity), Real.log_zpow]

theorem convex_measure_mem_lem_440 (h : 0 < c * μ) : IsAbsExistsPred256 p c μ ∈ Set.Ico (1 : ℝ) p := by
  have h1 := measurable_lt_lem_8 (p := p)
  have h0 : (0 : ℝ) < p := by positivity
  have lo : (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ ≤ c * μ := by
    rw [← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le h1 h]
    exact Int.floor_le _
  have hi : c * μ < (p : ℝ) ^ (⌊Real.logb p (c * μ)⌋ + 1) := by
    rw [← Real.rpow_intCast, ← Real.logb_lt_iff_lt_rpow h1 h, Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one _
  rw [zpow_add_one₀ h0.ne', mul_comm _ (p : ℝ)] at hi
  exact ⟨(one_le_div (by positivity)).2 lo, (div_lt_iff₀ (by positivity)).2 hi⟩

theorem convex_measure_lt_lem_410 (hc : 0 < c) (h : μ ∈ Set.Ico (1 : ℝ) p) : IsAbsExistsPred256 p c μ ∈ Set.Ico (1 : ℝ) p :=
  convex_measure_mem_lem_440 (mul_pos hc (one_pos.trans_le h.1))

theorem convex_measure_eq_zero_lem_632 {γ : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (hc : 0 < c) : ConvexMeasureNs1140 p (γ ∘ IsAbsExistsPred256 p c) :=
  ⟨h.1.comp (measurable_eq_lem_40 c), h.2.mono (by
    rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨_, convex_measure_lt_lem_410 hc hμ, rfl⟩)⟩

theorem convex_measure_eq_zero_lem_236 {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : 0 < c) :
    m.map (IsAbsExistsPred256 p c) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
  rw [Measure.map_apply (measurable_eq_lem_40 c) measurableSet_Ico.compl]
  exact measure_mono_null (fun μ hμ h' => hμ (convex_measure_lt_lem_410 hc h')) h

theorem integrable_abs_integral_eq_lem {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨measurable_exp_eq_of_cont_lem_2, C, hC⟩ := hγ.mul hγ'
  refine Integrable.of_bound (C := C) (measurable_coe_nnreal_real.comp measurable_exp_eq_of_cont_lem_2).aestronglyMeasurable ?_
  filter_upwards [h] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hC ⟨μ, hμ, rfl⟩

end ConvexMeasureNs2046
end PlacedTensorLiouville.MatrixLinearNs370
