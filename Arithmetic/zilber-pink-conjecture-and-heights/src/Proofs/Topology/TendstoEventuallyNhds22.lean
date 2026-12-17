module
public import Proofs.Measure.MeasurableMeasureSubgroup3

@[expose] public section

open Filter Topology

namespace aux_sym_4249.AuxNs1028.AuxNs6229
open AuxNs6363
variable {R : AuxNs6363}

theorem tendsto_nhds_lem_197 {f : ℕ → ℝ} {t : ℝ} (h : ∀ i, f i = t * R.J i) :
    Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_filter_lem_9.eventually_gt_atTop 0] with i aux_sym_5952
  rw [h, mul_div_cancel_right₀ _ aux_sym_5952.ne']

theorem tendsto_nhds_of_eventually_lem_20 {f g : ℕ → ℝ} {t C : ℝ} (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (h : ∀ᶠ i in (R.U : Filter ℕ), |f i - g i| ≤ C) : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  have h0 : Tendsto (fun i => (f i - g i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop tendsto_filter_lem_9)
    filter_upwards [h, tendsto_filter_lem_9.eventually_gt_atTop 0] with i hi aux_sym_5952
    rw [Real.norm_eq_abs, abs_div, abs_of_pos aux_sym_5952]
    exact div_le_div_of_nonneg_right hi aux_sym_5952.le
  have hs := hg.add h0
  rw [add_zero] at hs
  exact hs.congr fun i => by ring

theorem eventually_filter_le_of_tendsto_lem_3 {u : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 t)) : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds ht)] with i hi
  by_contra hlt
  rcases (show u i = 0 ∨ u i = 1 by omega) with h0 | h0 <;> simp [h0] at hi

theorem aux_lem_32608 {u v : ℕ → ℕ} (aux_sym_6589 : R.AuxNs408 (aux_sym_2745 v)) (h : ∀ i, u i ≤ v i) : R.AuxNs408 (aux_sym_2745 u) := by
  obtain ⟨C, hC⟩ := aux_sym_6589
  refine ⟨C, hC.mono fun i hi => le_trans ?_ hi⟩
  simpa [aux_sym_2745] using (Nat.cast_le (α := ℝ)).2 (h i)

end aux_sym_4249.AuxNs1028.AuxNs6229
