module
public import Proofs.ConvexMeasure.HeightsMeasurableEq70Part2

@[expose] public section

open Filter Topology

namespace PlacedTensorLiouville.Heights.PolynomialRingsNs2108
open ConvexMeasureNs2052
variable {R : ConvexMeasureNs2052}

theorem tendsto_eq_lem_390 {f : ℕ → ℝ} {t : ℝ} (h : ∀ i, f i = t * R.J i) :
    Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i matrix_eq_zero_lem_168
  rw [h, mul_div_cancel_right₀ _ matrix_eq_zero_lem_168.ne']

theorem tendsto_eq_of_abs_lem_14 {f g : ℕ → ℝ} {t C : ℝ} (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (h : ∀ᶠ i in (R.U : Filter ℕ), |f i - g i| ≤ C) : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  have h0 : Tendsto (fun i => (f i - g i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop tendsto_abs_eventually_lem_2)
    filter_upwards [h, tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i hi matrix_eq_zero_lem_168
    rw [Real.norm_eq_abs, abs_div, abs_of_pos matrix_eq_zero_lem_168]
    exact div_le_div_of_nonneg_right hi matrix_eq_zero_lem_168.le
  have hs := hg.add h0
  rw [add_zero] at hs
  exact hs.congr fun i => by ring

theorem convex_measure_eventually_of_tendsto_log_lem {u : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 t)) : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds ht)] with i hi
  by_contra hlt
  rcases (show u i = 0 ∨ u i = 1 by omega) with h0 | h0 <;> simp [h0] at hi

theorem convex_measure_eq_lem_7514 {u v : ℕ → ℕ} (core_arithmetic_eq_lem_15176 : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 v)) (h : ∀ i, u i ≤ v i) : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 u) := by
  obtain ⟨C, hC⟩ := core_arithmetic_eq_lem_15176
  refine ⟨C, hC.mono fun i hi => le_trans ?_ hi⟩
  simpa [IsAbelianHeightsLePred24] using (Nat.cast_le (α := ℝ)).2 (h i)

end PlacedTensorLiouville.Heights.PolynomialRingsNs2108
