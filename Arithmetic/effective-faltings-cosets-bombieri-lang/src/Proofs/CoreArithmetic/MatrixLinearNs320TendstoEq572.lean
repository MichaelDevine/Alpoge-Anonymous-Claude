module
public import Proofs.MatrixLinear.MatrixLinearNs320MatrixLinearNs2472

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320

open Filter Topology

namespace WittSubspaceNs58

theorem tendsto_eq_lem_572 {N₀ m : ℕ} (hm : 0 < m) :
    Tendsto (fun a : ℕ => ((N₀ : ℝ) + a * m)⁻¹) atTop (𝓝 0) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : Tendsto (fun a : ℕ => (a : ℝ) * m) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hm'
  exact (tendsto_atTop_add_const_left _ (N₀ : ℝ) h1).inv_tendsto_atTop

theorem tendsto_eq_lem_210 {N₀ m : ℕ} (hm : 0 < m) :
    Tendsto (fun a : ℕ => (a : ℝ) / (N₀ + a * m)) atTop (𝓝 (1 / m)) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h : Tendsto (fun a : ℕ => 1 / (m : ℝ) - N₀ / m * ((N₀ : ℝ) + a * m)⁻¹) atTop
      (𝓝 (1 / m - N₀ / m * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_eq_lem_572 hm))
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with a ha
  have hD : (N₀ : ℝ) + a * m ≠ 0 := by positivity
  field_simp
  ring

end WittSubspaceNs58

open WittSubspaceNs58 in
theorem tensor_liouville_iff_of_ideal_lem : WittSubspaceNs58 := by
  intro q k m N₀ h S K₁ K₂ hm hineq
  set e : ℕ → ℝ := fun a => ((N₀ : ℝ) + a * m)⁻¹ with he
  set g : ℕ → ℝ := fun a => (a : ℝ) / (N₀ + a * m) with hg
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_eq_lem_572 hm
  have hg0 : Tendsto g atTop (𝓝 (1 / m)) := tendsto_eq_lem_210 hm
  have hL : Tendsto (fun a : ℕ => ((q + 1 : ℝ) + q * k * g a - 2 * q * N₀ * e a) * h) atTop
      (𝓝 (((q + 1 : ℝ) + q * k * (1 / m) - 2 * q * N₀ * 0) * h)) :=
    (((tendsto_const_nhds.add (tendsto_const_nhds.mul hg0)).sub
      (tendsto_const_nhds.mul he0)).mul tendsto_const_nhds)
  have hR : Tendsto (fun a : ℕ => S + q * g a * K₁ + q * N₀ * e a * K₂) atTop
      (𝓝 (S + q * (1 / m) * K₁ + q * N₀ * 0 * K₂)) :=
    ((tendsto_const_nhds.add ((tendsto_const_nhds.mul hg0).mul tendsto_const_nhds)).add
      ((tendsto_const_nhds.mul he0).mul tendsto_const_nhds))
  have hle := le_of_tendsto_of_tendsto hL hR (by
    filter_upwards [eventually_ge_atTop 1] with a ha
    have h' := hineq a ha
    simp only [he, hg]
    convert h' using 2 <;> ring)
  convert hle using 1 <;> ring

end Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320
