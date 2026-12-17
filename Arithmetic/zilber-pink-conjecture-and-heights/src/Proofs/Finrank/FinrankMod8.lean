import Mathlib
import Proofs.Matrix.MatrixFinrankSubmoduleDefs4

set_option autoImplicit false

namespace aux_sym_6671.aux_sym_3199

theorem aux_lem_27984 (S : aux_sym_10109) : auxDef_12343 S := by
  intro h_step_5812 hE hC hA D U₀ aux_sym_9291
  obtain ⟨aux_sym_8898, hcs⟩ := h_step_5812 D
  obtain ⟨ce, hce⟩ := hE D
  obtain ⟨cc, hcc⟩ := hC D U₀ aux_sym_9291
  obtain ⟨aux_sym_741, hca⟩ := hA D U₀ aux_sym_9291
  refine ⟨cc + ce + aux_sym_741, fun y hy k η aux_sym_7472 h_step_5250 => ?_⟩
  obtain ⟨⟨𝔢, U, h_step_31253⟩, -, -, h_step_45849⟩ := hcs y aux_sym_7472.1
  obtain ⟨N, hN, h_step_41110⟩ := hcc y hy k η aux_sym_7472 h_step_5250
  obtain ⟨N', hN', hN'le⟩ := hce y k η 𝔢 aux_sym_7472 h_step_5250 h_step_31253.1
  obtain ⟨N'', h_step_48616, h_step_19158⟩ := hca y hy k η aux_sym_7472 h_step_5250 U 𝔢 h_step_31253
  refine ⟨N * N' * N'', (h_step_45849 𝔢 U h_step_31253).2.2 N N' N'' hN hN' h_step_48616, ?_⟩
  have hX : (0 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := h_step_5250.1; positivity
  push_cast
  rw [pow_add, pow_add]
  exact mul_le_mul (mul_le_mul h_step_41110 hN'le (by positivity) (pow_nonneg hX _)) h_step_19158 (by positivity)
    (mul_nonneg (pow_nonneg hX _) (pow_nonneg hX _))

end aux_sym_6671.aux_sym_3199
