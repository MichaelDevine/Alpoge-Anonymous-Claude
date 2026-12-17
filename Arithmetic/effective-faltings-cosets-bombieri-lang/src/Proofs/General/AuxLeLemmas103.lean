module
public import Proofs.General.Sqrt3
public import Proofs.Prime.PrimeSqrt

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

namespace AuxNs2169

theorem aux_le_lem_8806 (hper : AuxNs6486) (h_step_5316 : auxDef_8196)
    (hdiff : sqrtDef_3) {g j z N : ℕ} (hg : 1 ≤ g) (hz : z = 8 * (g + 1) * (j + 1) + 1)
    (hMN : 128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g ≤ N) (h_step_23624 : 8 * (j + 1) * z.factorial ^ 2 ≤ N) :
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ auxDef_9466 m = g}.ncard : ℝ) / N -
        ({m : ℕ | m < z.factorial ^ 2 ∧ auxDef_7945 z g m}.ncard : ℝ) / (z.factorial ^ 2 : ℕ)| ≤
      1 / (2 * ((j : ℝ) + 1)) := by
  have aux_sym_2439 : 0 < z.factorial ^ 2 := by positivity
  have h_step_7190 : (0 : ℝ) < N := by
    have : 0 < N := lt_of_lt_of_le (by positivity) h_step_23624
    exact_mod_cast this
  have h_step_17831 : 8 * ((j : ℝ) + 1) * ((z.factorial ^ 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast h_step_23624
  have h_step_27280 : (z : ℝ) = 8 * ((g : ℝ) + 1) * ((j : ℝ) + 1) + 1 := by rw [hz]; push_cast; ring
  have hcb := AuxNs4965.aux_le_lem_1814 (g := g) (z := z) (M := 128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1)
    (N := N) (η := 1 / (4 * ((j : ℝ) + 1))) (by positivity)
    (by rw [h_step_27280]; field_simp; nlinarith)
    (by push_cast; field_simp; nlinarith) hMN
  have aux_sym_4289 := hdiff z g N (by omega) hg
  have hpc := hper (auxDef_7945 z g) _ aux_sym_2439 (fun m => h_step_5316 z g m) N
  have h_step_14299 : (0 : ℝ) < ((z.factorial ^ 2 : ℕ) : ℝ) := by exact_mod_cast aux_sym_2439
  generalize ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ auxDef_9466 m = g}.ncard : ℝ) = a at *
  generalize ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ auxDef_7945 z g m}.ncard : ℝ) = b at *
  generalize ({m : ℕ | m < z.factorial ^ 2 ∧ auxDef_7945 z g m}.ncard : ℝ) = c at *
  generalize ((z.factorial ^ 2 : ℕ) : ℝ) = q at *
  have h_step_54553 : 2 * q ≤ 1 / (4 * ((j : ℝ) + 1)) * N := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; nlinarith
  have h_step_25190 : |a - c / q * N| ≤ 1 / (2 * ((j : ℝ) + 1)) * N := by
    calc |a - c / q * N| ≤ |a - b| + |b - c / q * N| := abs_sub_le a b _
      _ ≤ 1 / (4 * ((j : ℝ) + 1)) * N + 1 / (4 * ((j : ℝ) + 1)) * N := by linarith
      _ = 1 / (2 * ((j : ℝ) + 1)) * N := by field_simp; ring
  have e : a / N - c / q = (a - c / q * N) / N := by field_simp
  rw [e, abs_div, abs_of_pos h_step_7190, div_le_iff₀ h_step_7190]
  exact h_step_25190

end AuxNs2169

open AuxNs2169 in
theorem aux_lem_3126 : AuxNs2169 := by
  intro hper h_step_5316 hdiff g hg j N N' hN hN'
  have hM : ∀ {N}, auxDef_7076 g j ≤ N → 128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g ≤ N :=
    fun h => by unfold auxDef_7076 at h; omega
  have hq : ∀ {N}, auxDef_7076 g j ≤ N → 8 * (j + 1) * (8 * (g + 1) * (j + 1) + 1).factorial ^ 2 ≤ N :=
    fun h => by unfold auxDef_7076 at h; omega
  have h1 := aux_le_lem_8806 hper h_step_5316 hdiff hg rfl (hM hN) (hq hN)
  have h2 := aux_le_lem_8806 hper h_step_5316 hdiff hg rfl (hM hN') (hq hN')
  calc _ ≤ _ := abs_sub_le _ _ _
    _ ≤ 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) := by
        rw [abs_sub_comm] at h2; exact add_le_add h1 h2
    _ = 1 / ((j : ℝ) + 1) := by field_simp; ring

end aux_sym_5167.AuxNs3164.AuxNs3439
