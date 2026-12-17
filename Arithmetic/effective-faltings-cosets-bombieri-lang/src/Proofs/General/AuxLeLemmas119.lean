module
public import Proofs.Weierstrass.WeierstrassDetPrime

namespace AuxNs3019

private lemma aux_le_lem_3974 (A B : ℤ) : 0 ≤ logDef_64 A B :=
  Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))

private lemma aux_le_lem_1001 {J j₀ g d : ℝ} (aux_sym_5952 : 0 ≤ J) (hJ₀ : J < j₀) (hg : 0 < g)
    (hd : g * (j₀ + 1) ≤ d) : 1 / d * J ≤ 1 / g := by
  have hd₀ : 0 < d := lt_of_lt_of_le (mul_pos hg (by linarith)) hd
  rw [one_div_mul_eq_div, div_le_div_iff₀ hd₀ hg, one_mul]
  calc J * g ≤ (j₀ + 1) * g := mul_le_mul_of_nonneg_right (by linarith) hg.le
    _ = g * (j₀ + 1) := mul_comm _ _
    _ ≤ d := hd

private lemma aux_lt_lem_429 (H : ℕ) : 0 < auxDef_5439 H := by
  unfold auxDef_5439
  positivity

public theorem aux_lem_27606 : auxDef_10699 := by
  intro K h_step_1583 h_step_3341
  obtain ⟨hc, h_step_37040⟩ := h_step_1583
  have hL : (0 : ℝ) < (auxDef_10609 : ℝ) := one_div_pos.mp hc
  have h_step_6363 : auxDef_10609 ≤ auxDef_7795 K := le_max_left _ _
  have h_step_49945 : auxDef_5439 (auxDef_12786 K) * (auxDef_12786 K + 1) ≤ auxDef_7795 K :=
    le_max_right auxDef_10609 (auxDef_1334 K)
  have h_step_25058 : (auxDef_10609 : ℝ) ≤ (auxDef_7795 K : ℝ) := by exact_mod_cast h_step_6363
  have h_step_34043 : (auxDef_5439 (auxDef_12786 K) : ℝ) * ((auxDef_12786 K : ℝ) + 1) ≤
      (auxDef_7795 K : ℝ) := by exact_mod_cast h_step_49945
  have hD : (0 : ℝ) < (auxDef_7795 K : ℝ) := hL.trans_le h_step_25058
  have hg : (0 : ℝ) < (auxDef_5439 (auxDef_12786 K) : ℝ) := by
    exact_mod_cast aux_lt_lem_429 (auxDef_12786 K)
  unfold auxDef_9936
  refine ⟨one_div_pos.mpr hD, fun A B hΔ h_step_23599 P hP ↦ ?_⟩
  have aux_sym_5952 := aux_le_lem_3974 A B
  by_cases h_step_34892 : (auxDef_12786 K : ℝ) ≤ logDef_64 A B
  · calc 1 / (auxDef_7795 K : ℝ) * logDef_64 A B ≤ 1 / (auxDef_10609 : ℝ) * logDef_64 A B :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hL h_step_25058) aux_sym_5952
      _ ≤ filterDef_7 P := h_step_37040 A B hΔ h_step_23599 h_step_34892 P hP
  · rw [not_le] at h_step_34892
    exact (aux_le_lem_1001 aux_sym_5952 h_step_34892 hg h_step_34043).trans
      (h_step_3341 A B hΔ (auxDef_12786 K) h_step_34892.le P hP)

end AuxNs3019
