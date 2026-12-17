module
public import Proofs.Measure.MeasureGaloisNumberField163

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs3323

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_6956 {ω : AuxNs26} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : AuxNs6111 ω n k f β₀ h η) {β : Fin N × Fin k × Fin M} {j : ℕ} {μ : ℝ}
    (hb : aux_sym_9270 (n := k) f h η β j μ ≠ 0) : 2 * μ ≤ 3 * h := by
  obtain ⟨hh, hη, -, -, h_step_3053, hβ₀, -, -⟩ := hw
  unfold aux_sym_9270 aux_sym_2427.aux_sym_3831 aux_sym_2427.aux_decl_583 at hb
  by_cases hμ : 0 < μ
  · rw [if_pos hμ] at hb
    by_cases hj : j < f β.1 (⌈Real.log (μ / h) / η⌉ - 1) - (β.2.1 : ℕ)
    · have hf : f β.1 (⌈Real.log (μ / h) / η⌉ - 1) ≠ 0 := by omega
      obtain ⟨-, hK⟩ := (h_step_3053 β.1).2 _ hf
      have h1 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1 := by
        push_cast
        linarith [Int.le_ceil (Real.log (μ / h) / η)]
      have h2 : Real.log (μ / h) ≤ 1 / 100 := by
        have h3 : Real.log (μ / h) ≤ (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η := by
          rwa [div_le_iff₀ hη] at h1
        linarith
      by_contra hc
      push_neg at hc
      have hq : 0 < μ / h := div_pos hμ hh
      have h4 := Real.one_sub_inv_le_log_of_pos hq
      have h5 : (μ / h)⁻¹ < 2 / 3 := by
        rw [inv_div, div_lt_iff₀ hμ]
        linarith
      linarith
    · rw [if_neg hj] at hb
      exact absurd rfl hb
  · rw [if_neg hμ] at hb
    exact absurd rfl hb

theorem of_nnreal_lem_94 {ω : AuxNs26} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hw : AuxNs6111 ω n k f β₀ h η)
    (c₀ : ℝ≥0) (r : ℕ) (β : Fin N × Fin k × Fin M) (p : ℕ) :
    AuxNs829.AuxNs3837 p (c₀ • auxDef_8707 (n := k) f h η r h β) := by
  intro i j μ _
  simp only [Pi.smul_apply, auxDef_8707, nnrealDef_140, smul_eq_mul]
  by_cases hb : aux_sym_9270 (n := k) f h η β j μ = 0
  · simp [hb]
  · gcongr
    all_goals first
      | (have hμ := aux_le_lem_6956 hw hb
         have hh : 0 < h := hw.1
         rw [sub_nonneg, div_le_one (by positivity)]
         exact hμ)
      | (have hs : (((i.succ : Fin (r + 1)) : ℕ) : ℝ) = ((i : ℕ) : ℝ) + 1 := by simp
         simp only [AuxNs829.aux_sym_7793, Fin.coe_castSucc]
         linarith)

end aux_sym_10207.AuxNs214.AuxNs3323
