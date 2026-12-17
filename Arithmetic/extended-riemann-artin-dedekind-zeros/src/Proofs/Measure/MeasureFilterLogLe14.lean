module

public import Proofs.Measure.MeasureZmodFilterDefs3
import Proofs.Measure.MeasureMatrixFilterEq6
import Proofs.Measure.MeasureFilterNnrealLe11
import Proofs.Measure.MeasureZmodFilter31
import Proofs.Measure.MeasureFilterLogLe11
import Proofs.Measure.MeasureZmodFilterLe18
import Proofs.Measure.MeasureFilterExpLe6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs969

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem log_nnreal_le_lem_25 : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := N₁)) (aux_sym_2578 (w := w) 𝓔 N ϖ R) (AuxStruct302.aux_sym_8746 (5 * m : ℝ≥0))
        (aux_sym_7357.aux_decl_302 sc 6) := by
  obtain ⟨C₁, c₁, h_step_26491⟩ := nnreal_le_lem_63
  obtain ⟨c₂, hfl⟩ := MeasureZmodNs87.log_nnreal_le_lem_17
  obtain ⟨C₃, c₃, aux_sym_7472⟩ := AuxNs2631.log_nnreal_le_lem_22
  obtain ⟨c₄, h_step_47829⟩ := MeasureZmodNs50.zmod_nnreal_le_lem_3
  obtain ⟨h_step_17870, hfac⟩ := AuxStruct299.nnreal_le_lem_4 (C₁ + 1)
  refine ⟨C₁ + C₃, c₁ + c₂ + c₃ + c₄ + h_step_17870, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 h_step_40194 𝓔 hinj aux_sym_2776 h_step_15686 h_step_33487 R hR1 h_step_2433 N₁ _ hN₁
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith [h_step_40194.aux_sym_1209]
  obtain ⟨h_step_24165, h_step_1806⟩ := hfac _ (by omega) sc g hE ε Θ r κ m N ϖ i₀ kl aux_sym_2565 _ h_step_40194
  have h_step_41210 : Θ ^ c₁ ≤ sc.T := (h_step_40194.mono le_rfl (by omega : c₁ ≤ c₁ + c₂ + c₃ + c₄ + h_step_17870)).fld_748
  have h_step_46246 : (ϖ : ℝ) * Θ ^ C₁ ≤ R := le_trans (le_of_nnreal_lem_144 ϖ h_step_36657 (by omega)) hR1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_step_36657) h_step_41210
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_44170 : (1 : ℝ≥0) ≤ ϖ := by
    have h : (1 : ℝ) ≤ ϖ := le_trans aux_sym_9572 h_step_24165
    exact_mod_cast h
  have hz : ∀ v, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N))) ((R : ℝ) / ϖ) (sc.T)⁻¹ := fun v =>
    aux_sym_7472 _ (by omega) w sc g hE ε Θ r κ m N ϖ i₀ kl aux_sym_2565 _ h_step_40194 (by omega) 𝓔 hinj aux_sym_2776 h_step_15686 h_step_33487 R hR1 v
  have hp := h_step_47829 _ (by omega) w sc g hE ε Θ r κ m N ϖ i₀ kl aux_sym_2565 _ h_step_40194 N₁
  have hle : ∀ v, Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := N₁)) (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N)) (AuxStruct302.aux_sym_8746 (m : ℝ≥0))
      (aux_sym_7357.aux_decl_302 sc 5) := fun v =>
    hfl _ (by omega) w sc g hE ε Θ r κ m N ϖ i₀ kl aux_sym_2565 _ h_step_40194 𝓔 hinj aux_sym_2776 h_step_15686 h_step_33487 N₁ hN₁ v
  have key := h_step_26491 w sc g (hE.mono (by omega)) Θ h_step_40194.aux_sym_1209 h_step_41210 ϖ R h_step_44170 h_step_46246 h_step_2433
    (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := N₁)) (fun v => auxDef_66 (w := w) m v (finsetDef_400 𝓔 N)) (m : ℝ≥0) (aux_sym_7357.aux_decl_302 sc 5) hle
    (aux_sym_4207 sc 5) h_step_24165 (sc.T)⁻¹ (inv_nonneg.mpr aux_sym_4786.le) (by rw [inv_mul_cancel₀ aux_sym_4786.ne']) hz hp
  refine Le.aux_sym_224 key ?_
  push_cast at h_step_1806
  linarith

end aux_sym_10207.Filter.AuxNs969
