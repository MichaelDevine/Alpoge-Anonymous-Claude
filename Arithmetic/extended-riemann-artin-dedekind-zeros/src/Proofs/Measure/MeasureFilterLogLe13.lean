module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureFilterDistLe22
public import Proofs.Measure.MeasureFilterLogLe10
public import Proofs.Measure.MeasureFilterLogLe9
public import Proofs.Measure.MeasureFilterNnrealLe12
public import Proofs.Measure.MeasureFilterNnrealLe11
public import Proofs.Polynomial.PolyMatrixDet56

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

theorem log_nnreal_le_lem_37 (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 → 0 ≤ aux_sym_2776 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, aux_sym_2776 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
    (∀ (α : AuxStruct196 κ m) (Q₀ : ℕ) [NeZero Q₀], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₀ →
      Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.AuxNs3805 sc Q₀ (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α))) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ X : aux_sym_1797 → aux_sym_8954 𝓔 N, AuxNs2909 X →
      5 * κ * (aux_sym_7106 m : ℝ) * (aux_sym_9676 - ε) - aux_sym_7357.aux_decl_302 sc 6 ≤
        aux_sym_6129 ((aux_sym_2578 (w := w) 𝓔 N ϖ R).Y X) ((aux_sym_5996 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y X) := by
  obtain ⟨Co, co, ho⟩ := log_nnreal_le_lem_11 hH
  obtain ⟨aux_sym_4159, h_step_46098, hw⟩ := log_nnreal_le_lem_23 hH
  obtain ⟨aux_sym_10324, aux_sym_6327, aux_sym_10106⟩ := log_nnreal_le_lem_8 hH
  obtain ⟨cs, hs⟩ := aux_le_lem_389 (aux_sym_10324 + Co) Co
  obtain ⟨aux_sym_1212, ci, hi⟩ := log_nnreal_le_lem_30 hH (co + h_step_46098 + aux_sym_6327)
  refine ⟨Co + aux_sym_4159 + aux_sym_10324 + aux_sym_1212, co + h_step_46098 + aux_sym_6327 + ci + cs, ?_⟩
  generalize h_step_29206 : Co + aux_sym_4159 + aux_sym_10324 + aux_sym_1212 = C
  generalize h_step_47321 : co + h_step_46098 + aux_sym_6327 + ci + cs = c
  intro w sc g hE ε Θ r κ m N aux_sym_6804 ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_29691 h_step_33487 h_step_21995 Q h_step_17208 h_step_8187 h_step_21208 J h_step_51983 R hR1 h_step_2433
    X hX
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith [hS.aux_sym_1209]
  have h_step_45884 := hE.aux_le_lem_4673
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_10953 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) hE.aux_sym_7415.2.2.2.1
  have h_step_49283 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) h_step_10953
  obtain ⟨R', sc', Q', h_step_54612, h_step_17547, h_step_3500, h_step_42058, hω, hT, hG, hn, h_step_43154, h_step_30076, h_step_10495, h_step_36063, ⟨J'⟩, ⟨K⟩, B, hB⟩ :=
    hi w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega)) h_step_51983 aux_sym_2776 h_step_33487
  have hfo : AuxNs3837 ((g.β * sc.T) ^ co) Q' := h_step_43154.mono (pow_le_pow_right₀ h_step_45884 (by omega))
  have hfw : AuxNs3837 ((g.β * sc.T) ^ h_step_46098) Q' := h_step_43154.mono (pow_le_pow_right₀ h_step_45884 (by omega))
  have h_step_14762 : AuxNs3837 ((g.β * sc.T) ^ aux_sym_6327) Q' := h_step_43154.mono (pow_le_pow_right₀ h_step_45884 (by omega))
  obtain ⟨hle, h_step_16964, h_step_13830⟩ := ho w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565
    (hS.mono (by omega) (by omega)) 𝓔 hinj aux_sym_2776 h_step_29691 h_step_33487 R
    (le_trans (le_of_nnreal_lem_144 ϖ h_step_36657 (by omega)) hR1) h_step_2433 R' h_step_17547 h_step_3500 sc' (h_step_42058.mono (by omega)) hω hT hG hn Q'
    hfo h_step_36063 (fun i => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_45884 (by omega)) h_step_21995) (h_step_30076 i)) K
  have hwit := hw w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega)) R'
    h_step_17547 h_step_3500 sc' (h_step_42058.mono (by omega)) hω hT hG hn Q' hfw h_step_36063 K J' B hB
  have h_step_16583 := aux_sym_10106 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega)) 𝓔 hinj
    aux_sym_2776 h_step_29691 h_step_33487 Q (fun i => le_trans (aux_le_lem_10080 sc h_step_21995 (by omega)) (h_step_8187 i)) h_step_21208 J Q'
    (fun i => le_trans (aux_le_lem_10080 sc h_step_21995 (by omega)) (le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) h_step_49283 _) h_step_21995) (h_step_30076 i))) h_step_36063 h_step_14762 J' _ _ _ hle X B hX hB
  have aux_sym_8119 := aux_le_lem_6355 ε κ m hS.ε_pos hS.aux_sym_4997 hS.fld_690 hS.fld_1701
  have aux_sym_4595 := hs sc Θ hS.aux_sym_1209 (le_trans (pow_le_pow_right₀ h_step_36657 (by omega)) hS.fld_748)
  have he0 := aux_sym_4207 sc 5
  have h_step_24773 := aux_sym_4207 sc 6
  have e1 := mul_le_mul_of_nonneg_left h_step_16964 he0
  have e2 := mul_le_mul_of_nonneg_left h_step_13830 he0
  ring_nf at h_step_16583 hwit aux_sym_8119 aux_sym_4595 e1 e2 ⊢
  linarith

end aux_sym_10207.Filter
