module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureZmodFilterLe43
public import Proofs.Measure.MeasureZmodFilterLe39
public import Proofs.Measure.MeasureZmodFilterLe22
public import Proofs.Measure.MeasureFilterNnrealLe11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

theorem log_nnreal_le_lem_3 (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, aux_sym_2776 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
      (𝓔.Nonempty → |AuxNs207.aux_sym_1607 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302) ^ 2 -
            ∑ α : AuxStruct196 κ m, integralNnrealFinsetDef sc.n (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α)| ≤ aux_sym_7357.aux_decl_302 sc 6) ∧
        AuxNs207.aux_sym_1607 (AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)) ≤ aux_sym_7357.aux_decl_302 sc 5 ∧
        ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
        (∀ (α : AuxStruct196 κ m) (Q₂ : ℕ) [NeZero Q₂], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ →
          Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.AuxNs3805 sc Q₂ (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α))) →
        ∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc N₁ (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
          Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := N₁)) (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)
            (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (aux_sym_7357.aux_decl_302 sc 5) := by
  obtain ⟨aux_sym_10149, cn, hn⟩ := log_nnreal_le_lem_45 hH
  obtain ⟨aux_sym_2428, cc, hc⟩ := log_nnreal_le_lem_15 hH
  obtain ⟨aux_sym_995, cl, hl⟩ := log_nnreal_le_lem_42 hH
  refine ⟨aux_sym_10149 + aux_sym_2428 + aux_sym_995, cn + cc + cl, ?_⟩
  generalize h_step_29206 : aux_sym_10149 + aux_sym_2428 + aux_sym_995 = C
  generalize h_step_47321 : cn + cc + cl = c
  intro w sc g hE ε Θ r κ m N aux_sym_6804 ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_29691 h_step_33487 Q h_step_17208 h_step_8187 h_step_21208 J
  refine ⟨fun aux_sym_8036 => hn w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega)) 𝓔 aux_sym_8036 hinj aux_sym_2776
      h_step_29691 h_step_33487 Q (fun i => aux_le_lem_4027 sc (Nat.cast_nonneg _) (by omega) (h_step_8187 i)) h_step_21208 J,
    hc w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega)) 𝓔 hinj aux_sym_2776
      h_step_29691 h_step_33487 Q (fun i => aux_le_lem_4027 sc (Nat.cast_nonneg _) (by omega) (h_step_8187 i)) h_step_21208 J, ?_⟩
  intro N₁ h_step_46961 hN₁ hN₁' h_step_51983 ζ hζ
  exact hl w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega)) 𝓔 hinj aux_sym_2776
    h_step_29691 h_step_33487 Q (fun i => aux_le_lem_4027 sc (Nat.cast_nonneg _) (by omega) (h_step_8187 i)) h_step_21208 J N₁ hN₁
    (le_trans (aux_le_lem_1255 sc hS.ε_pos (by omega) (by omega)) hN₁') h_step_51983 ζ hζ

end aux_sym_10207.Filter
