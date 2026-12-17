module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureZmodFilterLe27
public import Proofs.Measure.MeasureFilterDist29

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

theorem log_nnreal_le_lem_42 (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, aux_sym_2776 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
    (∀ (α : AuxStruct196 κ m) (Q₂ : ℕ) [NeZero Q₂], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ →
      Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.AuxNs3805 sc Q₂ (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α))) →
    ∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc N₁ (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
      Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := N₁)) (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (aux_sym_7357.aux_decl_302 sc 5) := by
  obtain ⟨C, c, hp⟩ := AuxNs685.zmod_log_le_lem_13 hH
  refine ⟨C, c, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_29691 h_step_33487 Q _ h_step_8187 h_step_21208 J N₁ _ hN₁ hN₁' h_step_51983 ζ hζ
  have hbij : ∀ D : AuxStruct196 κ m → ZMod N₁, Function.Bijective fun x : aux_sym_8954 𝓔 N => zmodFinsetDef_5 x D := by
    intro D
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun y => (y.1, fun α => y.2 α - (((D α).val : ℕ) : ZMod N)), fun x => ?_, fun y => ?_⟩
    · refine Prod.ext rfl (funext fun α => ?_)
      simp [zmodFinsetDef_5, zmodDef_292]
    · refine Prod.ext rfl (funext fun α => ?_)
      simp [zmodFinsetDef_5, zmodDef_292]
  exact AuxNs685.aux_lem_26119 (h_step_36240 := fun x D => zmodFinsetDef_5 x D) hbij (fun _ _ => rfl)
    (hp w sc g hE ε Θ r κ m N ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_29691 h_step_33487 Q h_step_8187 h_step_21208 J N₁ hN₁ hN₁' h_step_51983 ζ hζ)

end aux_sym_10207.Filter
