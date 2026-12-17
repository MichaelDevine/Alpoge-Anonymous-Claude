module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureZmodFilter34
public import Proofs.Measure.MeasureZmodFilter9
public import Proofs.Measure.MeasureFilterNnrealLe11
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureDistNnreal4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

theorem log_nnreal_le_lem_15 (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, aux_sym_2776 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
      AuxNs207.aux_sym_1607 (AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)) ≤ aux_sym_7357.aux_decl_302 sc 5 := by
  obtain ⟨aux_sym_8737, cs, hs⟩ := AuxNs762.shift hH
  obtain ⟨aux_sym_1951, cm, hm⟩ := AuxNs762.small hH
  refine ⟨aux_sym_8737 + aux_sym_1951, cs + cm, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_29691 h_step_33487 Q _ h_step_8187 h_step_21208 J
  refine hm w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega)) 𝓔 hinj aux_sym_2776
    h_step_29691 h_step_33487 Q (fun i => aux_le_lem_4027 sc (Nat.cast_nonneg _) (by omega) (h_step_8187 i)) h_step_21208 J ?_
  intro N₁ _ hN₁ X D hXD
  have hle := AuxNs207.of_nnreal_lem_453 (hs w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega))
    𝓔 hinj aux_sym_2776 h_step_29691 h_step_33487 Q (fun i => aux_le_lem_4027 sc (Nat.cast_nonneg _) (by omega) (h_step_8187 i)) h_step_21208 J N₁ hN₁) 1
  have h2 := hle.2 X D hXD
  have hD : AuxNs2909 D := hXD.snd
  have h_step_26491 : (AuxNs207.aux_sym_1960 1 (AuxNs207.nnreal_aux 1 id (AuxNs207.aux_sym_256 : AuxStruct302 w (AuxStruct196 κ m → ZMod N₁)))).Y D = 0 := by
    show aux_sym_23 w.A.toAuxStruct53 1 ((AuxNs207.aux_sym_256 : AuxStruct302 w (AuxStruct196 κ m → ZMod N₁)).Y D ⊞₂
      (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => id (D o)) = 0
    rw [one_smul]
    exact AuxNs207.aux_eq_lem_1679 (AuxNs207.aux_sym_256 : AuxStruct302 w (AuxStruct196 κ m → ZMod N₁)) D hD
  rw [h_step_26491, aux_sym_4274, aux_sym_4274] at h2
  exact h2

end aux_sym_10207.Filter
