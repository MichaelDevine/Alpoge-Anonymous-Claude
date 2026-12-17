module
public import Proofs.Measure.MeasureGaloisNumberFieldLe191
public import Proofs.Measure.MeasureGaloisNumberField2
public import Proofs.Measure.MeasureGaloisNumberFieldLe149

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs1752
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs316

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_2987 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r : ℕ) (F : ℕ → AuxNs3964.AuxNs2220 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.AuxNs232 m r F → ∀ h_step_46396 : ℕ, cF ≤ h_step_46396 → ∀ (K : AlgHomStruct3 E m r F h_step_46396) (j : Fin 2)
      (A : aux_sym_1797 → aux_sym_8728 E.w.D E.top), AuxNs2909 A →
      aux_sym_297 (fun ω => E.w.algHomDef_175 1 A ω ≠
        E.w.algHomDef_175 1 (aux_decl_574 (K.g j) fun ω => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M 0) (K.G.aux_sym_7269 0 ω)) ω) ≤ E.sc.τ / 4 →
      aux_sym_10827 m (E.aux_sym_205 (F r)) (E.aux_sym_205 (F r)) - (E.Z ^ k)⁻¹ ≤
        aux_sym_6129 (E.S.aux_sym_27 (finsetDef_332 E.ℛ K.G K.C.aux_sym_8338)) (E.aux_sym_74 (E.aux_sym_205 (F r)) E.top A) := by
  intro k
  obtain ⟨c₁, f₁, h₁⟩ := AuxNs2671.aux_le_lem_3673 hH k
  obtain ⟨c₂, f₂, h₂⟩ := AuxNs2671.aux_le_lem_5521 hH k
  obtain ⟨c₃, f₃, h₃⟩ := AuxNs2671.aux_le_lem_9827 hH k
  refine ⟨max c₁ (max c₂ c₃), max f₁ (max f₂ f₃), ?_⟩
  intro E hE m r F hm h_step_38147 hmn hr h_step_25315 hF h_step_46396 hcF K j A hA hpr
  have e₁ := h₁ E (hE.mono (le_max_left _ _)) m r F hm h_step_38147 hmn hr h_step_25315 hF h_step_46396
    (le_trans (le_max_left _ _) hcF) K j A hA hpr
  have e₂ := h₂ E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m r F hm h_step_38147 hmn hr h_step_25315 hF h_step_46396
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hcF) K j
  have e₃ := h₃ E (hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))) m r F hm h_step_38147 hmn hr h_step_25315 hF h_step_46396
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hcF) K j
  linarith

end aux_sym_10207.AuxNs1752

end
