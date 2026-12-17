module
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldEq36

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs1842
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_card_le_lem_3 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : aux_sym_4209 L) (b : ι → aux_sym_4209 L)
      (X : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
      (H H' : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.AuxNs2627 m s₀ (E.P ^ e) → E.AuxNs2627 m s₀ (E.P ^ e * E.Υ ^ 2) → E.AuxNs2627 m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.AuxNs2627 m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.AuxNs2627 m (b z) (E.P ^ e)) →
      E.AuxNs2658 m r (E.Z ^ k')⁻¹ s₀ → E.AuxNs2658 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (b z)) →
      E.AuxNs421 m r (E.P ^ e) → E.AuxNs421 m r (E.P ^ e * E.Υ ^ 4) →
      AuxNs2909 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 X Y) ⊞₂ E.ℛ.aux_sym_3555 s₀ _ (E.aux_sym_10502 (E.zmodDef_105 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.aux_sym_10502 X Y)) ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T))
          (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 X Y) ⊞₂ E.ℛ.aux_sym_3555 s₀ _ (E.zmodDef_105 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₀, h₀⟩ := AuxNs5876.aux_le_lem_9489 (L := L) k
  obtain ⟨c₁, h₁⟩ := AuxNs5876.aux_le_lem_9882 (L := L)
  refine ⟨0, max (max c₀ c₁) 1, ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H H' T hι hr aux_sym_8919 hs aux_sym_706 h_step_14599 hf1 h_step_5156 hfb h_step_12408 hR1 hRb hS hS' hU
  have hVU := AuxNs5876.aux_lem_21273 E r e aux_sym_8919 X Y H H' T hU
  have hW := AuxNs5876.aux_lem_22308 E r e aux_sym_8919 X Y H H' T hU
  have h_step_49203 := h₁ E (hE.mono (by omega)) e (E.zmodDef_105 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4))
    (E.aux_sym_10502 X Y) hW
  have hc : 1 ≤ E.aux_sym_2847 := le_trans (by omega) hE.1
  have h_step_45126 := aux_sym_10207.AuxNs205.dist_le_lem_268 E.ℛ (a := s₀) (a' := s₁) hc
    ⟨aux_sym_706.1, aux_sym_706.2.1, E.g, E.aux_sym_7415, E.fld_2971, aux_sym_706.2.2.2.1⟩ ⟨hf1.1, hf1.2.1, E.g, E.aux_sym_7415, E.fld_2971, hf1.2.2.2.1⟩
    hs h_step_5156.2.2.2.2 hf1.2.2.2.2 h_step_5156.2.2.2.2 hVU hW (-1) (Or.inr rfl) h_step_49203
  have he := h₀ E (hE.mono (by omega))
  refine (aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_64 E.S _ _).trans ?_
  refine (dist_lem_19 _ _ _ _).trans ?_
  rw [dist_self, add_zero, aux_sym_7494 (E.ℛ.aux_sym_3555 s₁ _ _), aux_sym_7494 (E.ℛ.aux_sym_3555 s₁ _ _), dist_comm]
  exact h_step_45126.trans he

end aux_sym_10207.AuxNs3964.AuxNs1842

end
