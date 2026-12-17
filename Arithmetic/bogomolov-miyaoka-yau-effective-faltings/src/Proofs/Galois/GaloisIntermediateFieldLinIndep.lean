import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.IntermediateField.IntermediateFieldValuationMatrixEq8

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair

open Module IntermediateField
open scoped NNReal

theorem aux_lem_10009 : auxDef_8110 := by
  intro hA L Ω _ _ _ t hB N σ V V' _ _ _ _ r j ν ν' e hT
  have hM := hA.mean L Ω t hB
  have hD := hA.degree L Ω t hB V V V
  have hD' := hA.degree L Ω t hB V' V' V'
  have h_step_33848 := hT.aux_sym_1933
  have hconj := hT.conj
  have h_step_5858 : LinearIndependent Ω (j ∘ e) := AuxNs6197.lin_indep_lem_33 σ j h_step_33848 hT.ind
  have aux_sym_8683 : ∀ N' : AuxNs345 L t, N.1 ≤ N'.1 → IsGalois L⟮t⟯ N'.1 →
      aux_sym_309 N' ν e ∧ aux_sym_309 N' ν' (j ∘ e) := by
    intro N' hN' hG
    have h_step_6970 : ∀ x ∈ N.1, σ x ∈ N'.1 := fun x hx => AuxNs6197.mem_of_intermediate_field_lem_8 σ N'.1 (hN' hx)
    have hN : ∀ x ∈ N.1, (AlgEquiv.refl : Ω ≃ₐ[L⟮t⟯] Ω) x ∈ N'.1 := fun x hx => hN' hx
    refine ⟨fun γ b b' hbb' a => ?_, fun γ b b' hbb' a => ?_⟩
    · have h := hT.aux_sym_1762 (AuxNs6197.auxDef_330 AlgEquiv.refl N.1 N'.1 γ hN) b b' hbb' a
      simpa [AuxNs6197.eq_of_intermediate_field_alg_hom_lem_7] using h
    · obtain ⟨c, hc⟩ := hM.move σ b
      obtain ⟨c', hc'⟩ := hM.move σ b'
      have hm : c.AuxNs3684 (AuxNs6197.auxDef_330 σ N.1 N'.1 γ h_step_6970) c' := fun x => by
        rw [hc', hbb', hc, AuxNs6197.eq_of_intermediate_field_alg_hom_lem_7, AlgEquiv.apply_symm_apply]
      have h1 := AuxNs6197.sum_eq_lem_349 σ j h_step_33848 a e
      have h2 := AuxNs6197.sum_eq_lem_349 σ j h_step_33848 (fun i => γ (a i)) e
      simp only [Function.comp_apply]
      rw [← h1, ← h2, hconj b' c' hc', hconj b c hc, hT.aux_sym_1762 _ c c' hm]
      simp [AuxNs6197.eq_of_intermediate_field_alg_hom_lem_7]
  have h_step_6662 : ∀ b : aux_sym_3292 L t, AuxNs420 b.1 (ν' b) (.span Ω (Set.range (j ∘ e))) := by
    intro b
    obtain ⟨c, hc⟩ := hM.move σ b
    obtain ⟨s, f, hf, hon⟩ := hT.fld_761.1 c
    exact ⟨s, j ∘ f, AuxNs6197.submodule_eq_lem_20 σ j h_step_33848 hf,
      AuxNs6197.aux_lem_15227 σ j h_step_33848 hc (hconj b c hc) hon⟩
  have h_step_52130 : AuxNs1126 ν' (.span Ω (Set.range (j ∘ e))) := by
    refine ⟨h_step_6662, ?_⟩
    obtain ⟨N', hN', -, hG⟩ := hM.level N ∅
    obtain ⟨-, -, -, a, ha0, ha⟩ := hD.basis ν r e hT.fld_761 hT.ind
    refine ⟨N', r, j ∘ e, rfl, (aux_sym_8683 N' hN' hG).2, σ a, by simpa using ha0, fun b hb => ?_⟩
    obtain ⟨c, hc⟩ := hM.move σ b
    exact AuxNs6197.aux_lem_15227 σ j h_step_33848 hc (hconj b c hc) (ha c (by rw [hc]; exact hb))
  refine ⟨h_step_5858, h_step_52130, ?_, AuxNs6197.aux_iff_lem_991 σ j h_step_33848 e, ?_, aux_sym_8683⟩
  · obtain ⟨hs, aux_sym_8921, -, -⟩ := hD.basis ν r e hT.fld_761 hT.ind
    obtain ⟨-, h_step_13311, -, -⟩ := hD'.basis ν' r (j ∘ e) h_step_52130 h_step_5858
    rw [aux_sym_8921, h_step_13311]
    refine (hM.inv σ _ _ hs fun b b' hbb' => ?_).2
    rw [AuxNs6197.eq_of_nnreal_lem_122 σ j h_step_33848 (hconj b b' hbb') e]
  · intro v aux_sym_6589 aux_sym_10642
    have hs := (hD.line ν _ v hT.fld_761 aux_sym_6589 aux_sym_10642).1
    exact (hM.inv σ _ (fun b => aux_sym_6360 (ν' b (j v))) hs fun b b' hbb' => by rw [hconj b b' hbb' v]).2

end aux_sym_5167.AuxNs6291.Pair
