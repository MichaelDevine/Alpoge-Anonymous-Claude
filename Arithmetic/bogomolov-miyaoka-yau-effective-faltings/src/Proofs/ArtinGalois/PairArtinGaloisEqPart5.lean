import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.ArtinGaloisNs2856SumEq1002

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair

open Module IntermediateField
open scoped NNReal

theorem artin_galois_eq_lem_3070 : IsArtinGaloisEqPred1234 := by
  intro hA L Ω _ _ _ t hB N σ V V' _ _ _ _ r j ν ν' e hT
  have hM := hA.mean L Ω t hB
  have hD := hA.degree L Ω t hB V V V
  have hD' := hA.degree L Ω t hB V' V' V'
  have h_step_hyp_38330 := hT.mvpoly_poly_eq_lem_416
  have hconj := hT.conj
  have h_inj_hyp_40 : LinearIndependent Ω (j ∘ e) := ArtinGaloisNs2856.lin_indep_prop_lem_54 σ j h_step_hyp_38330 hT.ind
  have log_height_finrank_le_lem_62 : ∀ N' : CoreArithmeticNs172 L t, N.1 ≤ N'.1 → IsGalois L⟮t⟯ N'.1 →
      WittSubspaceNs60 N' ν e ∧ WittSubspaceNs60 N' ν' (j ∘ e) := by
    intro N' hN' hG
    have h_mem_hyp_574 : ∀ x ∈ N.1, σ x ∈ N'.1 := fun x hx => ArtinGaloisNs2856.matrix_linear_mem_lem_988 σ N'.1 (hN' hx)
    have hN : ∀ x ∈ N.1, (AlgEquiv.refl : Ω ≃ₐ[L⟮t⟯] Ω) x ∈ N'.1 := fun x hx => hN' hx
    refine ⟨fun γ b b' hbb' a => ?_, fun γ b b' hbb' a => ?_⟩
    · have h := hT.nat_deg_ne_zero_of_coeff_lem (ArtinGaloisNs2856.matrixLinearDef_72 AlgEquiv.refl N.1 N'.1 γ hN) b b' hbb' a
      simpa [ArtinGaloisNs2856.matrix_linear_eq_lem_3114] using h
    · obtain ⟨c, hc⟩ := hM.move σ b
      obtain ⟨c', hc'⟩ := hM.move σ b'
      have hm : c.ConvexMeasureNs1152 (ArtinGaloisNs2856.matrixLinearDef_72 σ N.1 N'.1 γ h_mem_hyp_574) c' := fun x => by
        rw [hc', hbb', hc, ArtinGaloisNs2856.matrix_linear_eq_lem_3114, AlgEquiv.apply_symm_apply]
      have h1 := ArtinGaloisNs2856.sum_eq_lem_1002 σ j h_step_hyp_38330 a e
      have h2 := ArtinGaloisNs2856.sum_eq_lem_1002 σ j h_step_hyp_38330 (fun i => γ (a i)) e
      simp only [Function.comp_apply]
      rw [← h1, ← h2, hconj b' c' hc', hconj b c hc, hT.nat_deg_ne_zero_of_coeff_lem _ c c' hm]
      simp [ArtinGaloisNs2856.matrix_linear_eq_lem_3114]
  have h_step_hyp_7594 : ∀ b : ArtinGaloisDefsNs6 L t, AbelianHeightsNs22 b.1 (ν' b) (.span Ω (Set.range (j ∘ e))) := by
    intro b
    obtain ⟨c, hc⟩ := hM.move σ b
    obtain ⟨s, f, hf, hon⟩ := hT.val_fld_1726.1 c
    exact ⟨s, j ∘ f, ArtinGaloisNs2856.submodule_eq_lem_186 σ j h_step_hyp_38330 hf,
      ArtinGaloisNs2856.matrix_linear_prop_lem_1104 σ j h_step_hyp_38330 hc (hconj b c hc) hon⟩
  have h_step_hyp_58894 : MatrixLinearLocalNs ν' (.span Ω (Set.range (j ∘ e))) := by
    refine ⟨h_step_hyp_7594, ?_⟩
    obtain ⟨N', hN', -, hG⟩ := hM.level N ∅
    obtain ⟨-, -, -, a, ha0, ha⟩ := hD.basis ν r e hT.val_fld_1726 hT.ind
    refine ⟨N', r, j ∘ e, rfl, (log_height_finrank_le_lem_62 N' hN' hG).2, σ a, by simpa using ha0, fun b hb => ?_⟩
    obtain ⟨c, hc⟩ := hM.move σ b
    exact ArtinGaloisNs2856.matrix_linear_prop_lem_1104 σ j h_step_hyp_38330 hc (hconj b c hc) (ha c (by rw [hc]; exact hb))
  refine ⟨h_inj_hyp_40, h_step_hyp_58894, ?_, ArtinGaloisNs2856.submodule_iff_of_lin_indep_lem_2 σ j h_step_hyp_38330 e, ?_, log_height_finrank_le_lem_62⟩
  · obtain ⟨hs, IsPolyCoeffNatDegLePred6, -, -⟩ := hD.basis ν r e hT.val_fld_1726 hT.ind
    obtain ⟨-, h_finrank_le_hyp_42, -, -⟩ := hD'.basis ν' r (j ∘ e) h_step_hyp_58894 h_inj_hyp_40
    rw [IsPolyCoeffNatDegLePred6, h_finrank_le_hyp_42]
    refine (hM.inv σ _ _ hs fun b b' hbb' => ?_).2
    rw [ArtinGaloisNs2856.matrix_linear_eq_lem_3314 σ j h_step_hyp_38330 (hconj b b' hbb') e]
  · intro v core_arithmetic_eq_lem_15176 abs_sum_le_lem_246
    have hs := (hD.line ν _ v hT.val_fld_1726 core_arithmetic_eq_lem_15176 abs_sum_le_lem_246).1
    exact (hM.inv σ _ (fun b => matrixLinearDef_900 (ν' b (j v))) hs fun b b' hbb' => by rw [hconj b b' hbb' v]).2

end Arithmetic2.CoreArithmeticNs3662.Pair
