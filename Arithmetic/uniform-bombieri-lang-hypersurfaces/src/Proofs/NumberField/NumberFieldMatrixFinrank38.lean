module
public import Proofs.Weierstrass.WeierstrassNumberFieldRingHomEqZero
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldLe2
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEq11
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixNeZero7
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField12
public import Proofs.NumberField.NumberFieldMatrixDet39
public import Proofs.NumberField.NumberFieldMatrixSubgroupIff
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix13

@[expose] public section

namespace AuxNs3019.AuxNs273

open AuxNs3019 aux_sym_4157 NumberField Module Matrix
open scoped MatrixGroups Classical

theorem aux_lem_29470 : auxDef_2110 := by
  intro h_step_39657 h_step_9551 aux_sym_812 h_step_41247 B hB F _ _ W p hΔ h_step_35176 hp aux_sym_8215 h_step_38452 h_step_44554 h_step_34892
  have : Fact p.Prime := ⟨hp⟩
  have aux_sym_1391 := ne_zero_of_weierstrass_number_field_lem_2 hΔ h_step_35176
  have hj₁ := ne_of_weierstrass_number_field_lem hΔ h_step_35176
  have h_step_18818 := ne_zero_of_weierstrass_lem_9 aux_sym_1391 hj₁
  obtain ⟨aux_sym_10544, h_step_36868, -⟩ := h_step_39657 (weierstrassIntermediateFieldDef_3 W) (weierstrassIntermediateFieldDef W) p h_step_18818 (by omega)
  obtain ⟨h_step_35953, h_step_39866, ρ, hrel, h_step_56076⟩ :=
    finrank_alg_hom_le_of_weierstrass_lem h_step_9551 h_step_18818 hΔ (alg_hom_eq_of_weierstrass_lem aux_sym_1391 hj₁) aux_sym_1391 hj₁ h_step_36868
  have h_step_19436 : finrank (weierstrassIntermediateFieldDef_3 W) F ≤ finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ (weierstrassIntermediateFieldDef_3 W) F]
    exact Nat.le_mul_of_pos_left _ Module.finrank_pos
  refine ⟨weierstrassIntermediateFieldDef_3 W, inferInstance, inferInstance, weierstrassIntermediateFieldDef W, finrank_le_of_weierstrass_number_field_lem W, h_step_18818,
    of_weierstrass_number_field_lem_2 h_step_18818 hΔ (alg_hom_eq_of_weierstrass_lem aux_sym_1391 hj₁) h_step_35176, intermediate_field_eq_of_weierstrass_lem aux_sym_1391 hj₁, ?_⟩
  have hG : ((aux_sym_10531 h_step_36868).comp ρ).range ≤ (aux_sym_10531 h_step_36868).range := by
    rintro _ ⟨σ, rfl⟩
    exact ⟨ρ σ, rfl⟩
  rcases aux_sym_3544 aux_sym_812 h_step_41247 aux_sym_8215 (aux_sym_10531 h_step_36868).range with aux_sym_9614 | ⟨J, h_step_55578, aux_sym_5952, h_step_34109⟩ | ⟨H, v, aux_sym_6589, hHG, h_step_49496⟩
  · refine absurd (of_zmod_lem_149 h_step_39866 (zmod_mem_of_subgroup_lem aux_sym_812 aux_sym_8215 fun g => ?_)) h_step_34892
    have h_step_41228 : (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod p) →* GL (Fin 2) (ZMod p)).range ≤
        (aux_sym_10531 h_step_36868).range := by
      rintro _ ⟨g, rfl⟩
      exact aux_sym_9614 g
    have hlt : ((aux_sym_10531 h_step_36868).comp ρ).range.relIndex
        (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod p) →* GL (Fin 2) (ZMod p)).range < p :=
      lt_of_le_of_lt (Subgroup.relIndex_le_of_le_right h_step_41228 Subgroup.index_ne_zero_of_finite) (by omega)
    obtain ⟨σ, hσ⟩ := zmod_mem_of_matrix_subgroup_lem aux_sym_812 aux_sym_8215 _ hlt g
    rw [MonoidHom.comp_apply] at hσ
    rcases h_step_56076 σ with h | h
    · exact Or.inl ⟨σ, h ▸ hσ⟩
    · exact Or.inr ⟨σ, by rw [← hσ, h, neg_neg]⟩
  · exact of_weierstrass_matrix_lem h_step_36868 h_step_55578 aux_sym_5952 h_step_34109
  · exfalso
    have h_step_29359 : ∀ g ∈ H ⊔ Subgroup.zpowers (-1), ∃ c : ZMod p,
        (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = c • v := by
      intro g hg
      rcases aux_sym_4225.mp hg with hg | hg
      · exact h_step_49496 g hg
      · obtain ⟨c, hc⟩ := h_step_49496 _ hg
        refine ⟨-c, ?_⟩
        rw [Units.val_neg, Matrix.neg_mulVec] at hc
        rw [neg_smul, ← hc, neg_neg]
    have hS : H.comap ((aux_sym_10531 h_step_36868).comp ρ) ≤ (H ⊔ Subgroup.zpowers (-1)).comap (aux_sym_10531 h_step_39866) := by
      intro σ hσ
      rw [Subgroup.mem_comap, MonoidHom.comp_apply] at hσ
      rw [Subgroup.mem_comap, aux_sym_4225]
      rcases h_step_56076 σ with h | h
      · exact Or.inl (h ▸ hσ)
      · rw [h] at hσ
        exact Or.inr hσ
    have hidx : ((H ⊔ Subgroup.zpowers (-1)).comap (aux_sym_10531 h_step_39866)).index ≤ 60 := by
      refine le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero ?_) (Subgroup.index_dvd_of_le hS)) ?_
      · rw [Subgroup.index_comap]
        exact Subgroup.index_ne_zero_of_finite
      · rw [Subgroup.index_comap]
        exact le_trans (Subgroup.relIndex_le_of_le_right hG Subgroup.index_ne_zero_of_finite) hHG
    have hm : finrank ℚ F * ((H ⊔ Subgroup.zpowers (-1)).comap (aux_sym_10531 h_step_39866)).index ≤
        60 * finrank ℚ F ^ 2 := by
      have h1 : 1 ≤ finrank ℚ F := Module.finrank_pos
      calc _ ≤ finrank ℚ F * 60 := Nat.mul_le_mul_left _ hidx
        _ ≤ 60 * finrank ℚ F ^ 2 := by nlinarith
    have := le_of_weierstrass_number_field_lem_3 hB hΔ h_step_35176 h_step_39866 _ aux_sym_6589 h_step_29359 hm
    omega

end AuxNs3019.AuxNs273
