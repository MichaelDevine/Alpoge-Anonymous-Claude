module
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsEqPart7
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsLe
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeights620
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsNePart2
public import Proofs.ArtinGalois.ConvexMeasureNs62ArtinGalois1334
public import Proofs.CoreArithmetic.ConvexMeasureNs62ZmodMatrixZmod
public import Proofs.CoreArithmetic.ConvexMeasureNs62CoreArithmeticIffPart2
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsMatrix

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open Corollaries AbcStatement NumberField Module Matrix
open scoped MatrixGroups Classical

theorem prime_eq_lem_240 : IsArtinGaloisEqPred308 := by
  intro h_step_hyp_44922 h_step_hyp_10878 val_fld_256 h_eq_hyp_7178 B hB F _ _ W p hΔ h_step_hyp_39844 hp prop_fld_1748 h_step_hyp_43548 h_eq_hyp_7758 h_eq_hyp_6070
  have : Fact p.Prime := ⟨hp⟩
  have prop_fld_236 := abelian_heights_ne_zero_lem_318 hΔ h_step_hyp_39844
  have hj₁ := abelian_heights_ne_lem_38 hΔ h_step_hyp_39844
  have h_ne_zero_hyp_644 := artin_galois_ne_zero_lem_246 prop_fld_236 hj₁
  obtain ⟨coreArithmeticDef_2818, h_mem_hyp_2844, -⟩ := h_step_hyp_44922 (artinGaloisDef_1334 W) (artinGaloisDef_370 W) p h_ne_zero_hyp_644 (by omega)
  obtain ⟨h_step_hyp_40694, h_step_hyp_45142, ρ, hrel, h_step_hyp_63322⟩ :=
    zmod_exists_of_prime_lem_8 h_step_hyp_10878 h_ne_zero_hyp_644 hΔ (artin_galois_eq_lem_406 prop_fld_236 hj₁) prop_fld_236 hj₁ h_mem_hyp_2844
  have h_le_hyp_5402 : finrank (artinGaloisDef_1334 W) F ≤ finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ (artinGaloisDef_1334 W) F]
    exact Nat.le_mul_of_pos_left _ Module.finrank_pos
  refine ⟨artinGaloisDef_1334 W, inferInstance, inferInstance, artinGaloisDef_370 W, finrank_le_lem_94 W, h_ne_zero_hyp_644,
    abelian_heights_prop_lem_68 h_ne_zero_hyp_644 hΔ (artin_galois_eq_lem_406 prop_fld_236 hj₁) h_step_hyp_39844, artin_galois_eq_lem_10370 prop_fld_236 hj₁, ?_⟩
  have hG : ((matrixZmodDef_40 h_mem_hyp_2844).comp ρ).range ≤ (matrixZmodDef_40 h_mem_hyp_2844).range := by
    rintro _ ⟨σ, rfl⟩
    exact ⟨ρ σ, rfl⟩
  rcases matrix_det_exists_of_prime_lem val_fld_256 h_eq_hyp_7178 prop_fld_1748 (matrixZmodDef_40 h_mem_hyp_2844).range with val_fld_5846 | ⟨J, h_step_hyp_62786, matrix_eq_zero_lem_168, h_le_hyp_9586⟩ | ⟨H, v, core_arithmetic_eq_lem_15176, hHG, h_step_hyp_55882⟩
  · refine absurd (abelian_heights_prop_of_zmod_lem_14 h_step_hyp_45142 (zmod_mem_lem_28 val_fld_256 prop_fld_1748 fun g => ?_)) h_eq_hyp_6070
    have h_matrix_zmod_hyp : (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod p) →* GL (Fin 2) (ZMod p)).range ≤
        (matrixZmodDef_40 h_mem_hyp_2844).range := by
      rintro _ ⟨g, rfl⟩
      exact val_fld_5846 g
    have hlt : ((matrixZmodDef_40 h_mem_hyp_2844).comp ρ).range.relIndex
        (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod p) →* GL (Fin 2) (ZMod p)).range < p :=
      lt_of_le_of_lt (Subgroup.relIndex_le_of_le_right h_matrix_zmod_hyp Subgroup.index_ne_zero_of_finite) (by omega)
    obtain ⟨σ, hσ⟩ := zmod_mem_of_matrix_prime_lem val_fld_256 prop_fld_1748 _ hlt g
    rw [MonoidHom.comp_apply] at hσ
    rcases h_step_hyp_63322 σ with h | h
    · exact Or.inl ⟨σ, h ▸ hσ⟩
    · exact Or.inr ⟨σ, by rw [← hσ, h, neg_neg]⟩
  · exact abelian_heights_prop_of_matrix_det_lem h_mem_hyp_2844 h_step_hyp_62786 matrix_eq_zero_lem_168 h_le_hyp_9586
  · exfalso
    have h_le_hyp_8184 : ∀ g ∈ H ⊔ Subgroup.zpowers (-1), ∃ c : ZMod p,
        (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = c • v := by
      intro g hg
      rcases core_arithmetic_iff_of_zmod_lem_4.mp hg with hg | hg
      · exact h_step_hyp_55882 g hg
      · obtain ⟨c, hc⟩ := h_step_hyp_55882 _ hg
        refine ⟨-c, ?_⟩
        rw [Units.val_neg, Matrix.neg_mulVec] at hc
        rw [neg_smul, ← hc, neg_neg]
    have hS : H.comap ((matrixZmodDef_40 h_mem_hyp_2844).comp ρ) ≤ (H ⊔ Subgroup.zpowers (-1)).comap (matrixZmodDef_40 h_step_hyp_45142) := by
      intro σ hσ
      rw [Subgroup.mem_comap, MonoidHom.comp_apply] at hσ
      rw [Subgroup.mem_comap, core_arithmetic_iff_of_zmod_lem_4]
      rcases h_step_hyp_63322 σ with h | h
      · exact Or.inl (h ▸ hσ)
      · rw [h] at hσ
        exact Or.inr hσ
    have hidx : ((H ⊔ Subgroup.zpowers (-1)).comap (matrixZmodDef_40 h_step_hyp_45142)).index ≤ 60 := by
      refine le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero ?_) (Subgroup.index_dvd_of_le hS)) ?_
      · rw [Subgroup.index_comap]
        exact Subgroup.index_ne_zero_of_finite
      · rw [Subgroup.index_comap]
        exact le_trans (Subgroup.relIndex_le_of_le_right hG Subgroup.index_ne_zero_of_finite) hHG
    have hm : finrank ℚ F * ((H ⊔ Subgroup.zpowers (-1)).comap (matrixZmodDef_40 h_step_hyp_45142)).index ≤
        60 * finrank ℚ F ^ 2 := by
      have h1 : 1 ≤ finrank ℚ F := Module.finrank_pos
      calc _ ≤ finrank ℚ F * 60 := Nat.mul_le_mul_left _ hidx
        _ ≤ 60 * finrank ℚ F ^ 2 := by nlinarith
    have := abelian_heights_le_of_finrank_matrix_lem hB hΔ h_step_hyp_39844 h_step_hyp_45142 _ core_arithmetic_eq_lem_15176 h_le_hyp_8184 hm
    omega

end Corollaries.ConvexMeasureNs62
