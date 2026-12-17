import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

private theorem alg_hom_ne_lem_4 (hC : algHomDef_173) (P : aux_sym_9762 k F) {z : F}
    (hz : P.aux_sym_61 z = 1) (c : k) : z ≠ algebraMap k F c := by
  intro hc
  by_cases h0 : c = 0
  · rw [hc, h0, map_zero, P.aux_sym_210] at hz
    exact absurd hz (by norm_num)
  · rw [hc, hC k F P c h0] at hz
    exact absurd hz (by norm_num)

private theorem of_derivation_lem_218 (hX : derivationAlgHomFinsetDef) (hR : auxDef_6227) (P : aux_sym_9762 k F) {t : F}
    (ht : P.aux_sym_61 t = 1) (D : Derivation k F F) (hD : D t = 1) {f : F} (hf : P.aux_decl_218 0 f) :
    P.aux_decl_218 0 (D f) := by
  have h := (hX k F P t (D.restrictScalars ℤ) 0 ht (fun c => by simp)).1
  have h1 : (D.restrictScalars ℤ) t ∈ P.R := by
    rw [Derivation.restrictScalars_apply, hD]
    exact P.R.one_mem
  exact (hR k F P _).mp (h.mpr h1 f ((hR k F P f).mpr hf))

private theorem aux_eq_lem_5269 (hX : derivationAlgHomFinsetDef) (hO : derivationDef_38) (hM : auxDef_6758)
    (hE : auxDef_7911) (hC : algHomDef_173) (hR : auxDef_6227) (Φ : Frame k F) (P : aux_sym_9762 k F) {z t : F}
    (hz : P.aux_sym_61 z = 1) (ht : P.aux_sym_61 t = 1) : P.aux_sym_61 (Φ.D z) = P.aux_sym_61 (Φ.D t) := by
  obtain ⟨AuxStruct54, h_step_21322⟩ := hE k F t (alg_hom_ne_lem_4 hC P ht)
  obtain ⟨aux_sym_1382, hDz⟩ := hE k F z (alg_hom_ne_lem_4 hC P hz)
  have hΦ : Φ.D z = Φ.D t * AuxStruct54 z := by
    conv_lhs => rw [hO k F AuxStruct54 Φ.D t h_step_21322]
    rw [Derivation.smul_apply, smul_eq_mul]
  have aux_sym_8200 : AuxStruct54 z * aux_sym_1382 t = 1 := by
    have h := congrArg (fun d : Derivation k F F => d t) (hO k F aux_sym_1382 AuxStruct54 z hDz)
    simp only [Derivation.smul_apply, smul_eq_mul] at h
    rw [← h, h_step_21322]
  have h_step_18726 : AuxStruct54 z ≠ 0 := left_ne_zero_of_mul_eq_one aux_sym_8200
  have aux_sym_9449 : aux_sym_1382 t ≠ 0 := right_ne_zero_of_mul_eq_one aux_sym_8200
  have h_step_5611 : P.aux_decl_218 0 (AuxStruct54 z) :=
    of_derivation_lem_218 hX hR P ht AuxStruct54 h_step_21322 (Or.inr (by rw [hz]; norm_num))
  have hgt : P.aux_decl_218 0 (aux_sym_1382 t) :=
    of_derivation_lem_218 hX hR P hz aux_sym_1382 hDz (Or.inr (by rw [ht]; norm_num))
  have hsum : P.aux_sym_61 (AuxStruct54 z) + P.aux_sym_61 (aux_sym_1382 t) = 0 := by
    rw [← hM k F P _ _ h_step_18726 aux_sym_9449, aux_sym_8200, P.aux_lem_603 hM]
  have h1 := (P.aux_iff_lem_967 h_step_18726).mp h_step_5611
  have h2 := (P.aux_iff_lem_967 aux_sym_9449).mp hgt
  have hD0 : Φ.D t ≠ 0 := Φ.aux_ne_zero_lem_598 hC hE hO P ht
  rw [hΦ, hM k F P _ _ hD0 h_step_18726]
  omega

theorem aux_lem_16652 : auxDef_2844 := by
  intro hX _ hO hM hP hF hE _ hC hR k F _ _ _ _ Φ P z hz
  unfold Frame.K
  rw [AuxNs84.aux_eq_lem_7444 _ (hF k F Φ)]
  rw [aux_eq_lem_5269 hX hO hM hE hC hR Φ P (P.aux_eq_lem_12895 hP) hz]

end aux_sym_5167.AuxNs6291
