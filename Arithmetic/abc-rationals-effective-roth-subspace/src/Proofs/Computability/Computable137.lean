import Proofs.NumberField.NumberFieldLog11
import Proofs.NumberField.NumberFieldMvpolyDet5
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
variable {aux_sym_10419 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_step_4249 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {h_step_39155 : ℕ → ℕ}

def computableDef_22 : Prop :=
  ∀ (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ), Computable B →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => cF p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => aux_decl_882 (aux_decl_534 B cF) p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2)

theorem computable_lem_333 : Computable auxDef_7266 :=
  show Computable fun n : ℕ => 4 ^ n * n * (n + 1) from
    aux_sym_828 (aux_sym_828 (aux_lem_67 (aux_sym_435 4) Computable.id) Computable.id) (aux_sym_10502 Computable.id (aux_sym_435 1))

theorem of_computable_lem_12
    (h_step_3533 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => aux_sym_10419 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_step_23942 : Computable fun p : ℕ × ℕ × ℕ => h_step_4249 p.1 p.2.1 p.2.2)
    (h_step_6337 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_step_10889 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_step_28491 : Computable h_step_39155)
    (hH : numberFieldPlaceMatrixDef_2 aux_sym_10419) (hG : auxDef_13832) (hE : auxDef_11060)
    (h1 : numberFieldPlaceFinsetDef_2) (h3 : numberFieldPlaceFinrankDef_75 C₃) (he : numberFieldPlaceFinrankDef_39 h_step_4249) (hcb :
        matrixDef_249) (hdm : matrixDetProdDef_8)
    (hdu : matrixDetProdDef_6) (hw : numberFieldLinIndepFinsetDef) (h7 : numberFieldPlaceFinrankDef_18 C₇) (h_step_3492 :
        numberFieldSubmoduleDef_6) (hn : numberFieldSubmoduleDef_5)
    (hs : numberFieldFinrankLogDef_18 Cₛ) (hp : numberFieldPlaceFinrankDef_83 h_step_39155) : computableDef_117 :=
  ⟨fun p => auxDef_7946 aux_sym_10419 C₃ h_step_4249 C₇ Cₛ h_step_39155 p.1 p.2.1 p.2.2.1 p.2.2.2, auxDef_7266,
    computable_lem_490 h_step_3533 c₃ h_step_23942 h_step_6337 h_step_10889 h_step_28491 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    computable_lem_333, aux_lem_30091 hH hG hE h1 h3 he hcb hdm hdu hw h7 h_step_3492 hn hs hp⟩

theorem of_computable_lem_54
    (h_step_3533 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => aux_sym_10419 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_step_23942 : Computable fun p : ℕ × ℕ × ℕ => h_step_4249 p.1 p.2.1 p.2.2)
    (h_step_6337 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_step_10889 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_step_28491 : Computable h_step_39155)
    (hH : numberFieldPlaceMatrixDef_2 aux_sym_10419) (hG : auxDef_13832) (hE : auxDef_11060)
    (h1 : numberFieldPlaceFinsetDef_2) (h3 : numberFieldPlaceFinrankDef_75 C₃) (he : numberFieldPlaceFinrankDef_39 h_step_4249) (hcb :
        matrixDef_249) (hdm : matrixDetProdDef_8)
    (hdu : matrixDetProdDef_6) (hw : numberFieldLinIndepFinsetDef) (h7 : numberFieldPlaceFinrankDef_18 C₇) (h_step_3492 :
        numberFieldSubmoduleDef_6) (hn : numberFieldSubmoduleDef_5)
    (hs : numberFieldFinrankLogDef_18 Cₛ) (hp : numberFieldPlaceFinrankDef_83 h_step_39155) (hF :
        numberFieldPlaceExpDef) : computableDef_56 :=
  ⟨fun p => max (auxDef_7946 aux_sym_10419 C₃ h_step_4249 C₇ Cₛ h_step_39155 p.1 p.2.1 p.2.2.1 p.2.2.2) (auxDef_7266 p.1),
    Primrec.nat_max.to_comp.comp
      (computable_lem_490 h_step_3533 c₃ h_step_23942 h_step_6337 h_step_10889 h_step_28491 Computable.fst (Computable.fst.comp Computable.snd)
        (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (computable_lem_333.comp Computable.fst),
    aux_lem_22479 hH hG hE h1 h3 he hcb hdm hdu hw h7 h_step_3492 hn hs hp hF⟩

theorem of_computable_lem_7
    (h_step_3533 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => aux_sym_10419 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_step_23942 : Computable fun p : ℕ × ℕ × ℕ => h_step_4249 p.1 p.2.1 p.2.2)
    (h_step_6337 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2) (h_step_28491 : Computable h_step_39155)
    (hH : numberFieldPlaceMatrixDef_2 aux_sym_10419) (hG : auxDef_13832) (hE : auxDef_4958)
    (h1 : numberFieldPlaceFinsetDef_2) (h3 : numberFieldPlaceFinrankDef_75 C₃) (he : numberFieldPlaceFinrankDef_39 h_step_4249) (hcb :
        matrixDef_249) (hdm : matrixDetProdDef_8)
    (hdu : matrixDetProdDef_6) (hw : numberFieldLinIndepFinsetDef) (h7 : numberFieldPlaceFinrankDef_18 C₇) (hp :
        numberFieldPlaceFinrankDef_83 h_step_39155)
    (hsub : numberFieldSubmoduleSumDef_2) : computableDef_32 :=
  ⟨fun p => aux_decl_823 aux_sym_10419 C₃ h_step_4249 C₇ h_step_39155 p.1 p.2.1 p.2.2,
    computable_lem_490 (Cₛ := fun _ _ _ => 0) h_step_3533 c₃ h_step_23942 h_step_6337 (Computable.const 0) h_step_28491 Computable.fst
      (aux_sym_10502 Computable.fst (aux_sym_435 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp
          Computable.snd),
    aux_lem_14679 hH hG hE h1 h3 he hcb hdm hdu hw h7 hp hsub⟩

end aux_sym_4781.AuxNs4098
