import Proofs.NumberField.NumberFieldPlaceMatrix51
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
def aux_decl_823 (aux_sym_10419 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_step_4249 C₇ : ℕ → ℕ → ℕ → ℕ) (h_step_39155 : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun n d t => aux_decl_678 (aux_decl_586 aux_sym_10419 C₃ h_step_4249) C₃ C₇ (fun _ _ _ => 0) h_step_39155 n (n + 1) d t

theorem aux_lem_30091 {aux_sym_10419 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_step_4249 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {h_step_39155 : ℕ
    → ℕ}
    (hH : numberFieldPlaceMatrixDef_2 aux_sym_10419) (hG : auxDef_13832) (hE : auxDef_11060)
    (h1 : numberFieldPlaceFinsetDef_2) (h3 : numberFieldPlaceFinrankDef_75 C₃) (he : numberFieldPlaceFinrankDef_39 h_step_4249) (hcb :
        matrixDef_249) (hdm : matrixDetProdDef_8)
    (hdu : matrixDetProdDef_6) (hw : numberFieldLinIndepFinsetDef) (h7 : numberFieldPlaceFinrankDef_18 C₇) (h_step_3492 :
        numberFieldSubmoduleDef_6) (hn : numberFieldSubmoduleDef_5)
    (hs : numberFieldFinrankLogDef_18 Cₛ) (hp : numberFieldPlaceFinrankDef_83
        h_step_39155) : auxDef_10765 (auxDef_7946 aux_sym_10419 C₃ h_step_4249 C₇ Cₛ h_step_39155) auxDef_7266 :=
  hE _ C₃ C₇ Cₛ h_step_39155 h1 h3 h7 h_step_3492 hn hs hp (hG aux_sym_10419 C₃ h_step_4249 hH h3 he hcb hdm hdu hw)

theorem aux_lem_8311 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {B : ℕ → ℕ} (h : auxDef_10765 A B)
    (hF : numberFieldPlaceExpDef) : auxDef_11370 fun n R d t => max (A n R d t) (B n) := by
  intro n R d t hn K _ _ hd L x hx hy hA T h_step_14247 aux_sym_5389 h_step_34781
  beta_reduce at hy hA
  have hD0 : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := (hF.2.2.2.2.2.2.1 K n R L ∅).1
  have h_step_14704 : 0 ≤ aux_sym_2782 L := (hF.2.2.2.2.2.2.1 K n R L ∅).2.2.1
  have h_step_52638 : ((A n R d t : ℕ) : ℝ) ≤ ((max (A n R d t) (B n) : ℕ) :
      ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have h_step_9677 : ((B n : ℕ) : ℝ) ≤ ((max (A n R d t) (B n) : ℕ) :
      ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hB0 : (0 : ℝ) ≤ (B n : ℝ) := Nat.cast_nonneg _
  have hh : 1 + aux_sym_2782 L ≤ aux_sym_8602 L := by unfold aux_sym_8602; linarith
  have h_step_23650 : 0 ≤ aux_sym_8602 L := by linarith
  refine h n R d t hn K hd L x hx (fun y hy0 h_step_17361 => hy y hy0 ?_) ?_ T h_step_14247 aux_sym_5389 h_step_34781
  · calc aux_decl_372 y ≤ (B n : ℝ) * (1 + aux_sym_2782 L) := h_step_17361
      _ ≤ ((max (A n R d t) (B n) : ℕ) : ℝ) * aux_sym_8602 L :=
        mul_le_mul h_step_9677 hh (by linarith) (hB0.trans h_step_9677)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h_step_52638 h_step_23650) hA

theorem aux_lem_22479 {aux_sym_10419 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_step_4249 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {h_step_39155 : ℕ → ℕ}
    (hH : numberFieldPlaceMatrixDef_2 aux_sym_10419) (hG : auxDef_13832) (hE : auxDef_11060)
    (h1 : numberFieldPlaceFinsetDef_2) (h3 : numberFieldPlaceFinrankDef_75 C₃) (he : numberFieldPlaceFinrankDef_39 h_step_4249) (hcb :
        matrixDef_249) (hdm : matrixDetProdDef_8)
    (hdu : matrixDetProdDef_6) (hw : numberFieldLinIndepFinsetDef) (h7 : numberFieldPlaceFinrankDef_18 C₇) (h_step_3492 :
        numberFieldSubmoduleDef_6) (hn : numberFieldSubmoduleDef_5)
    (hs : numberFieldFinrankLogDef_18 Cₛ) (hp : numberFieldPlaceFinrankDef_83 h_step_39155) (hF : numberFieldPlaceExpDef) :
    auxDef_11370 fun n R d t => max (auxDef_7946 aux_sym_10419 C₃ h_step_4249 C₇ Cₛ h_step_39155 n R d t) (auxDef_7266 n) :=
  aux_lem_8311
    (aux_lem_30091 hH hG hE h1 h3 he hcb hdm hdu hw h7 h_step_3492 hn hs hp) hF

theorem aux_lem_14679 {aux_sym_10419 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_step_4249 C₇ : ℕ → ℕ → ℕ → ℕ} {h_step_39155 : ℕ → ℕ}
    (hH : numberFieldPlaceMatrixDef_2 aux_sym_10419) (hG : auxDef_13832) (hE : auxDef_4958)
    (h1 : numberFieldPlaceFinsetDef_2) (h3 : numberFieldPlaceFinrankDef_75 C₃) (he : numberFieldPlaceFinrankDef_39 h_step_4249) (hcb :
        matrixDef_249) (hdm : matrixDetProdDef_8)
    (hdu : matrixDetProdDef_6) (hw : numberFieldLinIndepFinsetDef) (h7 : numberFieldPlaceFinrankDef_18 C₇) (hp :
        numberFieldPlaceFinrankDef_83 h_step_39155)
    (hsub : numberFieldSubmoduleSumDef_2) : auxDef_9189 (aux_decl_823 aux_sym_10419 C₃ h_step_4249 C₇ h_step_39155) :=
  hE _ C₃ C₇ h_step_39155 h1 h3 h7 hp (hG aux_sym_10419 C₃ h_step_4249 hH h3 he hcb hdm hdu hw) hsub

end aux_sym_4781.AuxNs4098
