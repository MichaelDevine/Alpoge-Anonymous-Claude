import Proofs.WittSubspace.WittSubspaceNs696InfPlaceFinPart3
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
def kappa39 (IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_step_hyp_4840 C₇ : ℕ → ℕ → ℕ → ℕ) (h_step_hyp_44312 : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun n d t => kappa38 (kappa37 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840) C₃ C₇ (fun _ _ _ => 0) h_step_hyp_44312 n (n + 1) d t

theorem core_arithmetic_prop_lem_3538 {IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_step_hyp_4840 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {h_step_hyp_44312 : ℕ
    → ℕ}
    (hH : IsInfPlaceFinPlaceFinrankNeZeroPred IsArtinGaloisEqPred2136) (hG : IsWittSubspaceEqPred1560) (hE : IsWittSubspaceEqPred1238)
    (h1 : IsInfPlaceFinPlaceExistsPred) (h3 : IsInfPlaceFinPlaceFinrankLePred14 C₃) (he : IsInfPlaceFinPlaceFinrankLePred6 h_step_hyp_4840) (hcb :
        MatrixStruct78) (hdm : MatrixDetProdStruct10)
    (hdu : MatrixDetProdStruct6) (hw : LinIndepCardStruct2) (h7 : IsInfPlaceFinPlaceFinrankLePred C₇) (h_mvpoly_poly_hyp_12 :
        IsSubmoduleLePred16) (hn : IsSubmoduleExistsPred44)
    (hs : IsFinrankLogExistsPred2 Cₛ) (hp : IsInfPlaceFinPlaceDiscrExistsPred4
        h_step_hyp_44312) : IsWittSubspaceLePred158 (polynomialRingsDef_700 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 C₇ Cₛ h_step_hyp_44312) wittSubspaceDef_554 :=
  hE _ C₃ C₇ Cₛ h_step_hyp_44312 h1 h3 h7 h_mvpoly_poly_hyp_12 hn hs hp (hG IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 hH h3 he hcb hdm hdu hw)

theorem core_arithmetic_eq_lem_6410 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {B : ℕ → ℕ} (h : IsWittSubspaceLePred158 A B)
    (hF : InfPlaceFinPlaceStruct10) : IsWittSubspaceLePred166 fun n R d t => max (A n R d t) (B n) := by
  intro n R d t hn K _ _ hd L x hx hy hA T h_eq_hyp_2504 IsArtinGaloisExistsPred252 h_step_hyp_39358
  beta_reduce at hy hA
  have hD0 : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := (hF.2.2.2.2.2.2.1 K n R L ∅).1
  have h_le_hyp_4022 : 0 ≤ listHeight L := (hF.2.2.2.2.2.2.1 K n R L ∅).2.2.1
  have h_le_hyp_14552 : ((A n R d t : ℕ) : ℝ) ≤ ((max (A n R d t) (B n) : ℕ) :
      ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have h_abs_le_hyp_60 : ((B n : ℕ) : ℝ) ≤ ((max (A n R d t) (B n) : ℕ) :
      ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hB0 : (0 : ℝ) ≤ (B n : ℝ) := Nat.cast_nonneg _
  have hh : 1 + listHeight L ≤ infPlaceFinPlaceDiscrDef L := by unfold infPlaceFinPlaceDiscrDef; linarith
  have h_step_hyp_26740 : 0 ≤ infPlaceFinPlaceDiscrDef L := by linarith
  refine h n R d t hn K hd L x hx (fun y hy0 h_mem_hyp_1420 => hy y hy0 ?_) ?_ T h_eq_hyp_2504 IsArtinGaloisExistsPred252 h_step_hyp_39358
  · calc affineHeight y ≤ (B n : ℝ) * (1 + listHeight L) := h_mem_hyp_1420
      _ ≤ ((max (A n R d t) (B n) : ℕ) : ℝ) * infPlaceFinPlaceDiscrDef L :=
        mul_le_mul h_abs_le_hyp_60 hh (by linarith) (hB0.trans h_abs_le_hyp_60)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h_le_hyp_14552 h_step_hyp_26740) hA

theorem core_arithmetic_eq_lem_17362 {IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_step_hyp_4840 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {h_step_hyp_44312 : ℕ → ℕ}
    (hH : IsInfPlaceFinPlaceFinrankNeZeroPred IsArtinGaloisEqPred2136) (hG : IsWittSubspaceEqPred1560) (hE : IsWittSubspaceEqPred1238)
    (h1 : IsInfPlaceFinPlaceExistsPred) (h3 : IsInfPlaceFinPlaceFinrankLePred14 C₃) (he : IsInfPlaceFinPlaceFinrankLePred6 h_step_hyp_4840) (hcb :
        MatrixStruct78) (hdm : MatrixDetProdStruct10)
    (hdu : MatrixDetProdStruct6) (hw : LinIndepCardStruct2) (h7 : IsInfPlaceFinPlaceFinrankLePred C₇) (h_mvpoly_poly_hyp_12 :
        IsSubmoduleLePred16) (hn : IsSubmoduleExistsPred44)
    (hs : IsFinrankLogExistsPred2 Cₛ) (hp : IsInfPlaceFinPlaceDiscrExistsPred4 h_step_hyp_44312) (hF : InfPlaceFinPlaceStruct10) :
    IsWittSubspaceLePred166 fun n R d t => max (polynomialRingsDef_700 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 C₇ Cₛ h_step_hyp_44312 n R d t) (wittSubspaceDef_554 n) :=
  core_arithmetic_eq_lem_6410
    (core_arithmetic_prop_lem_3538 hH hG hE h1 h3 he hcb hdm hdu hw h7 h_mvpoly_poly_hyp_12 hn hs hp) hF

theorem core_arithmetic_prop_lem_1724 {IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_step_hyp_4840 C₇ : ℕ → ℕ → ℕ → ℕ} {h_step_hyp_44312 : ℕ → ℕ}
    (hH : IsInfPlaceFinPlaceFinrankNeZeroPred IsArtinGaloisEqPred2136) (hG : IsWittSubspaceEqPred1560) (hE : IsWittSubspaceEqPred586)
    (h1 : IsInfPlaceFinPlaceExistsPred) (h3 : IsInfPlaceFinPlaceFinrankLePred14 C₃) (he : IsInfPlaceFinPlaceFinrankLePred6 h_step_hyp_4840) (hcb :
        MatrixStruct78) (hdm : MatrixDetProdStruct10)
    (hdu : MatrixDetProdStruct6) (hw : LinIndepCardStruct2) (h7 : IsInfPlaceFinPlaceFinrankLePred C₇) (hp :
        IsInfPlaceFinPlaceDiscrExistsPred4 h_step_hyp_44312)
    (hsub : IsSubmoduleEqPred32) : IsWittSubspaceLePred142 (kappa39 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 C₇ h_step_hyp_44312) :=
  hE _ C₃ C₇ h_step_hyp_44312 h1 h3 h7 hp (hG IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 hH h3 he hcb hdm hdu hw) hsub

end ExplicitBounds.WittSubspaceNs696
