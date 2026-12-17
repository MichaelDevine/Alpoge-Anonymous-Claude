module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureNnrealProdEq
public import Proofs.Measure.MeasureZmodDistLe55
public import Proofs.Measure.MeasureFilterDistLe15

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs3855

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem zmod_dist_le_of_log_lem_4 (hT : auxDef_12108 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) (h_step_6293 : w.AuxNs3805 sc Q (fun m μ => a m μ - θ))
    {h_step_33576 : ZmodDistLogStruct2 w sc q (fun m μ => a m μ - θ)} {h_step_44586 : ZmodDistLogStruct2 w sc q' (fun m μ => a m μ - θ)} (h_step_38405 : ZmodNnrealStruct h_step_33576) (h_step_25168 : ZmodNnrealStruct h_step_44586)
    {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (h_step_24688 : AuxNs2909 fun o => (Z o, X' o)) :
    dist (aux_sym_23 w.A.toAuxStruct53 1 (h_step_33576.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂
        (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X')) (h_step_44586.Y X') ≤ aux_decl_302 sc 2 := by
  classical
  set P : aux_sym_1797 → ZMod q × ZMod q' := fun o => (Z o, X' o) with hP
  have hloc : Loc P := h_step_24688.1
  have hX' : AuxNs2909 X' := AuxNs207.aux_lem_24513 AuxNs207.aux_lem_22134 P h_step_24688
  have hI : Indep Z X' := AuxNs2909.aux_lem_150 h_step_24688
  let e : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun p => (p.1 + ((p.2.val : ℕ) : ZMod q), p.2)
      invFun := fun p => (p.1 - ((p.2.val : ℕ) : ZMod q), p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hf : ∀ X : aux_sym_1797 → ZMod q × ZMod q', AuxNs2909 X →
      AuxNs2909 fun o => (fun p : ZMod q × ZMod q' => p.1 + ((p.2.val : ℕ) : ZMod q)) (X o) := fun X hX =>
    AuxNs207.aux_lem_24513 AuxNs207.aux_lem_22755 _ (AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_18682 e) X hX)
  let y : AuxStruct302 w (ZMod q × ZMod q') := h_step_33576.toAuxStruct302.aux_sym_254 (fun p => p.1 + ((p.2.val : ℕ) : ZMod q)) hf
  let y' : AuxStruct302 w (ZMod q × ZMod q') := AuxNs207.aux_sym_254 Prod.snd AuxNs207.aux_lem_22134 h_step_44586.toAuxStruct302
  have hu : AuxNs3134 ((AuxNs207.nnreal_aux 1 Prod.snd (AuxNs207.nnreal_aux 1 Prod.fst y)).Y P) :=
    aux_sym_34.aux_lem_32935 ((AuxNs207.nnreal_aux 1 Prod.snd (AuxNs207.nnreal_aux 1 Prod.fst y)).fix P h_step_24688) hloc
  have hu' : AuxNs3134 ((AuxNs207.nnreal_aux 1 Prod.snd (AuxNs207.nnreal_aux 1 Prod.fst y')).Y P) :=
    aux_sym_34.aux_lem_32935 ((AuxNs207.nnreal_aux 1 Prod.snd (AuxNs207.nnreal_aux 1 Prod.fst y')).fix P h_step_24688) hloc
  have hsplit := AuxNs207.eq_of_nnreal_lem_395 (w := w) (1 : ℝ≥0) (φ := Prod.fst) (ψ := Prod.snd)
    (fun a b h => by simpa using h) y' P h_step_24688 hI (x := 0) (x' := h_step_44586.Y X')
    (AuxNs207.aux_lem_18798 _) (h_step_44586.fix X' hX') AuxNs207.aux_eq_zero_lem_312 (h_step_44586.mean X' hX')
    (by rw [aux_sym_4249.aux_sym_10020.aux_sym_3680]; rfl)
  have hR : aux_sym_23 w.A.toAuxStruct53 1 (h_step_44586.Y X' ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z ⊞₂
      (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X') = h_step_44586.Y X' := hsplit
  rw [← hR]
  have hc := aux_sym_7357.zmod_dist_le_of_log_lem_12 hq hQ h_step_49029 hT h_step_6293 h_step_38405 h_step_25168 h_step_24688
  calc _ ≤ dist (h_step_33576.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z ⊞₂
          (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X')
        (h_step_44586.Y X' ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X') :=
        dist_le_of_nnreal_lem_42 hu hu' 1
    _ ≤ dist (h_step_33576.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z)
        (h_step_44586.Y X' ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z) := AuxNs5947.dist_le_lem_191 _ _ _
    _ ≤ aux_decl_302 sc 2 := by simpa only [one_smul] using hc

end aux_sym_10207.aux_sym_7357.AuxNs3855
