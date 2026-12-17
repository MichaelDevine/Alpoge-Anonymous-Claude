module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.General.NnrealEqZero3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs3855

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}


theorem eq_of_zmod_lem_128 (h_step_49150 : ZmodDistLogStruct2 w sc q (fun m μ => min (a m μ) θ)) (h_step_44586 : ZmodDistLogStruct2 w sc q' (fun m μ => a m μ - θ))
    {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (h_step_24688 : AuxNs2909 fun o => (Z o, X' o)) :
    aux_decl_921 Z (h_step_49150.Y Z ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X' ⊞₂ h_step_44586.Y X') = h_step_49150.Y Z := by
  have aux_sym_5944 : AuxNs2909 Z := AuxNs2909.aux_decl_90 h_step_24688
  have hX' : AuxNs2909 X' := AuxNs2909.snd h_step_24688
  have hI : Indep Z X' := AuxNs2909.aux_lem_150 h_step_24688
  have hx : aux_sym_34 Z (h_step_49150.Y Z) := h_step_49150.fix Z aux_sym_5944
  have h_step_14239 : AuxNs3846 (h_step_49150.Y Z) := aux_lem_17726 (h_step_49150.mean Z aux_sym_5944)
  have hy : aux_sym_34 X' (θ • aux_sym_9505 w.A.toAuxStruct53 X') := (aux_lem_5172 X').1.smul θ _ (aux_sym_9660 hX'.1)
  have hz : aux_sym_34 X' (h_step_44586.Y X') := h_step_44586.fix X' hX'
  have h_step_54789 : AuxNs3846 (θ • aux_sym_9505 w.A.toAuxStruct53 X' ⊞₂ h_step_44586.Y X') :=
    aux_lem_17726 (by rw [aux_sym_7494]; exact eq_zero_of_nnreal_lem_34 θ id h_step_44586.toAuxStruct302 X' hX')
  rw [aux_eq_lem_15068 hI h_step_14239 hx hy hz, aux_sym_7494,
    aux_eq_lem_2134 hI.symm (fun _ _ e => e) h_step_54789 ((aux_lem_5172 X').1.box _ hy _ hz) hx]
  exact AuxNs355.aux_eq_lem_16652 ((aux_lem_5172 Z).1.aux_sym_571 (aux_lem_5172 Z).2) hx

end aux_sym_10207.aux_sym_7357.AuxNs3855
