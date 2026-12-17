module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistLog5
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasureFilterDistLe15
public import Proofs.Topology.FilterContinuousDistMem2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs3855

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

private theorem of_log_nnreal_lem_3 {s t u : ℕ → ℝ → ℝ≥0} (hu : s + t = u) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : auxDef_12108 sc) (Js : w.AuxNs3805 sc Q s) (aux_sym_7179 : w.AuxNs3805 sc Q t)
    (h_step_50632 : w.AuxNs3805 sc Q u) (aux_sym_9461 : w.AuxNs3805 sc Q ((1 / 2 : ℝ≥0) • u)) (aux_sym_6704 : w.AuxNs3805 sc Q ((1 / 2 : ℝ≥0) • (u + s)))
    (aux_sym_2033 : w.AuxNs3805 sc Q ((1 / 2 : ℝ≥0) • (u + t)))
    {h_step_40858 : ZmodDistLogStruct2 w sc q s} {h_step_12993 : ZmodDistLogStruct2 w sc q t} {h_step_51929 : ZmodDistLogStruct2 w sc q u}
    {h_step_3633 : ZmodDistLogStruct2 w sc q ((1 / 2 : ℝ≥0) • u)} {h_step_36665 : ZmodDistLogStruct2 w sc q ((1 / 2 : ℝ≥0) • (u + s))}
    {h_step_47861 : ZmodDistLogStruct2 w sc q ((1 / 2 : ℝ≥0) • (u + t))} (hs : ZmodNnrealStruct h_step_40858) (ht : ZmodNnrealStruct h_step_12993) (hu' : ZmodNnrealStruct h_step_51929)
    (h0 : ZmodNnrealStruct h_step_3633) (h1 : ZmodNnrealStruct h_step_36665) (h2 : ZmodNnrealStruct h_step_47861) :
    aux_sym_7087 (add h_step_40858.toAuxStruct302 h_step_12993.toAuxStruct302) h_step_51929.toAuxStruct302 (aux_decl_302 sc 2) := by
  subst hu
  exact aux_sym_10207.aux_sym_7357.of_log_nnreal_lem_19 hQ h_step_49029 hT Js aux_sym_7179 h_step_50632 aux_sym_9461 h0 aux_sym_6704 h1 aux_sym_2033 h2 hs ht hu'

theorem zmod_dist_le_of_log_lem (hT : auxDef_12108 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (h_step_463 : w.AuxNs3805 sc Q a) (h_step_1093 : w.AuxNs3805 sc Q (fun m μ => min (a m μ) θ)) (h_step_6293 : w.AuxNs3805 sc Q (fun m μ => a m μ - θ))
    (h_step_16447 : w.AuxNs3805 sc Q ((1 / 2 : ℝ≥0) • a)) (h_step_54748 : w.AuxNs3805 sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ))))
    (h_step_53733 : w.AuxNs3805 sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ))))
    {ζ : ZmodDistLogStruct2 w sc q a} {h_step_49150 : ZmodDistLogStruct2 w sc q (fun m μ => min (a m μ) θ)} {h_step_33576 : ZmodDistLogStruct2 w sc q (fun m μ => a m μ - θ)}
    {h_step_39718 : ZmodDistLogStruct2 w sc q ((1 / 2 : ℝ≥0) • a)} {h_step_14729 : ZmodDistLogStruct2 w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ)))}
    {h_step_43552 : ZmodDistLogStruct2 w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ)))} (hζ : ZmodNnrealStruct ζ) (h_step_6966 : ZmodNnrealStruct h_step_49150) (h_step_38405 : ZmodNnrealStruct h_step_33576)
    (h_step_22581 : ZmodNnrealStruct h_step_39718) (h_step_43173 : ZmodNnrealStruct h_step_14729) (h_step_45621 : ZmodNnrealStruct h_step_43552)
    {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (h_step_24688 : AuxNs2909 fun o => (Z o, X' o)) :
    dist (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X')
      (h_step_49150.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X' ⊞₂ h_step_33576.Y (fun o => Z o + ((X' o).val : ZMod q))) ≤ 2 * aux_decl_302 sc 2 := by
  classical
  set W := w.A.toAuxStruct53 with hW
  have aux_sym_5944 : AuxNs2909 Z := aux_sym_1069.aux_sym_9113 h_step_24688
  have hX' : AuxNs2909 X' := aux_sym_1069.aux_sym_10511 h_step_24688
  have h_step_26322 : Indep Z X' := ((aux_sym_3104).1 h_step_24688).2.2
  obtain ⟨h_step_36136, hDX⟩ := Indep.aux_sym_4519 aux_sym_5944 h_step_26322 (fun x : ZMod q' => Equiv.addRight (((x.val : ℕ)) : ZMod q))
  simp only [Equiv.coe_addRight] at h_step_36136 hDX
  set D : aux_sym_1797 → ZMod q := fun o => Z o + ((X' o).val : ZMod q) with hD
  have hsum : (fun m μ => min (a m μ) θ) + (fun m μ => a m μ - θ) = a := by
    funext m μ
    simp only [Pi.add_apply]
    rw [add_comm]
    exact tsub_add_min
  have hN := of_log_nnreal_lem_3 hsum hQ h_step_49029 hT h_step_1093 h_step_6293 h_step_463 h_step_16447 h_step_54748 h_step_53733 h_step_6966 h_step_38405 hζ h_step_22581 h_step_43173 h_step_45621 D h_step_36136
  change dist (h_step_49150.Y D ⊞₂ h_step_33576.Y D) (ζ.Y D) ≤ aux_decl_302 sc 2 at hN
  have mF : (θ • aux_sym_9505 W X').aux_sym_181 = 0 := aux_sym_10207.AuxStruct302.eq_zero_of_nnreal_lem_8 θ X' hX'
  have h_step_43354 : AuxNs3846 (θ • aux_sym_9505 W X') := aux_lem_17726 mF
  have aux_sym_5389 : aux_sym_34 X' (θ • aux_sym_9505 W X') := AuxNs5947.of_nnreal_lem_478 (aux_sym_9660 hX'.1) θ
  have aux_sym_4243 : aux_sym_34 D (h_step_49150.Y D) := h_step_49150.fix D h_step_36136
  have fr : aux_sym_34 D (h_step_33576.Y D) := h_step_33576.fix D h_step_36136
  have hreg := (dist_eq_lem_62 (W := W) hDX.symm h_step_43354 aux_sym_5389 aux_sym_4243 fr).2
  have e1 : h_step_49150.Y D ⊞₂ θ • aux_sym_9505 W X' ⊞₂ h_step_33576.Y D = (h_step_49150.Y D ⊞₂ h_step_33576.Y D) ⊞₂ θ • aux_sym_9505 W X' := by
    rw [aux_sym_7494 (h_step_49150.Y D ⊞₂ h_step_33576.Y D), hreg, aux_sym_7494 (θ • aux_sym_9505 W X') (h_step_49150.Y D)]
  rw [e1]
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have he0 : 0 ≤ aux_decl_302 sc 2 := Real.rpow_nonneg aux_sym_4786 _
  calc _ ≤ dist (ζ.Y D) (h_step_49150.Y D ⊞₂ h_step_33576.Y D) := AuxNs5947.dist_le_lem_191 _ _ _
    _ ≤ aux_decl_302 sc 2 := by rw [dist_comm]; exact hN
    _ ≤ 2 * aux_decl_302 sc 2 := by linarith

end aux_sym_10207.aux_sym_7357.AuxNs3855
